#include "exact.hpp"
#include <random>
#include <thread>
#include <mutex>
#include <numeric>
using namespace std;
using Edge=pair<int,int>;

// Detect a K5, a K_{2,2,2}, or a K_{3,4} plus two matching edges
// in the larger side. Only a filter for proposed moves.
bool small(const Graph &g) {
    const auto &a=g.a;
    for(int i=0;i<g.n;i++) for(int j=0;j<i;j++) {
        Mask s=a[i]&a[j];
        if(sizeOf(s)<3) continue;
        for(Mask t=s;t;) {
            int x=take(t); Mask p=a[x]&s;
            if(sizeOf(p)<2) continue;
            if(g.has(i,j))
                for(Mask w=p;w;) if(a[take(w)]&p) return true;
            for(Mask w=t;w;) if(sizeOf(a[take(w)]&p)>=2) return true;
        }
        for(int k=0;k<j;k++) {
            Mask r=s&a[k];
            if(sizeOf(r)<4) continue;
            for(Mask t=r;t;) {
                int x=take(t);
                for(Mask p=t&a[x];p;) {
                    Mask rem=r^bit(x)^bit(take(p));
                    while(rem) { int y=take(rem); if(a[y]&rem) return true; }
                }
            }
        }
    }
    return false;
}
mutex guard;
int best[N+1]={};
Clock::time_point start;
void report(const Graph &g,int id) {
    lock_guard<mutex> lk(guard);
    if(g.edges()<=best[g.n]) return;
    Exact e(g);
    if(e.bad()) throw runtime_error("invalid incumbent");
    best[g.n]=g.edges();
    string path="witness_e585_n"+to_string(g.n)+"_m"+to_string(g.edges())+".txt";
    ofstream out(path);
    g.write(out);
    cout<<"record "<<g.n<<" "<<g.edges()<<" "<<id<<" "<<elapsed(start)<<" "<<e.supports<<" "<<e.factors<<endl;
}
vector<Edge> edges(const Graph &g,bool present) {
    vector<Edge> r;
    for(int i=0;i<g.n;i++) for(int j=0;j<i;j++)
        if(g.has(i,j)==present) r.emplace_back(i,j);
    return r;
}
void worker(int n,int id,double seconds) {
    mt19937 rng(5850000+id);
    const auto pool=seeds(n);
    const int target=pool[0].edges()+1;
    Graph g=pool[id%pool.size()];
    uint64_t proposals=0, checks=0, moves=0, rounds=0;
    int stale=0;
    while(elapsed(start)<seconds) {
        if(++stale>60 || rounds%400==0) {g=pool[rng()%pool.size()]; stale=0;}
        ++rounds;
        Graph tmp=g;
        auto old=edges(g,true);
        int drops=1+(rng()%10>=6)+(rng()%10>=8)+(rng()%10==9);
        shuffle(old.begin(),old.end(),rng);
        for(int i=0;i<drops;i++) tmp.flip(old[i].first,old[i].second);
        auto fresh=edges(g,false);
        shuffle(fresh.begin(),fresh.end(),rng);
        fresh.insert(fresh.end(),old.begin(),old.begin()+drops);
        // At every step the previous graph is good. A new forbidden
        // support must include both endpoints of the inserted edge.
        for(auto [u,v]:fresh) {
            tmp.flip(u,v);
            ++proposals;
            if(!small(tmp)) {
                ++checks;
                if(!Exact(tmp).bad(bit(u)|bit(v))) continue;
            }
            tmp.flip(u,v);
        }
        int delta=tmp.edges()-g.edges();
        if(tmp.a!=g.a && (delta>=0 || (tmp.edges()>=target-3 && rng()%16==0))) {
            g=tmp; ++moves; stale=0;
            if(g.edges()>=target) report(g,id);
        }
    }
    lock_guard<mutex> lk(guard);
    cout<<"worker "<<n<<" "<<id<<" "<<elapsed(start)<<" "<<rounds<<" "<<proposals<<" "<<checks<<" "<<moves<<endl;
}
int main(int argc,char **argv) {
    double seconds=argc>1?stod(argv[1]):480;
    start=Clock::now();
    for(int n=14;n<=20;n++) for(auto &g:seeds(n)) {
        Exact e(g);
        if(e.bad()) throw runtime_error("bad seed");
        report(g,-1);
    }
    vector<thread> jobs;
    int id=0;
    for(int n:{15,16,17,18,19,20,19,20,19,20,18,16}) jobs.emplace_back(worker,n,id++,seconds);
    for(auto &j:jobs) j.join();
}
