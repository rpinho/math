// Regenerate exhaustive levels for the 15-vertex proof. Run from
// order one. Deduplication only merges equal relabelled graphs.
#include "certificate.hpp"
#include <atomic>
#include <thread>
#include <map>
using namespace std;

#include "canonical.hpp"
constexpr int threshold[]={0,0,1,2,4,6,9,12,15,19,23,28,33,38,44};
constexpr int extended[]={0,0,1,2,4,6,9,12,15,19,23,27,32,37,43,48,54};
bool deep=false;
bool relevant(const Graph &g,int m) {
    if(!deep || g.n<11 || g.n>13 || m!=extended[g.n]) return true;
    int fours=0, excess=0;
    for(int i=0;i<g.n;i++) {
        int d=sizeOf(g.a[i]);
        if(d<4) return false;
        fours+=d==4;
        excess+=max(d-6,0);
    }
    return g.n<=12 ? fours<=5 : excess<=6;
}
struct Batch {
    uint64_t candidates=0,certificates=0;
    vector<Code> keep;
    void extend(Graph g) {
        int v=g.n++, m=g.edges(), d=v;
        for(int i=0;i<v;i++) d=min(d,sizeOf(g.a[i]));
        for(int k=max(0,(deep?extended:threshold)[g.n]-m);k<=min(d+1,v);k++) {
            Mask required=0;
            if(k==d+1) for(int i=0;i<v;i++) if(sizeOf(g.a[i])==d) required|=bit(i);
            if(sizeOf(required)>k) continue;
            for(Mask x=required;x<bit(v);x=(x+1)|required) if(sizeOf(x)==k) {
                Graph h=g;
                for(Mask t=x;t;) h.flip(v,take(t));
                if(!relevant(h,m+k)) continue;
                ++candidates;
                Exact e(h);
                if(e.bad(bit(v))) { verifyPair(h,e); ++certificates; }
                else keep.push_back(label(h,Cells{h.all()},1));
            }
        }
    }
};
int main(int argc,char **argv) {
    int jobs=argc>1?stoi(argv[1]):8;
    require(jobs>0);
    deep=argc>2;
    vector<Code> level{0};
    auto start=Clock::now();
    for(int n=2;n<=(deep?15:14);n++) {
        if(!deep) require(threshold[n-1]<=threshold[n]-2*threshold[n]/n);
        atomic<size_t> pos{0};
        vector<Batch> batches(jobs);
        vector<thread> threads;
        for(int id=0;id<jobs;id++) threads.emplace_back([&,id] {
            for(;;) {
                size_t from=pos.fetch_add(64);
                if(from>=level.size()) break;
                for(size_t i=from;i<min(level.size(),from+64);i++)
                    batches[id].extend(decode(n-1,level[i]));
            }
        });
        for(auto &t:threads) t.join();
        level.clear();
        uint64_t candidates=0,rejected=0;
        for(auto &b:batches) {
            candidates+=b.candidates; rejected+=b.certificates;
            level.insert(level.end(),b.keep.begin(),b.keep.end());
        }
        require(level.size()+rejected==candidates);
        sort(level.begin(),level.end());
        level.erase(unique(level.begin(),level.end()),level.end());
        map<int,int> counts;
        for(Code c:level) counts[__builtin_popcountll(c)+__builtin_popcountll(c>>64)]++;
        cout<<n<<" "<<candidates<<" "<<rejected<<" "<<level.size()<<" "<<elapsed(start);
        for(auto [m,k]:counts) cout<<" "<<m<<":"<<k;
        cout<<endl;
        if(n>=13) {
            ofstream out(string(deep?"deep":"level")+to_string(n)+".g6");
            for(auto c:level) out<<graph6(n,c)<<"\n";
            out.close(); require(out.good());
        }
    }
}
