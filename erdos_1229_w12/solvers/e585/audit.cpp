#include "certificate.hpp"
#include <random>
using namespace std;

// Tiny oracle independent of factor enumeration. Enumerate cyclic
// permutations on each subset and compare their undirected edge sets.
bool oracle(const Graph &g) {
    for(Mask s=g.all();s;s--) if(sizeOf(s)>=5) {
        vector<int> p;
        for(Mask t=s;t;) p.push_back(take(t));
        vector<uint64_t> cycles;
        do {
            if(p[1]>p.back()) continue;
            uint64_t mask=0;
            int i=p.back();
            for(int j:p) {
                if(!g.has(i,j)) { mask=0; break; }
                mask|=uint64_t(1)<<(8*min(i,j)+max(i,j));
                i=j;
            }
            if(mask) {
                for(auto c:cycles) if(!(c&mask)) return true;
                cycles.push_back(mask);
            }
        } while(next_permutation(p.begin()+1,p.end()));
    }
    return false;
}
void tests() {
    int count=0;
    auto compare=[&](Graph g) {
        Exact e(g);
        bool bad=e.bad();
        require(bad==oracle(g));
        if(bad) verifyPair(g,e);
        ++count;
    };
    for(int n=1;n<=6;n++) for(Mask x=0;x<bit(n*(n-1)/2);x++) {
        Graph g{n};
        int k=0;
        for(int j=1;j<n;j++) for(int i=0;i<j;i++,k++) if(x&bit(k)) g.flip(i,j);
        compare(g);
    }
    mt19937 rng(585);
    for(int t=0;t<500;t++) {
        Graph g{7+(t%2)};
        for(int j=1;j<g.n;j++) for(int i=0;i<j;i++) if(int(rng()%100)<50+t%45) g.flip(i,j);
        compare(g);
    }
    Graph cut{11};
    for(int b:{0,5}) {
        for(int j=b+2;j<b+5;j++) for(int i=b;i<j;i++) cut.flip(i,j);
        cut.flip(10,b); cut.flip(10,b+1);
    }
    Exact e(cut);
    require(!e.bad() && e.factors==1);
    cout<<"tests "<<count<<" plus a connected 4-regular cut-vertex graph"<<endl;
}
// Independent universal certificate. For each subset explicitly count
// edges. Remove a highest-degree vertex, paying four from the required
// edge budget. Failure to prove a strict deficit stops this audit.
void audit(const char *file) {
    ifstream in(file);
    Graph g=Graph::read(in);
    auto start=Clock::now();
    int survivors=0;
    for(Mask s=1;s<=g.all();s++) {
        if(sizeOf(s)<5) continue;
        int left=2*sizeOf(s);
        Mask r=s;
        bool initial=true;
        while(true) {
            int v=-1, high=-1, sum=0, low=N;
            for(int i=0;i<g.n;i++) if(r&bit(i)) {
                int d=sizeOf(g.a[i]&r);
                if(d>high) {v=i; high=d;}
                sum+=d; low=min(low,d);
            }
            if(initial && low<4) break;
            if(initial) ++survivors;
            initial=false;
            if(sum<2*left) break;
            require(high>4);
            left-=4;
            r^=bit(v);
        }
    }
    double seconds=elapsed(start);
    Exact exact(g);
    require(!exact.bad() && int(exact.supports)==survivors);
    cout<<file<<" "<<g.all()<<" "<<survivors<<" "<<seconds<<endl;
}
int main(int argc,char **argv) {
    tests();
    for(int i=1;i<argc;i++) audit(argv[i]);
}
