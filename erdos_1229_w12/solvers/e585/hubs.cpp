// Enumerate dense girth-five graphs and augment with two adjacent
// hubs, one universal and one missing just w.
#include "canonical.hpp"
#include "certificate.hpp"
#include <atomic>
#include <thread>
#include <mutex>
mutex guard;
bool construct=false;
atomic<bool> found[21]{};
constexpr int thresholds[]={0,0,0,0,0,2,4,6,8,10,12,14,16,18,20,22,25,27};
constexpr int relaxed[]={0,0,0,0,0,2,4,6,8,10,11,13,15,17,19,21,24,27};
constexpr int targets[]={0,0,0,0,0,0,0,0,0,0,0,0,0,0,45,49,54,59,63,67,72};
struct Batch {
    vector<Code> keep;
    uint64_t tested=0, valid=0;
    void augment(Graph g) {
        int w=g.n, n=w+3, a=targets[n]-int(construct)-(2*n-4)-g.edges();
        if(construct && found[n]) return;
        if(a<4 || 2*a>2*(w-a)+2) return;
        Mask forced=0;
        for(int i=0;i<w;i++) {
            if(sizeOf(g.a[i])<2) return;
            if(sizeOf(g.a[i])==2) forced|=bit(i);
        }
        if(sizeOf(forced)>a) return;
        g.n=n;
        for(int i=0;i<=w+1;i++) g.flip(i,w+2);
        for(int i=0;i<w;i++) g.flip(i,w+1);
        for(Mask x=forced;x<bit(w);x=(x+1)|forced) if(sizeOf(x)==a) {
            int twice=0;
            // At most a single edge among w's neighbours in F,
            // and no vertex of F sees three of those neighbours.
            for(Mask t=x;t && twice<=2;) twice+=sizeOf(x&g.a[take(t)]);
            if(twice>2) continue;
            bool ok=true;
            for(Mask t=(bit(w)-1)^x;t;) if(sizeOf(x&g.a[take(t)])>2) {ok=false;break;}
            if(!ok) continue;
            Graph h=g;
            for(Mask t=x;t;) h.flip(w,take(t));
            ++tested;
            Exact e(h);
            if(e.bad()) verifyPair(h,e);
            else {
                lock_guard<mutex> lk(guard);
                ++valid;
                if(found[n].exchange(true)) return;
                string path=string("constructed/")+"witness_e585_n"+to_string(n)+"_m"+to_string(h.edges())+".txt";
                ofstream file(path); h.write(file);
                cout<<"hit "<<path<<endl;
            }
        }
    }
    void extend(Graph g) {
        int v=g.n++, m=g.edges(), d=v;
        Rows blocked{};
        for(int i=0;i<v;i++) {
            d=min(d,sizeOf(g.a[i]));
            blocked[i]=g.a[i];
            for(Mask t=g.a[i];t;) blocked[i]|=g.a[take(t)];
        }
        for(int k=max(0,(construct?relaxed:thresholds)[g.n]-m);k<=min(d+1,v);k++) {
            Mask required=0;
            if(k==d+1) for(int i=0;i<v;i++) if(sizeOf(g.a[i])==d) required|=bit(i);
            if(sizeOf(required)>k) continue;
            for(Mask x=required;x<bit(v);x=(x+1)|required) if(sizeOf(x)==k) {
                bool ok=true;
                for(Mask t=x;t;) { int i=take(t); if(t&blocked[i]) { ok=false; break; } }
                if(!ok) continue;
                Graph h=g;
                for(Mask t=x;t;) h.flip(v,take(t));
                if(h.n==17) augment(h);
                else keep.push_back(label(h,Cells{h.all()},1));
            }
        }
    }
};
int main(int argc,char**) {
    construct=argc>1;
    vector<Code> level{0};
    auto start=Clock::now();
    for(int n=2;n<=18;n++) {
        atomic<size_t> pos{0};
        vector<Batch> batches(6);
        vector<thread> jobs;
        for(auto &batch:batches) jobs.emplace_back([&] {
            for(;;) {
                size_t from=pos.fetch_add(16);
                if(from>=level.size()) break;
                for(size_t i=from;i<min(level.size(),from+16);i++) {
                    Graph g=decode(min(n-1,16),level[i]);
                    if(g.n>=11 && n<18) batch.augment(g);
                    if(n<=16 || (n==18 && !found[20])) batch.extend(g);
                }
            }
        });
        for(auto &t:jobs) t.join();
        uint64_t tested=0,valid=0;
        if(n!=17) level.clear();
        for(auto &b:batches) {
            level.insert(level.end(),b.keep.begin(),b.keep.end());
            tested+=b.tested; valid+=b.valid;
        }
        sort(level.begin(),level.end());
        level.erase(unique(level.begin(),level.end()),level.end());
        cout<<n<<" "<<level.size()<<" "<<n+2<<" "<<tested<<" "<<valid<<" "<<elapsed(start)<<endl;
    }
}
