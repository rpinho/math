#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <random>
#include <set>
#include <thread>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
using Set=vector<int>;
using Byte=uint8_t;
using Edge=array<Byte,4>;
constexpr int MAX=256;
constexpr int goals[]={160,180,200,220,250};
Clock::time_point epoch;
double seconds(){return chrono::duration<double>(Clock::now()-epoch).count();}
mutex guard;
Set best[5],cal;
double at[5];
uint64_t visits[5],restarts[5];
struct Rand {
    uint64_t s;
    uint32_t next(){s^=s>>12;s^=s<<25;s^=s>>27;return (s*2685821657736338717ULL)>>32;}
    int operator()(int m){return (uint64_t(next())*m)>>32;}
    double uniform(){return (next()+0.5)/4294967296.;}
};
bool valid(int n,const Set &v){
    bool present[MAX]={};
    int last=-1;
    for(int x:v){if(x<=last||x>=n)return false;present[x]=true;last=x;}
    for(int d=1;3*d<n;d++)for(int a=0;a+3*d<n;a++)
        if(present[a]&&present[a+d]&&present[a+2*d]&&present[a+3*d])return false;
    return true;
}
void submit(int g,const Set &v,const char *how){
    lock_guard<mutex> l(guard);
    if(v.size()<=best[g].size())return;
    int n=goals[g];
    if(!valid(n,v))abort();
    best[g]=v;at[g]=seconds();
    ofstream f("best"+to_string(n)+".dat");
    f<<n<<" "<<v.size()<<"\n";
    for(int x:v)f<<x+1<<"\n";
    cout<<at[g]<<" "<<n<<" "<<v.size()<<" "<<how<<endl;
}
Set readSet(string name){
    ifstream f(name);int n,k,x;Set v;
    if(f>>n>>k){while(f>>x)v.push_back(x-1);if(k!=int(v.size())||!valid(n,v))abort();}
    return v;
}
// Vertices are individual positions or reflection orbits. In odd symmetric
// intervals the central point is left for the unrestricted completion.
struct State {
    int n,m;bool sym;
    struct Record {Edge e;Byte missing,xorMissing;};
    vector<Record> edges;
    vector<int> incident[MAX];
    int count=0,bad=0,degree[MAX]={},until[MAX]={};
    bool in[MAX]={};
    State(int length,bool palindrome):n(length),m(palindrome?n/2:n),sym(palindrome){
        set<Edge> seen;
        for(int a=0;a<n;a++)for(int d=1;a+3*d<n;d++){
            Edge e;bool skip=false;
            for(int j=0;j<4;j++){
                int x=a+j*d;if(sym)x=min(x,n-1-x);
                if(x>=m)skip=true;
                e[j]=x;
            }
            if(skip)continue;
            if(sym){
                sort(e.begin(),e.end());
                fill(unique(e.begin(),e.end()),e.end(),255);
                if(!seen.insert(e).second)continue;
            }
            Record t{e,0,0};
            for(auto x:e)if(x!=255){
                incident[x].push_back(edges.size());t.missing++;t.xorMissing^=x;
            }
            edges.push_back(t);
        }
    }
    // degree[x] counts edges whose other vertices are all selected.
    template<int delta> inline void flip(int x){
        in[x]=delta==1;count+=delta;bad+=delta*degree[x];
        for(int i:incident[x]){
            Record &r=edges[i];
            r.xorMissing^=x;
            int b=(r.missing-=delta);
            if constexpr(delta==1){
                if(b==1)++degree[r.xorMissing];
                else if(b==0){
                    --degree[x];for(Byte u:r.e)++degree[u];
                }
            }else{
                if(b==2)--degree[r.xorMissing^x];
                else if(b==1){
                    ++degree[x];for(Byte u:r.e)--degree[u];
                }
            }
        }
    }
    void add(int x){flip<1>(x);}
    void del(int x){flip<-1>(x);}
    void reset(){
        for(int x=0;x<m;x++)if(in[x])del(x);
        fill(until,until+m,0);
    }
    Set output(){
        Set v;
        for(int x=0;x<n;x++)if(in[sym?min(x,n-1-x):x])v.push_back(x);
        return v;
    }
    void complete(Rand &rng){
        int order[MAX],k=0;
        for(int i=0;i<m;i++)if(!in[i]&&!degree[i])order[k++]=i;
        while(k){
            int i=rng(k),x=order[i];order[i]=order[--k];
            if(!degree[x])add(x);
        }
    }
    // Exact 1->2 and 2->3 neighborhood for an unrestricted maximal set.
    // After deleting x, a further deletion y unlocks v iff y belongs
    // to every remaining blocking triple of v.
    bool exchange(){
        Set v=output();
        for(int x:v){
            del(x);
            Set free,unlock[MAX];
            for(int z=0;z<m;z++)if(!in[z]&&z!=x){
                if(!degree[z]){free.push_back(z);continue;}
                if(degree[z]>6)continue; // any pair belongs to at most 6 edges
                int hits[MAX]={};
                for(int i:incident[z])if(edges[i].missing==1)
                    for(int u:edges[i].e)if(u>x&&u!=z&&++hits[u]==degree[z])unlock[u].push_back(z);
            }
            for(int a:free){
                add(a);
                for(int b:free)if(b>a&&!degree[b]){add(b);return true;}
                del(a);
            }
            for(int y:v)if(y>x&&free.size()+unlock[y].size()>=3){
                del(y);auto &p=unlock[y];p.insert(p.end(),free.begin(),free.end());
                for(int i=0;i+2<int(p.size());i++){
                    add(p[i]);
                    for(int j=i+1;j+1<int(p.size());j++)if(!degree[p[j]]){
                        add(p[j]);
                        for(int h=j+1;h<int(p.size());h++)if(!degree[p[h]]){add(p[h]);return true;}
                        del(p[j]);
                    }
                    del(p[i]);
                }
                add(y);
            }
            add(x);
        }
        return false;
    }
    // Choose uniformly among tied extrema or sample all eligible moves
    // proportionally to their Boltzmann weights during annealing.
    template<bool remove> int pick(int t,Rand &r,const double *weight){
        int ids[MAX],len=0,high=-1000;
        if(!weight){
            for(int x=0;x<m;x++)if(in[x]==remove && until[x]<=t){
                int s=remove?degree[x]:-degree[x];
                if(s>=high){if(s>high)high=s,len=0;ids[len++]=x;}
            }
            if(len)return ids[r(len)];
        }else{
            double cumul[MAX],sum=0;
            for(int x=0;x<m;x++)if(in[x]==remove && until[x]<=t){
                int s=remove?degree[x]:-degree[x];
                ids[len]=x;cumul[len++]=(sum+=weight[256+s]);
            }
            if(len)return ids[lower_bound(cumul,cumul+len,sum*r.uniform())-cumul];
        }
        return pick<remove>(100000000,r,nullptr);
    }
};
void worker(int g,int id,double duration){
    int n=goals[g];Rand rng{0xb3c1d4765678321ULL+7949ULL*id+553ULL*g};
    State full(n,false),pal(n,true),odd(n-1,true),shorter(n-2,true);
    uint64_t moves=0,rounds=0;
    while(seconds()<duration){
        int mode=(id/5==0)?0:(id/5==1?rng(10):rng(5));
        State &s=mode==0?full:mode<=2?pal:mode<=4?odd:shorter;
        s.reset();rounds++;
        Set seed;int current;
        {
            lock_guard<mutex> l(guard);
            current=best[g].size();
            int source=rng(4)?g:rng(5);
            seed=best[source];
        }
        if(rng(6)==0)seed=cal;
        if(!seed.empty()&&rng(5)){
            int span=seed.back()-seed.front()+1;
            int shift=(rng(2)?abs(s.n-span):0);
            if(rng(3)==0)shift=rng(abs(s.n-span)+1);
            if(span>s.n)shift=-shift;
            bool reverse=rng(2);
            int drop=rng(5)?rng(18):rng(65);
            for(int x:seed){
                x=(reverse?seed.back()-x:x-seed.front())+shift;
                if(x<0||x>=s.n||rng(100)<drop)continue;
                if(s.sym)x=min(x,s.n-1-x);
                if(x<s.m&&!s.in[x]&&!s.degree[x])s.add(x);
            }
        }
        s.complete(rng);
        int factor=s.sym?2:1, local=0;
        auto found=[&](){
            local=max(local,s.count);
            if(factor*s.count>=current-4){
                if(s.sym){
                    full.reset();for(int x:s.output())full.add(x);
                    full.complete(rng);
                }
                submit(g,full.output(),s.sym?"reflection":"unrestricted");
                while(full.count>=current-2&&full.exchange()){
                    full.complete(rng);
                    submit(g,full.output(),"exchange");
                }
                current=max(current,full.count);
            }
        };
        found();
        int target=max(s.count+1,current/factor-rng(4));
        int tenure=1+rng(s.sym?5:9);
        int period=500+rng(2600),length=period*(1+rng(6));
        bool anneal=rng(3)!=0;
        double w[513];double heat=0.42+0.65*rng.uniform();
        for(int t=1;t<=length;t++){
            if((t-1)%period==0 && t>1)target=max(local+1,current/factor-rng(4));
            while(s.count>target)s.del(s.pick<true>(t,rng,nullptr));
            while(s.count<target)s.add(s.pick<false>(t,rng,nullptr));
            if(!s.bad){
                found();target=s.count+1;continue;
            }
            bool hot=anneal&&(t%period)<period*0.83;
            if(hot && (t==1||t%period%64==0)){
                double temp=0.16+heat*(1.-double(t%period)/period);
                for(int i=-80;i<=80;i++)w[256+i]=exp(i/temp);
                fill(w,w+176,w[176]);fill(w+337,w+513,w[336]);
            }
            int x=s.pick<true>(t,rng,hot?w:nullptr);
            s.del(x);s.until[x]=t+1+rng(tenure)+tenure;
            int y=s.pick<false>(t,rng,hot?w:nullptr);
            s.add(y);s.until[y]=t+1+rng(tenure);
            moves++;
        }
    }
    lock_guard<mutex> l(guard);visits[g]+=moves;restarts[g]+=rounds;
}
#ifndef AUXILIARY
int main(int argc,char **argv){
    double duration=argc>1?stod(argv[1]):360;
    int threads=argc>2?stoi(argv[2]):15;
    if(threads<5||duration<=0)return 1;
    cal=readSet("witness_e201_n142_k58.txt");
    if(cal.size()!=58)return 2;
    epoch=Clock::now();
    for(int g=0;g<5;g++){
        Set v=readSet("best"+to_string(goals[g])+".dat");
        if(!v.empty())submit(g,v,"resume");
    }
    vector<thread> pool;
    for(int i=0;i<threads;i++)pool.emplace_back(worker,i%5,i,duration);
    for(auto &t:pool)t.join();
    double elapsed=seconds();
    ofstream stats("timings.tsv");
    for(int g=0;g<5;g++){
        int n=goals[g];Set &v=best[g];
        if(!valid(n,v))abort();
        ofstream f("witness_e201_n"+to_string(n)+"_k"+to_string(v.size())+".txt");
        f<<n<<" "<<v.size()<<"\n";for(int x:v)f<<x+1<<"\n";
        stats<<n<<" "<<v.size()<<" "<<at[g]<<" "<<elapsed<<" "<<visits[g]<<" "<<restarts[g]<<"\n";
    }
}
#endif
