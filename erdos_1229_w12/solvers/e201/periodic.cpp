#define AUXILIARY
#include "solver.cpp"
#include <map>
// Project an interval to orbits of translations and optional reflections.
// Self-conflicting orbits are disallowed. The objective weights are orbit sizes.
struct Orbit: State{
    int wt[MAX]={},val=0;
    int index[MAX];
    bool banned[MAX]={};
    Orbit(int size,int p,int mirror,int cut):State(1,false){
        n=size;m=0;
        map<int,int> ids;
        for(int x=0;x<n;x++){
            int r=x%p;
            if(mirror>=0)r=min(r,(mirror+p-r)%p);
            if(x>=cut)r=p+x;
            if(ids.emplace(r,m).second)++m;
            ++wt[index[x]=ids[r]];
        }
        set<Edge> uniq;
        for(int a=0;a<n;a++)for(int d=1;a+3*d<n;d++){
            Edge e;for(int j=0;j<4;j++)e[j]=index[a+j*d];
            sort(e.begin(),e.end());fill(unique(e.begin(),e.end()),e.end(),255);
            if(e[1]==255)banned[e[0]]=true;
            else uniq.insert(e);
        }
        for(auto &e:uniq){
            Record t{e,0,0};
            if(any_of(e.begin(),e.end(),[&](int x){return banned[x];}))continue;
            for(auto x:e)if(x!=255){
                incident[x].push_back(edges.size());t.missing++;t.xorMissing^=x;
            }
            edges.push_back(t);
        }
    }
    int choose(bool rem,int t,double bias,Rand &rng){
        int which=-1;double high=-1e10;
        for(int x=0;x<m;x++)if(in[x]==rem&&!banned[x]&&until[x]<=t){
            double v=(degree[x]-bias*wt[x])*(rem?1:-1)+rng.uniform()*.98;
            if(v>high)high=v,which=x;
        }
        return which;
    }
    Set expand(){
        Set v;for(int i=0;i<n;i++)if(in[index[i]])v.push_back(i);
        return v;
    }
};
void run(int g,double duration){
    int n=goals[g];Rand rng{1278127824532645ULL+g*441};
    State full(n,false);
    int record=readSet("best"+to_string(n)+".dat").size();
    int round=0;
    while(seconds()<duration){
        ++round;
        int p=(n+2)/3+rng(1+n/7);
        if(rng(4)==0)p=(n+2)/3+rng(n/4);
        int mirror=rng(2)?(n-1)%p:-1;
        if(rng(5)==0)mirror=rng(p);
        int cut=n;
        if(rng(3)==0)cut-=rng(18);
        if(rng(4)==0){p=n;mirror=n-1-rng(13);cut=mirror+1;}
        Orbit s(n,p,mirror,cut);
        int local=0;
        for(int t=0;t<6500;t++){
            int x;
            if(!s.bad){
                if(s.val>=max(local,record-8)){
                    full.reset();for(int a:s.expand())full.add(a);
                    full.complete(rng);
                    if(full.count>=record-2){
                        while(full.exchange())full.complete(rng);
                        if(full.count>record){
                            record=full.count;auto v=full.output();if(!valid(n,v))abort();
                            ofstream f("orbit"+to_string(n)+".dat");f<<n<<" "<<record<<"\n";
                            for(int a:v)f<<a+1<<"\n";
                            lock_guard<mutex> lk(guard);
                            cout<<seconds()<<" "<<n<<" "<<record<<" "<<p<<" "<<mirror<<" "<<cut<<endl;
                        }
                    }
                }
                local=max(local,s.val);
            }
            bool rem=s.bad && (s.val>local-1 || s.bad>1+rng(5));
            double bias=.2+.8*rng.uniform();
            x=s.choose(rem,t,bias,rng);if(x<0)break;
            if(rem){s.del(x);s.val-=s.wt[x];s.until[x]=t+2+rng(7);}
            else{s.add(x);s.val+=s.wt[x];s.until[x]=t+1+rng(4);}
        }
    }
    lock_guard<mutex> lk(guard);cout<<seconds()<<" "<<n<<" "<<record<<" done "<<round<<endl;
}
int main(int argc,char **argv){
    epoch=Clock::now();vector<thread> group;
    for(int g=0;g<5;g++)group.emplace_back(run,g,argc>1?stod(argv[1]):120.);
    for(auto &t:group)t.join();
}
