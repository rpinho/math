#define AUXILIARY
#include "solver.cpp"
#include <memory>
#include <unordered_set>
void temper(int g,double duration){
    int n=goals[g];
    Rand rng{82349283729471ULL+39571ULL*g};
    State full(n,false);
    Set incumbent=readSet("best"+to_string(n)+".dat");
    int record=incumbent.size();
    uint64_t steps=0;
    unordered_set<uint64_t> seen;
    // Neighboring temperatures exchange complete configurations.
    constexpr int L=12;
    for(int phase=0;seconds()<duration;phase++){
        bool mirror=phase%4!=2;
        int width=n-(mirror?(phase%4==0?0:rng(6)):0);
        double penalty=0.52+0.45*rng.uniform();
        double beta[L],prob[L][2][256];
        unique_ptr<State> chain[L];
        for(int j=0;j<L;j++){
            beta[j]=2.25*pow(6.,double(j)/(L-1));
            for(int i=0;i<256;i++){
                prob[j][0][i]=min(1.,exp(beta[j]*(1.-penalty*i)));
                prob[j][1][i]=min(1.,exp(beta[j]*(penalty*i-1.)));
            }
            chain[j]=make_unique<State>(width,mirror);
            State &s=*chain[j];
            if(j>=L/2){
                for(int x:incumbent){
                    if(mirror)x=min(x,width-1-x);
                    if(x>=0&&x<s.m&&!s.in[x]&&!s.degree[x])s.add(x);
                }
            }
            s.complete(rng);
        }
        int cycles=mirror?5500:2700;
        for(int t=0;t<cycles && seconds()<duration;t++){
            for(int j=0;j<L;j++){
                State &s=*chain[j];
                for(int z=0;z<s.m;z++){
                    int x=rng(s.m);
                    if(rng.uniform()>=prob[j][s.in[x]][min(s.degree[x],255)])continue;
                    if(s.in[x])s.del(x);else s.add(x);
                }
                steps+=s.m;
                if((s.count-s.bad)*(mirror?2:1)<record-5)continue;
                uint64_t h=0;
                for(int x=0;x<s.m;x++)if(s.in[x])h=h*747796405+x+137;
                if(!seen.insert(h+width).second)continue;
                auto v=s.output();
                full.reset();
                while(!v.empty()){
                    int k=rng(v.size()),x=v[k];v[k]=v.back();v.pop_back();
                    if(!full.degree[x])full.add(x);
                }
                full.complete(rng);
                if(full.count>=record-2){
                    while(full.exchange())full.complete(rng);
                    if(full.count>record){
                        incumbent=full.output();
                        if(!valid(n,incumbent))abort();
                        record=full.count;
                        ofstream f("pt"+to_string(n)+".dat");f<<n<<" "<<record<<"\n";
                        for(int a:incumbent)f<<a+1<<"\n";
                        lock_guard<mutex> lk(guard);
                        cout<<seconds()<<" "<<n<<" "<<record<<" "<<width<<" "<<steps<<endl;
                    }
                }
            }
            for(int j=t%2;j<L-1;j+=2){
                auto energy=[&](int i){return penalty*chain[i]->bad-chain[i]->count;};
                double lr=(beta[j+1]-beta[j])*(energy(j+1)-energy(j));
                if(lr>=0||rng.uniform()<exp(lr))swap(chain[j],chain[j+1]);
            }
        }
    }
    lock_guard<mutex> lk(guard);cout<<seconds()<<" "<<n<<" "<<record<<" done "<<steps<<endl;
}
int main(int argc,char **argv){
    epoch=Clock::now();
    vector<thread> group;
    for(int g=0;g<5;g++)group.emplace_back(temper,g,argc>1?stod(argv[1]):240.);
    for(auto &t:group)t.join();
}
