#include <array>
// Exact optimization over modular products for small moduli.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using Bits=uint64_t;
constexpr int goals[]={72,142,160,180,200,220,250};
constexpr int G=7;
int r[143],m,cost[G][64],best[G];
Bits witness[G];
vector<pair<Bits,Bits>> blocked[64];
uint64_t nodes;
void branch(Bits used,Bits avail,array<int,G> score){
    ++nodes;
    for(int g=0;g<G;g++)if(score[g]>best[g])best[g]=score[g],witness[g]=used;
    while(avail){
        int i=__builtin_ctzll(avail);
        bool promising=false;
        int left=__builtin_popcountll(avail);
        for(int g=0;g<G;g++)if(score[g]+cost[g][i]*left>best[g]){promising=true;break;}
        if(!promising)return;
        Bits v=1ULL<<i;
        avail^=v;
        Bits next=avail;
        for(auto [req,b]:blocked[i])if((used&req)==req)next&=~b;
        auto ns=score;
        for(int g=0;g<G;g++)ns[g]+=cost[g][i];
        branch(used|v,next,ns);
        if(!used)return; // translating the smallest selected residue to zero never lowers score
    }
}
int main(int argc,char **argv){
    auto start=chrono::steady_clock::now();
    ifstream f("b003003.txt");
    int i,j;while(f>>i>>j)r[i]=j;
    for(m=2;m<=(argc>1?min(62,atoi(argv[1])):36);m++){
        for(int x=0;x<m;x++){
            blocked[x].clear();
            for(int g=0;g<G;g++)cost[g][x]=r[(goals[g]+m-1-x)/m];
        }
        for(int a=0;a<m;a++)for(int d=1;d<=m/2;d++){
            Bits e=0;for(int j=0;j<4;j++)e|=1ULL<<((a+j*d)%m);
            Bits b=1ULL<<(63-__builtin_clzll(e));e^=b;
            int i=63-__builtin_clzll(e);
            blocked[i].emplace_back(e^(1ULL<<i),b);
        }
        fill(best,best+G,0);
        branch(0,(1ULL<<m)-1,{});
        cout<<m<<" "<<nodes<<" "<<chrono::duration<double>(chrono::steady_clock::now()-start).count();
        for(int g=0;g<G;g++)cout<<" "<<best[g]<<" "<<witness[g];
        cout<<endl;
    }
}
