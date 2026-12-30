// Inductive branch and bound. A gain over r(n-1) forces 1 to be present.
#include <chrono>
#include <iostream>
#include <fstream>
#include <cstdint>
using namespace std;
int bounds[73];
uint64_t nodes;
using Mask=__uint128_t;
Mask answer;
// low bit of blocked refers to next position. hist bit i refers to i+1 positions back.
// When inserting, we are the third term of each newly blocked progression.
bool find_set(int left,int need,Mask hist,uint32_t blocked) {
    ++nodes;
    if(!need) {answer=hist<<left; return true;}
    while(left>0 && (blocked&1)){--left; blocked>>=1; hist<<=1;}
    if(left<=0 || bounds[left]<need) return false;
    uint32_t next=blocked>>1;
    uint64_t h=uint64_t(hist);
    uint32_t ds=h&((1u<<min(23,left-1))-1);
    while(ds) {
        int i=__builtin_ctz(ds); ds&=ds-1;
        next |= ((h>>(2*i+1))&1)<<i;
    }
    return find_set(left-1,need-1,2*hist+1,next)
        || find_set(left-1,need,2*hist,blocked>>1);
}
int main(){
    auto start=chrono::steady_clock::now();
    Mask best=0;
    for(int n=1;n<=72;n++) {
        bounds[n]=bounds[n-1];
        best<<=1;
        if(find_set(n-1,bounds[n-1],1,0)) {++bounds[n];best=answer;}
        cout<<n<<" "<<bounds[n]<<" "<<nodes<<" "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
    ofstream out("witness_e201_n72_k34.txt");
    out<<"72 "<<bounds[72]<<"\n";
    for(int x=1;x<=72;x++) if((best>>(72-x))&1) out<<x<<"\n";
}
