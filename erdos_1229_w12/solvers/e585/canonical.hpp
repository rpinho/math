#pragma once
#include "graph.hpp"
using namespace std;
using Code=__uint128_t;
using Cells=array<Mask,16>;
Code label(const Graph &g, Cells c,int m) {
    // Refine each cell by counts into a pivot cell. A change restarts
    // the sweep. Individualize one vertex in a smallest unresolved cell.
    for(int p=0;p<m && m<g.n;) {
        Mask pivot=c[p];
        int before=m;
        for(int i=0;i<m;i++) if(c[i]&(c[i]-1)) {
            Mask buckets[17]={};
            for(Mask t=c[i];t;) {
                int v=take(t);
                buckets[sizeOf(g.a[v]&pivot)]|=bit(v);
            }
            int low=0;
            while(!buckets[low]) ++low;
            c[i]=buckets[low];
            for(int j=low+1;j<=sizeOf(pivot);j++) if(buckets[j]) {
                for(int k=m;k>i+1;--k) c[k]=c[k-1];
                ++m; c[++i]=buckets[j];
            }
        }
        p=(before==m)?p+1:0;
    }
    if(m==g.n) {
        Code code=0;
        for(int j=1;j<m;j++) {
            Mask a=g.a[first(c[j])];
            for(int i=0;i<j;i++) code=(code<<1)|bool(a&c[i]);
        }
        return code;
    }
    int at=-1, best=17;
    for(int i=0;i<m;i++) if(sizeOf(c[i])>1 && sizeOf(c[i])<best) {
        best=sizeOf(c[i]); at=i;
    }
    Mask pool=c[at];
    for(int i=m;i>at+1;--i) c[i]=c[i-1];
    Code ans=~Code(0);
    for(Mask t=pool;t;) {
        int v=take(t);
        c[at]=bit(v); c[at+1]=pool^bit(v);
        ans=min(ans,label(g,c,m+1));
        for(Mask w=t;w;) {
            int u=take(w);
            if(!((g.a[u]^g.a[v])&~(bit(u)|bit(v)))) t^=bit(u);
        }
    }
    return ans;
}
Graph decode(int n,Code code) {
    Graph g{n};
    for(int j=n-1;j>0;j--) for(int i=j-1;i>=0;i--,code>>=1) if(code&1) g.flip(i,j);
    return g;
}
string graph6(int n,Code code) {
    int k=n*(n-1)/2;
    string s(1,char(n+63));
    code<<=(6-k%6)%6;
    for(int i=(k-1)/6;i>=0;i--) s+=char(63+((code>>(6*i))&63));
    return s;
}
