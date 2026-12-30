#pragma once
#include "exact.hpp"
inline void require(bool ok) { if(!ok) throw std::runtime_error("failed proof check"); }
inline void verifyPair(const Graph &g,const Exact &solver) {
    require(solver.support!=0);
    // Independently reconstruct the two walks and check all edges.
    Mask sets[2]={};
    for(int c=0;c<2;c++) {
        const Rows &a=c?solver.blue:solver.red;
        int start=first(solver.support), prev=-1, cur=start;
        do {
            require(!(sets[c]&bit(cur)));
            sets[c]|=bit(cur);
            require(sizeOf(a[cur])==2);
            int next=first(a[cur] & ~(prev<0?0u:bit(prev)));
            require(g.has(cur,next) && (a[next]&bit(cur)));
            if(c) require(!(solver.red[cur]&bit(next)));
            prev=cur; cur=next;
        } while(cur!=start);
    }
    require(sets[0]==sets[1] && sizeOf(sets[0])>=5);
}
