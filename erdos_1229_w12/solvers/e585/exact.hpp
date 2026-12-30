#pragma once
#include "graph.hpp"

// Enumerate 4-factors first. In a 4-factor each first Hamilton cycle
// determines the second uniquely, so a connectivity test suffices.
struct Exact {
    const Graph &g;
    Rows factor{}, red{}, blue{};
    Mask support=0;
    uint64_t supports=0, factors=0, nodes=0;
    explicit Exact(const Graph &graph):g(graph){}
    bool cycle(int v, Mask left, int start, int second) {
        if(!left) {
            if(v<second || !(factor[v]&bit(start))) return false;
            red[v]|=bit(start); red[start]|=bit(v);
            for(Mask t=support;t;) { int i=take(t); blue[i]=factor[i]^red[i]; }
            Mask seen=0;
            int u=start;
            do {
                seen|=bit(u);
                Mask next=blue[u]&~seen;
                if(!next) break;
                u=first(next);
            } while(true);
            if(seen==support) return true;
            red[v]^=bit(start); red[start]^=bit(v);
            return false;
        }
        for(Mask t=factor[v]&left;t;) {
            int w=take(t);
            red[v]|=bit(w); red[w]|=bit(v);
            if(cycle(w,left^bit(w),start,v==start?w:second)) return true;
            red[v]^=bit(w); red[w]^=bit(v);
        }
        return false;
    }
    bool fill(Mask live) {
        ++nodes;
        int v=-1, best=N+1, need=0;
        Mask choices=0;
        for(Mask t=live;t;) {
            int w=take(t), r=4-sizeOf(factor[w]);
            Mask a=g.a[w]&live;
            int slack=sizeOf(a)-r;
            if(slack<0) return false;
            if(slack<best) { v=w; best=slack; need=r; choices=a; }
        }
        if(v<0) {
            ++factors;
            int u=first(support);
            return cycle(u,support^bit(u),u,-1);
        }
        return select(live^bit(v),v,choices,need,0);
    }
    bool select(Mask rest,int v,Mask opts,int r,Mask picked) {
        while(r && sizeOf(opts)>r) {
            int x=take(opts);
            if(select(rest,v,opts,r-1,picked|bit(x))) return true;
        }
        if(r) picked|=opts;
        factor[v]|=picked;
        Mask live=rest;
        for(Mask t=picked;t;) {
            int x=take(t);
            factor[x]|=bit(v);
            if(sizeOf(factor[x])==4) live^=bit(x);
        }
        if(fill(live)) return true;
        for(Mask t=picked;t;) factor[take(t)]^=bit(v);
        factor[v]^=picked;
        return false;
    }
    // Charge up to four edges per removed hub. The remaining induced
    // edges must cover the rest of the 2|S| edges of a 4-factor.
    bool enough(Mask s) const {
        int target=2*sizeOf(s);
        while(target>0) {
            int sum=0, mx=4, v=-1;
            for(Mask t=s;t;) {
                int i=take(t), d=sizeOf(g.a[i]&s);
                sum+=d;
                if(d>mx) { mx=d; v=i; }
            }
            if(sum<2*target) return false;
            if(v<0) break;
            s^=bit(v); target-=4;
        }
        return true;
    }
    Mask peel(Mask s, Mask must=0) const {
        Mask test=s;
        while(test) {
            int v=take(test);
            if(sizeOf(g.a[v]&s)<4) {
                if(must&bit(v)) return 0;
                s^=bit(v);
                test|=s&g.a[v];
            }
        }
        return s;
    }
    // Test s itself, then partition the proper subsets according to
    // the first absent vertex in the branching order.
    bool descend(Mask s, Mask must) {
        ++supports;
        support=s;
        if(enough(s)&&fill(s)) return true;
        Mask pending=must, free=s&~must;
        while(free) {
            while(pending) {
                int v=take(pending);
                if(sizeOf(g.a[v]&s)==4) {
                    Mask forced=g.a[v]&free;
                    pending|=forced; must|=forced; free^=forced;
                }
            }
            if(!free) break;
            int v=first(free);
            Mask next=peel(s^bit(v),must);
            if(next && descend(next,must)) return true;
            pending=bit(v); must|=pending; free^=pending;
        }
        return false;
    }
    bool bad(Mask required=0) {
        Mask core=peel(g.all(),required);
        return core && descend(core,required);
    }
};
