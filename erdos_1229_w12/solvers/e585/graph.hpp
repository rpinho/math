#pragma once
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Mask = unsigned;
constexpr int N = 21;
inline Mask bit(int i) { return 1u << i; }
inline int sizeOf(Mask s) { return __builtin_popcount(s); }
inline int first(Mask s) { return __builtin_ctz(s); }
inline int take(Mask &s) { int i=first(s); s &= s-1; return i; }
using Rows = std::array<Mask,N>;
using Clock = std::chrono::steady_clock;
inline double elapsed(Clock::time_point t) {
    return std::chrono::duration<double>(Clock::now()-t).count();
}
struct Graph {
    int n;
    Rows a{};
    Mask all() const { return bit(n)-1; }
    int edges() const {
        int m=0;
        for(int i=0;i<n;i++) m+=sizeOf(a[i]);
        return m/2;
    }
    bool has(int i,int j) const { return a[i]&bit(j); }
    void flip(int i,int j) { a[i]^=bit(j); a[j]^=bit(i); }
    void write(std::ostream &out) const {
        out<<n<<" "<<edges()<<"\n";
        for(int j=1;j<n;j++)
            for(Mask t=a[j]&(bit(j)-1);t;) out<<take(t)<<" "<<j<<"\n";
        if(!out) throw std::runtime_error("write error");
    }
    static Graph read(std::istream &in) {
        int n,m,u,v;
        if(!(in>>n>>m)||n<1||n>N||m<0||m>n*(n-1)/2) throw std::runtime_error("bad header");
        Graph g{n};
        while(m--) {
            if(!(in>>u>>v)||u<0||u>=v||v>=n||g.has(u,v)) throw std::runtime_error("bad edge");
            g.flip(u,v);
        }
        std::string extra;
        if(in>>extra) throw std::runtime_error("trailing data");
        return g;
    }
    static Graph decode(const std::string &s) {
        int n=int(s.at(0))-63;
        if(n<1||n>N||s.size()!=1u+(n*(n-1)+11)/12) throw std::runtime_error("bad graph6");
        Graph g{n};
        int k=0;
        for(int j=1;j<n;j++) for(int i=0;i<j;i++,k++)
            if((s[1+k/6]-63)&bit(5-k%6)) g.flip(i,j);
        return g;
    }
};
inline std::vector<Graph> seeds(int order) {
    std::ifstream in("seeds.g6");
    int n,m; std::string s;
    std::vector<Graph> r;
    while(in>>n>>m>>s) if(n==order) {
        Graph g=Graph::decode(s);
        if(g.n!=n||g.edges()!=m) throw std::runtime_error("invalid seed");
        r.push_back(g);
    }
    if(r.empty()) throw std::runtime_error("missing seeds");
    return r;
}
