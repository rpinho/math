// Finish the upper bounds from locally generated enumeration levels.
// Every rejection must exhibit two cycles.
#include "certificate.hpp"
#include <numeric>
using namespace std;


uint64_t rejected=0;
void reject(const Graph &g) {
    Exact solver(g);
    if(!solver.bad()) {
        g.write(cerr);
        throw runtime_error("surviving extension");
    }
    verifyPair(g,solver);
    ++rejected;
}

void degree5(const char *file) {
    ifstream in(file);
    string s;
    int count=0;
    while(in>>s) {
        Graph g=Graph::decode(s);
        require(g.n==14 && g.edges()==44 && !Exact(g).bad());
        ++count;
        g.n=15;
        for(Mask x=0;x<bit(14);x++) if(sizeOf(x)==5) {
            Graph h=g;
            for(Mask t=x;t;) h.flip(14,take(t));
            reject(h);
        }
    }
    require(count==3 && rejected==6006);
    cout<<"degree5 "<<rejected<<endl;
}

void adjacent(istream &in,int m) {
    uint64_t begin=rejected;
    int count=0, selected=0, eligible=0;
    string s;
    while(in>>s) {
        Graph g=Graph::decode(s);
        require(g.n==13 && g.edges()>=m && g.edges()<=39);
        ++count;
        if(g.edges()!=m) continue;
        ++selected;
        int demand=0;
        Mask both=0,single=0;
        bool possible=true;
        for(int i=0;i<13;i++) {
            int d=sizeOf(g.a[i]);
            if(d<4) possible=false;
            if(d==4) both|=bit(i);
            if(d==5) single|=bit(i);
            demand+=max(0,6-d);
        }
        if(!possible || demand>10 || sizeOf(both)>5) continue;
        ++eligible;
        g.n=15; g.flip(13,14);
        // Each new vertex has five neighbours among the old vertices.
        for(Mask x=0;x<bit(13);x++) if(sizeOf(x)==5 && (x&both)==both) {
            Mask need=both|(single&~x);
            if(sizeOf(need)>5) continue;
            Mask optional=(bit(13)-1)^need;
            for(Mask z=optional;;z=(z-1)&optional) {
                Mask y=z|need;
                if(x<=y && sizeOf(y)==5) {
                    Graph h=g;
                    for(Mask t=x;t;) h.flip(13,take(t));
                    for(Mask t=y;t;) h.flip(14,take(t));
                    reject(h);
                }
                if(!z) break;
            }
        }
    }
    if(m==38) require(count==36943 && selected==36779);
    else require(count==36980 && selected==37);
    cout<<"adjacent "<<count<<" "<<selected<<" "<<eligible<<" "<<rejected-begin<<endl;
}

// Seven independent degree-six vertices have neighbourhoods in an
// eight-set. Encode each row by its two omitted columns. In the
// lexicographically minimum row list over row and column permutations,
// rows are sorted and columns first appear in order 0,1,... .
void independent(Graph &g,int row,int last,int used) {
    if(row==7) { reject(g); return; }
    for(int i=0;i<=min(6,used);i++)
        for(int j=i+1;j<=min(7,max(used,i+1));j++) {
            if(8*i+j<last) continue;
            Graph h=g;
            for(int k=0;k<8;k++) if(k!=i && k!=j) h.flip(row,7+k);
            independent(h,row+1,8*i+j,max(used,j+1));
        }
}
int main(int argc, char **argv) {
    auto start=Clock::now();
    degree5(argc>1?argv[1]:"L14.g6");
    adjacent(cin,38);
    auto startIndependent=rejected;
    Graph g{15};
    independent(g,0,0,0);
    cout<<"independent "<<rejected-startIndependent<<"\ntotal "<<rejected<<" "<<elapsed(start)<<endl;
    if(argc<3) return 0;
    require(argc==4);
    // A hypothetical 48-edge graph of minimum degree six has at
    // least nine degree-six vertices, too many to be independent.
    ifstream lower(argv[2]);
    adjacent(lower,37);
    ifstream finalLevel(argv[3]);
    string s;
    int count=0, minDeficit=100;
    while(finalLevel>>s) {
        Graph h=Graph::decode(s);
        require(h.n==15 && h.edges()==48 && !Exact(h).bad());
        int need=0;
        for(int i=0;i<15;i++) need+=max(0,6-sizeOf(h.a[i]));
        minDeficit=min(minDeficit,need);
        ++count;
    }
    // Extending by one degree-six vertex can supply only six units.
    require(count==65 && minDeficit>6);
    cout<<"order16 "<<count<<" "<<minDeficit<<" "<<elapsed(start)<<endl;
}
