#include "exact.hpp"
using namespace std;
int main(int argc,char **argv) try {
    bool bad=false;
    for(int k=1;k<argc;k++) {
        ifstream in(argv[k]);
        auto g=Graph::read(in);
        auto start=Clock::now();
        Exact test(g);
        bool b=test.bad();
        cout<<argv[k]<<" "<<g.n<<" "<<g.edges()<<" "<<(b?"BAD":"OK")<<" "
            <<test.supports<<" "<<test.factors<<" "<<test.nodes<<" "<<elapsed(start)<<endl;
        if(b) {
            bad=true;
            for(auto a:{test.red,test.blue}) {
                for(Mask t=test.support;t;) {
                    int u=take(t);
                    for(Mask w=a[u]&t;w;) cout<<u<<"-"<<take(w)<<" ";
                }
                cout<<endl;
            }
        }
    }
    return bad?1:0;
} catch(exception &e) { cerr<<e.what()<<endl; return 2; }
