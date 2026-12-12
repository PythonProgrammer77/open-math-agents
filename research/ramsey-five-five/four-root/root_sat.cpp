#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

using Mask = std::uint64_t;
using Adjacency = std::array<Mask, 44>;

static Mask bit(int i) { return Mask{1} << i; }
static Mask first(int n) { return bit(n) - 1; }
static int index(Mask nonzero) { return std::countr_zero(nonzero); }
static int size(Mask set) { return std::popcount(set); }

struct Graph {
    int n{};
    Adjacency edge{};
};

static Graph graph6(const std::string& word) {
    Graph graph;
    graph.n = word.at(0) - 63;
    const int pairs = graph.n * (graph.n - 1) / 2;
    if (graph.n <= 0 || graph.n > 43 || word.size() != std::size_t(1 + (pairs + 5) / 6)) std::abort();
    int position = 0;
    for (int j = 0; j < graph.n; ++j) {
        for (int i = 0; i < j; ++i, ++position) {
            const int digit = word.at(1 + position / 6) - 63;
            if (digit < 0 || digit > 63) std::abort();
            if ((digit >> (5 - position % 6)) & 1) {
                graph.edge[i] |= bit(j);
                graph.edge[j] |= bit(i);
            }
        }
    }
    return graph;
}

struct Partial {
    int n{};
    Adjacency red{}, blue{};
    void set(int i, int j, bool color) {
        if (i == j || ((color ? blue : red)[i] & bit(j))) std::abort();
        auto& rows = color ? red : blue;
        rows[i] |= bit(j);
        rows[j] |= bit(i);
    }

    // A monochromatic vertex, edge, triangle, or four-clique has at most
    // 24, 13, 4, or 0 common neighbours in its colour.
    static bool forbidden(const Adjacency& a, int i, int j) {
        const Mask common = a[i] & a[j];
        if (size(a[i]) >= 24 || size(a[j]) >= 24 || size(common) > 13) return true;
        for (Mask zs = common; zs; zs &= zs - 1) {
            const int z = index(zs);
            const Mask near = common & a[z];
            if (size(near) > 4 || size(a[i] & a[z]) >= 13 || size(a[j] & a[z]) >= 13) return true;
            for (Mask ts = near; ts; ts &= ts - 1) {
                const int t = index(ts);
                if (near & a[t]) return true;
                if (size(a[i] & a[z] & a[t]) >= 4 || size(a[j] & a[z] & a[t]) >= 4) return true;
            }
        }
        return false;
    }

    bool propagate() {
        for (;;) {
            bool changed = false;
            for (int i = 0; i < n; ++i) {
                const Mask unset = first(n) & ~(first(i+1) | red[i] | blue[i]);
                for (Mask js = unset; js; js &= js - 1) {
                    const int j = index(js);
                    const bool prohibit_r = forbidden(red, i, j);
                    const bool prohibit_b = forbidden(blue, i, j);
                    if (prohibit_r && prohibit_b) return false;
                    if (prohibit_r || prohibit_b) {
                        set(i, j, prohibit_b);
                        changed = true;
                    }
                }
            }
            if (!changed) return true;
        }
    }
};

#include <cstdio>

struct Writer {
    std::ofstream body;std::uint64_t clauses=0;int variables;
    Writer(const std::string& tmp,int start):body(tmp),variables(start){}
    void clause(const std::vector<int>& c) {
        for(int x:c)body<<x<<' ';body<<"0\n";++clauses;
    }
    int fresh(){return ++variables;}
    void atmost(const std::vector<int>& x,int k){
        if(k<0){clause({});return;}
        if(k>=int(x.size()))return;
        if(!k){for(int v:x)clause({-v});return;}
        std::vector<int> prev(k);
        for(int i=0;i<int(x.size());i++){
            std::vector<int> now(k);
            for(int j=0;j<k;j++)now[j]=fresh();
            clause({-x[i],now[0]});
            if(i>0){
                for(int j=0;j<k;j++)clause({-prev[j],now[j]});
                for(int j=1;j<k;j++)clause({-x[i],-prev[j-1],now[j]});
                clause({-x[i],-prev.back()});
            }
            prev=now;
        }
    }
    void lex(const std::vector<int>& a,const std::vector<int>& b){
        int p=0;
        for(int j=0;j<int(a.size());j++){
            std::vector<int> k={-a[j],b[j]};if(p)k.push_back(-p);clause(k);
            if(j+1==int(a.size()))break;
            int q=fresh();std::vector<int> x={-a[j],-b[j],q},y={a[j],b[j],q};
            if(p){x.push_back(-p);y.push_back(-p);}clause(x);clause(y);p=q;
        }
    }
};
int var(int i,int j){if(i>j)std::swap(i,j);return 1+j*(j-1)/2+i;}
int main(int argc,char** argv) {
    if(argc!=3)return 2;std::ifstream input(argv[1]);int n,degree;
    if(!(input>>n>>degree)||n>43||n<5)return 2;
    std::vector<int> mask(n);for(int i=4;i<n;i++)input>>mask[i];
    Partial G;G.n=n;std::vector<std::string> known(n);
    int before=0;
    for(int i=0;i<n;i++)input>>known[i];
    for(int i=0;i<n;i++)for(int j=0;j<i;j++){
        if(known[i][j]!=known[j][i])std::abort();
        if(j<4){int b=i<4?1:bool(mask[i]&int(bit(j)));if(known[i][j]!=('0'+b))std::abort();}
        if(known[i][j]=='?')++before;
        else G.set(i,j,known[i][j]=='1');
    }
    bool consistent=true;
    for(;;){
        if(!G.propagate()){consistent=false;break;}
        bool colored=false;
        if(degree>=0)for(int i=0;i<n;i++){
            int r=size(G.red[i]),b=size(G.blue[i]);if(r>degree||b>n-1-degree){consistent=false;break;}
            if(r==degree||b==n-1-degree){
                Mask unknown=first(n)&~(bit(i)|G.red[i]|G.blue[i]);
                for(Mask z=unknown;z;z&=z-1){G.set(i,index(z),r!=degree);colored=true;}
            }
        }
        if(!consistent||!colored)break;
    }
    const std::string dest=argv[2],tmp=dest+".body";
    Writer w(tmp,n*(n-1)/2);
    if(!consistent)w.clause({});
    int after=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++){
        if(G.red[i]&bit(j))w.clause({var(i,j)});
        else if(G.blue[i]&bit(j))w.clause({-var(i,j)});
        else ++after;
    }
    auto units=w.clauses;
    std::vector<int> lits;lits.reserve(10);
    if(consistent)
    for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++)for(int e=d+1;e<n;e++){
        int five[]={a,b,c,d,e};bool r=false,bl=false;lits.clear();
        for(int i=0;i<5&&!(r&&bl);i++)for(int j=0;j<i;j++){
            int p=five[i],q=five[j];if(G.red[p]&bit(q))r=true;else if(G.blue[p]&bit(q))bl=true;else lits.push_back(var(p,q));
        }
        if(!r)w.clause(lits);
        if(!bl){for(int& l:lits)l=-l;w.clause(lits);}
    }
    auto fives=w.clauses-units;
    if(consistent&&degree>=0)for(int i=0;i<n;i++){
        std::vector<int> pos,neg;
        for(int j=0;j<n;j++)if(i!=j&&!((G.red[i]|G.blue[i])&bit(j))){pos.push_back(var(i,j));neg.push_back(-var(i,j));}
        int needed=degree-size(G.red[i]);w.atmost(pos,needed);w.atmost(neg,int(pos.size())-needed);
    }
    auto counts=w.clauses-units-fives;
    if(consistent)for(int a=4;a<n;){
        int b=a+1;while(b<n&&mask[b]==mask[a])++b;
        for(int j=a+1;j<b;j++){
            // A swap used for symmetry breaking must also preserve any optional preset edges.
            bool preset_twins=true;
            for(int i=0;i<n;i++)if(i!=j && i!=j-1 && known[j-1][i]!=known[j][i]){preset_twins=false;break;}
            if(!preset_twins)continue;
            std::vector<int> left,right;
            for(int i=4;i<a;i++){left.push_back(var(i,j-1));right.push_back(var(i,j));}
            w.lex(left,right);
        }
        a=b;
    }
    w.body.close();std::ofstream out(dest);out<<"p cnf "<<w.variables<<' '<<w.clauses<<'\n';std::ifstream contents(tmp);out<<contents.rdbuf();out.close();std::remove(tmp.c_str());
    std::cout<<n<<' '<<degree<<' '<<before<<' '<<after<<' '<<w.variables<<' '<<w.clauses<<' '<<fives<<' '<<counts<<' '<<(w.clauses-units-fives-counts)<<'\n';
}
