#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using Mask = uint64_t;
using namespace std;
int bitno(Mask mask) { return countr_zero(mask); }
int count(Mask mask) { return popcount(mask); }
Mask bit(int vertex) { return Mask(1) << vertex; }
Mask all(int order) { return bit(order)-1; }
struct Graph {
    int n{};
    array<Mask,50> adj{};
};
Graph read_graph(const string& path) {
    ifstream in(path);
    string line;
    Graph graph;
    while (getline(in,line)) {
        if (line.empty() || line[0]=='#') continue;
        for (int j=0;j<int(line.size());++j)
            if (line[j]=='1') graph.adj[graph.n] |= bit(j);
        ++graph.n;
    }
    if (graph.n<10 || graph.n>43) abort();
    for(int i=0;i<graph.n;++i) {
        if (graph.adj[i]&bit(i)) abort();
        for(int j=0;j<graph.n;++j)
            if (bool(graph.adj[i]&bit(j))!=bool(graph.adj[j]&bit(i))) abort();
    }
    return graph;
}
bool clique(const Graph& G, Mask v, int k) {
    if (k==0) return true;
    if (k==1) return v!=0;
    while (count(v)>=k) {
        int i=bitno(v);
        v&=v-1;
        if (clique(G,v&G.adj[i],k-1)) return true;
    }
    return false;
}
Graph complement(Graph G) {
    for (int i=0;i<G.n;++i) G.adj[i] ^= all(G.n)^bit(i);
    return G;
}
void cliques(const Graph& G, Mask v, int k, Mask chosen, vector<Mask>& out) {
    if (k==0) {out.push_back(chosen);return;}
    while (count(v)>=k) {
        int i=bitno(v);
        v&=v-1;
        cliques(G,v&G.adj[i],k-1,chosen|bit(i),out);
    }
}
struct Template {
    Graph red, blue;
    vector<Mask> forbid_ones, forbid_zeros;
    vector<Mask> rows;
    int calls=0;
    explicit Template(Graph graph) : red(graph), blue(complement(graph)) {
        cliques(red,all(red.n),4,0,forbid_ones);
        cliques(blue,all(red.n),4,0,forbid_zeros);
    }
    bool propagate_side(const vector<Mask>& clauses, Mask forbidden, Mask free, Mask& forced) {
        for (Mask q:clauses) if (!(q&forbidden)) {
            Mask m=q&free;
            if (m==0) return false;
            if ((m&(m-1))==0) forced|=m;
        }
        return true;
    }
    void enumerate(Mask yes, Mask no) {
        ++calls;
        Mask free=all(red.n) & ~(yes|no);
        while (true) {
            Mask positive=0, negative=0;
            if (!propagate_side(forbid_ones,no,free,negative)) return;
            if (!propagate_side(forbid_zeros,yes,free,positive)) return;
            if (positive&negative) return;
            if (!(positive|negative)) break;
            yes|=positive;no|=negative;
            free &= ~(positive|negative);
        }
        if (!free) { rows.push_back(yes);return; }
        array<unsigned,50> score{};
        auto sides=[&](const vector<Mask>& clauses, Mask satisfied){
            for (Mask q:clauses) if (!(q&satisfied)) {
                Mask m=q&free;
                unsigned weight=1U<<(4*(4-count(m)));
                while(m) {score[bitno(m)]+=weight;m&=m-1;}
            }
        };
        sides(forbid_ones,no);
        sides(forbid_zeros,yes);
        int best=bitno(free);
        for(Mask f=free;f;f&=f-1) if(score[bitno(f)]>score[best]) best=bitno(f);
        enumerate(yes|bit(best),no);
        enumerate(yes,no|bit(best));
    }
};
void save(const Graph& G,const string& path) {
    ofstream out(path);
    for(int i=0;i<G.n;++i) {
        for(int j=0;j<G.n;++j) out<<bool(G.adj[i]&bit(j));
        out<<'\n';
    }
}
// Retain only rows which can coexist with each previously selected vertex.
struct Search {
    Template T;
    string prefix;
    int target, max_saved, max_reached;
    uint64_t attempts=0;
    bool stop=false;
    struct Row {int index;};
    Search(Graph G, string path, int goal, int saved):T(G),prefix(path),target(goal),max_saved(saved),max_reached(G.n){}
    unsigned pair(Mask first, Mask second) {
        unsigned choices=0;
        if(!clique(T.red,first&second,3)) choices|=1;
        if(!clique(T.blue,all(T.red.n)&~(first|second),3)) choices|=2;
        return choices;
    }
    void explore(Graph G,const vector<int>& options) {
        max_reached=max(max_reached,G.n);
        if(G.n>max_saved) {
            if(clique(G,all(G.n),5)||clique(complement(G),all(G.n),5)) abort();
            max_saved=G.n; save(G,prefix+"-order"+to_string(G.n)+".adj");
        }
        if(G.n==target) {stop=true;return;}
        Graph B=complement(G);
        for(int i=0;i<int(options.size())&&!stop;++i) {
            int ix=options[i];
            const Mask base=T.rows[ix];
            vector<Mask> masks{base};
            for(int j=T.red.n;j<G.n;++j) {
                Mask other=G.adj[j]&all(T.red.n);
                unsigned allowed=pair(base,other);
                if(!allowed) abort(); // Options satisfy all previous pair-compatibility filters.
                if(allowed==3) {
                    int start=masks.size();
                    for(int k=0;k<start;++k) masks.push_back(masks[k]|bit(j));
                }else if(allowed==1) {
                    for(Mask& m:masks) m|=bit(j);
                }
            }
            vector<int> next_options;bool options_ready=false;
            for(Mask yes:masks) {
                ++attempts;
                if(clique(G,yes,4)||clique(B,all(G.n)^yes,4)) continue;
                if(!options_ready) {
                    // Repetition of rows is allowed precisely when the pair test permits it.
                    for(int j=i;j<int(options.size());++j)
                        if(pair(base,T.rows[options[j]])) next_options.push_back(options[j]);
                    options_ready=true;
                }
                Graph next=G;next.adj[G.n]=yes;
                for(Mask m=yes;m;m&=m-1) next.adj[bitno(m)]|=bit(G.n);
                ++next.n; explore(next,next_options);
                if(stop) return;
            }
        }
    }
    void extend(Graph G,int unused) {
        vector<int> options;
        for(int i=0;i<int(T.rows.size());++i) options.push_back(i);
        explore(G,options);
    }
};
int main(int argc,char** argv) {
    if (argc!=5) return 2;
    const string path=argv[1], output=argv[4];
    int target=atoi(argv[2]);
    Graph input=read_graph(path);
    if(clique(input,all(input.n),5)||clique(complement(input),all(input.n),5)) return 3;
    ifstream masks(argv[3]);
    string line;
    int processed=0;
    while(getline(masks,line)) {
        Mask del=stoull(line,nullptr,16);
        Graph core; vector<int> kept;
        for(int i=0;i<input.n;++i) if (!(del&bit(i))) kept.push_back(i);
        core.n=kept.size();
        for(int i=0;i<core.n;++i)
            for(int j=0;j<core.n;++j) if(input.adj[kept[i]]&bit(kept[j])) core.adj[i]|=bit(j);
        string label=output+"-"+line;
        Search search(core,label,target,input.n);
        search.T.enumerate(0,0);
        if (const char* output_rows=getenv("RAMSEY_ROWS")) {
            ofstream certificate(output_rows,ios::app);
            certificate<<line;
            for (Mask row:search.T.rows) certificate<<" "<<hex<<row;
            certificate<<"\n";
        }
        search.extend(core,0);
        cout<<line<<" "<<core.n<<" "<<search.T.forbid_ones.size()<<" "<<search.T.forbid_zeros.size()<<" "<<search.T.rows.size()<<" "<<search.T.calls<<" "<<search.attempts<<" "<<search.max_reached<<"\n"<<flush;
        if(search.stop) break;
        ++processed;
    }
}
