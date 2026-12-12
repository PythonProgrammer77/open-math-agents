// Independent coverage check. Count kernel dimension and small supports
// separately. A verified five-set accounts for each remaining cut class.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;
constexpr int order = 42;
constexpr Mask universe = (Mask{1} << order) - 1;
using Windows = std::map<std::pair<int,Mask>,std::set<Mask>>;
void check(bool ok) { if (!ok) throw std::runtime_error("certificate failure"); }

bool edge(const std::string& g, int i, int j) {
    if (j<i) std::swap(i,j);
    int pos=j*(j-1)/2+i;
    return ((g.at(1+pos/6)-63) >> (5-pos%6)) & 1;
}

std::vector<int> vertices(Mask x) {
    std::vector<int> result;
    for (int i=0;i<order;++i) if ((x>>i)&1) result.push_back(i);
    return result;
}

void checkBlock(const std::string& g, Mask row) {
    auto vs=vertices(row);
    check(vs.size()==8 && row<=universe);
    int ones=0;
    bool odd=edge(g,vs[0],vs[1])^edge(g,vs[1],vs[2])^edge(g,vs[0],vs[2]);
    for(int i:vs) for(int j:vs) if(i<j) {
        ones+=edge(g,i,j);
        for(int k:vs) if(j<k)
            check((edge(g,i,j)^edge(g,j,k)^edge(g,i,k))==odd);
    }
    check(ones==(odd?12:16));
}

// The certificate's five vertices must really be monochromatic after switching.
Windows readWitnesses(std::istream& in, const std::vector<std::string>& graphs, int d) {
    Windows w;
    int graph,color;
    Mask removed,cut,five;
    while(in>>graph>>removed>>cut>>five>>color) {
        check(graph>=1 && graph<=int(graphs.size()) && (color==0 || color==1));
        check(std::popcount(removed)==d && removed<=universe);
        Mask body=universe^removed;
        check(!(cut&~body) && !(cut&(body&-body)));
        check(std::max(std::popcount(cut),std::popcount(body^cut))<37);
        check(std::popcount(five)==5 && !(five&~body));
        for(int i:vertices(five)) for(int j:vertices(five)) if(i<j)
            check((edge(graphs[graph-1],i,j)^((cut>>i)&1)^((cut>>j)&1))==bool(color));
        check(w[{graph,removed}].insert(cut).second);
    }
    check(in.eof());
    return w;
}

struct Counter {
    const std::vector<Mask>& rows;
    const Windows& witnesses;
    int graph,d;
    std::uint64_t windows=0,large=0;

    void window(Mask deleted) {
        ++windows;
        int n=order-d;
        std::array<Mask,order> basis{};
        int rank=0;
        for(auto row:rows) if(!(row&deleted)) {
            while(row) {
                int j=std::bit_width(row)-1;
                if(!basis[j]) { basis[j]=row; ++rank; break; }
                row^=basis[j];
            }
            if(rank==n-1) break;
        }
        auto it=witnesses.find({graph,deleted});
        if(rank==n-1) { check(it==witnesses.end()); return; }
        // Each column signature fits in 42 bits. A support satisfies every
        // equation exactly when the XOR of its column signatures is zero.
        std::array<Mask,order> column{};
        auto list=vertices(universe^deleted);
        for(int i:list) for(int j=0;j<order;++j) if((basis[j]>>i)&1) column[i]|=Mask{1}<<j;
        std::uint64_t small=1, certified=0;
        int maxSmall=n-37;
        for(int i:list) {
            small+=column[i]==0;
            for(int j:list) if(j>i) {
                small+=column[i]==column[j];
                if(maxSmall==3) for(int k:list) if(k>j)
                    small+=(column[i]^column[j]^column[k])==0;
            }
        }
        if(it!=witnesses.end()) for(Mask cut:it->second) {
            for(Mask equation:basis) check(std::popcount(equation&cut)%2==0);
            ++certified;
        }
        // Complementing a cut does not change the graph and acts freely.
        check(small+certified==(std::uint64_t{1}<<(n-rank-1)));
        large+=certified;
    }
};

int main(int argc,char** argv) {
    check(argc==5);
    int d=std::stoi(argv[3]); check(d==2||d==3);
    std::ifstream gs(argv[1]),rs(argv[2]),ws(argv[4]);
    check(gs.good()&&rs.good()&&ws.good());
    std::vector<std::string> graphs;
    std::string line;
    while(std::getline(gs,line)) { check(line.size()==145&&line[0]=='i'); graphs.push_back(line); }
    check(graphs.size()==328);
    auto w=readWitnesses(ws,graphs,d);
    std::uint64_t windows=0,large=0;
    for(int id=1;id<=328;++id) {
        check(bool(std::getline(rs,line)));
        std::istringstream input(line); int label; check(bool(input>>label)&&label==id);
        std::vector<Mask> rows; Mask row;
        while(input>>row) { checkBlock(graphs[id-1],row); rows.push_back(row); }
        check(input.eof());
        Counter c{rows,w,id,d};
        for(int i=0;i<order;++i) for(int j=0;j<i;++j) {
            Mask pair=(Mask{1}<<i)|(Mask{1}<<j);
            if(d==2) c.window(pair);
            else for(int k=0;k<j;++k) c.window(pair|(Mask{1}<<k));
        }
        windows+=c.windows; large+=c.large;
    }
    check(!std::getline(rs,line));
    std::uint64_t records=0;
    for(const auto& entry:w) records+=entry.second.size();
    check(records==large && windows==(d==2?282408:3765440));
    std::cout<<windows<<" windows. All kernel classes covered; "<<large<<" five-set witnesses verified.\n";
}
