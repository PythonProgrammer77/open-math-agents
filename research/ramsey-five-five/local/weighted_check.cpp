// Standalone exact verifier for weighted triangle and vertex prices at a 24-root.
// The graph6 line number is one-based, and refers to McKay's complete catalog.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask=std::uint32_t;
constexpr int n=24;
constexpr Mask size=Mask{1}<<n, all=size-1;
const std::array<int,4> price{0,190,153,65};
void need(bool ok) { if(!ok) throw std::runtime_error("invalid graph/certificate"); }

struct Verifier {
    std::vector<std::uint8_t> lowEdges,mixedEdges,highEdges,ind;
    std::vector<std::uint16_t> triangle;
    Verifier():lowEdges(size),mixedEdges(size),highEdges(size),ind(size),triangle(size) {}

    void run(const std::string& row,int id) {
        std::array<Mask,n> adj{};
        std::array<int,n> degree{};
        need(row.size()==47 && row[0]=='W');
        for(int j=1;j<n;++j) for(int i=0;i<j;++i) {
            int k=j*(j-1)/2+i, x=row[1+k/6]-63;
            need(x>=0&&x<64);
            if((x>>(5-k%6))&1) { adj[i]|=1u<<j; adj[j]|=1u<<i; }
        }
        Mask high=0;
        int baseline=0,edges=0,directTriangles=0;
        for(int i=0;i<n;++i) {
            degree[i]=std::popcount(adj[i]);
            if(degree[i]>=11) high|=1u<<i;
            edges+=degree[i];
            baseline+=(degree[i]>=11?739:1000)*(degree[i]-4);
        }
        for(int i=0;i<n;++i) for(int j=0;j<i;++j) for(int k=0;k<j;++k)
            if((adj[i]>>j&1)&&(adj[i]>>k&1)&&(adj[j]>>k&1))
                directTriangles+=price[((high>>i)&1)+((high>>j)&1)+((high>>k)&1)];
        need(directTriangles<=65535);
        const Mask low=all^high;
        for(Mask s=1;s<size;++s) {
            int i=std::countr_zero(s);
            Mask tail=s&(s-1),neighbors=tail&adj[i];
            int h=(high>>i)&1,lcount=std::popcount(neighbors&low),hcount=std::popcount(neighbors&high);
            lowEdges[s]=lowEdges[tail]+(h?0:lcount);
            mixedEdges[s]=mixedEdges[tail]+(h?lcount:hcount);
            highEdges[s]=highEdges[tail]+(h?hcount:0);
            triangle[s]=triangle[tail]+price[h]*lowEdges[neighbors]
                               +price[h+1]*mixedEdges[neighbors]+price[h+2]*highEdges[neighbors];
            ind[s]=std::max<int>(ind[tail],1+ind[tail&~adj[i]]);
        }
        need(triangle[all]==directTriangles && edges/2<256);
        int m=100000; unsigned legal=0;
        for(Mask s=0;s<size;++s) if(ind[s]<=3) {
            int cost=1000*std::popcount(s&low)+739*std::popcount(s&high)+triangle[all^s];
            m=std::min(m,cost);
            ++legal;
        }
        int margin=18*m-baseline-3*directTriangles;
        std::cout<<id<<" "<<edges/2<<" "<<std::popcount(high)<<" "<<m<<" "
                 <<directTriangles<<" "<<baseline<<" "<<margin<<" "<<legal<<"\n";
    }
};

int main(int argc,char** argv) {
    need(argc==3);
    std::ifstream catalog(argv[1]), ids(argv[2]);
    need(ids.good()&&catalog.good());
    std::vector<int> wanted; int item;
    while(ids>>item) {need(item>=1&&item<=352366);wanted.push_back(item);}
    need(ids.eof() && !wanted.empty());
    std::sort(wanted.begin(),wanted.end());
    need(std::unique(wanted.begin(),wanted.end())==wanted.end());
    Verifier verifier;
    int index=0;std::size_t at=0;
    std::string line;
    while(std::getline(catalog,line)) {
        ++index;
        if(at<wanted.size()&&index==wanted[at]) { verifier.run(line,index);++at; }
    }
    need(index==352366&&at==wanted.size());
}
