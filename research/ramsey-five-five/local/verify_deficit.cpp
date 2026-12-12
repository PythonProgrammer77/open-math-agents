// Verify the scalar triangle bound in each dense 24-vertex (4,5) graph.
// Inputs are the primary r45_24.g6 catalog and certificates.tsv (index, signed slope).
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <sstream>
#include <string>
#include <vector>

static constexpr unsigned n = 24, count = 1u<<n, all = count-1;
using Graph = std::array<unsigned,n>;
void require(bool pass,const char* message) { if (!pass) throw std::runtime_error(message); }

Graph decode(const std::string& line) {
    require(line.size()==47 && line.front()=='W',"invalid graph6 length or order");
    Graph graph{};
    unsigned u=0,v=1;
    for(std::size_t i=1;i<line.size();++i){
        unsigned digit=line[i]-63;
        require(digit<64,"invalid graph6 digit");
        for(unsigned bit=32;bit && v<n;bit/=2){
            if(digit&bit){ graph[u]|=1u<<v; graph[v]|=1u<<u; }
            if(++u==v){++v;u=0;}
        }
    }
    require(v==n,"incomplete graph6");
    return graph;
}

int main(int argc,char** argv) {
    require(argc==3,"supply r45_24.g6 and certificates.tsv");
    std::ifstream catalog(argv[1]), prices(argv[2]);
    require(catalog.good() && prices.good(),"input files");
    std::vector<unsigned char> triangles(count), forbidden(count);
    std::string line;
    unsigned index=0, seen=0;
    int least_margin=std::numeric_limits<int>::max();
    while(std::getline(catalog,line)){
        ++index;
        unsigned edges=0;
        for(std::size_t i=1;i<line.size();++i)edges+=std::popcount(unsigned(line[i]-63));
        if(edges<128) continue;
        Graph graph=decode(line);
        std::string record;
        require(bool(std::getline(prices,record)),"missing price line");
        std::istringstream fields(record);
        unsigned id; require(bool(fields>>id) && id==index,"catalog index mismatch");
        std::vector<int> listed;
        for(int value; fields>>value;)listed.push_back(value);
        require(listed.size()==1 || listed.size()==24,"wrong price count");
        std::array<int,n> slope;
        for(unsigned i=0;i<n;++i) {
            slope[i]=listed.size()==1 ? listed[0] : listed[i];
            require(-200<=slope[i] && slope[i]<0,"invalid price");
        }
        std::fill(triangles.begin(),triangles.end(),0);
        std::fill(forbidden.begin(),forbidden.end(),0);
        unsigned all_triangles=0;
        for(unsigned i=0;i<n;++i)for(unsigned j=i+1;j<n;++j)for(unsigned k=j+1;k<n;++k){
            const unsigned a=1u<<i,b=1u<<j,c=1u<<k;
            if ((graph[i]&b) && (graph[i]&c) && (graph[j]&c)) {
                triangles[a|b|c]=1;
                ++all_triangles;
            } else if(!((graph[i]&b)|(graph[i]&c)|(graph[j]&c))){
                for(unsigned h=k+1;h<n;++h){
                    const unsigned d=1u<<h;
                    if(!((graph[i]|graph[j]|graph[k])&d))forbidden[a|b|c|d]=1;
                }
            }
        }
        require(all_triangles<256,"triangle counter would overflow");
        // Sum over all submasks for triangle indicators and take OR over all
        // submasks for indicators of independent four-sets.
        for(unsigned bit=1;bit<count;bit*=2){
            for(unsigned block=0;block<count;block+=2*bit){
                for(unsigned j=0;j<bit;++j){
                    triangles[block+bit+j]+=triangles[block+j];
                    forbidden[block+bit+j]|=forbidden[block+j];
                }
            }
        }
        require(triangles[all]==all_triangles,"transform consistency");
        int minimum=std::numeric_limits<int>::max();
        if (listed.size()==1) {
            for(unsigned x=0;x<count;++x)
                if(!forbidden[all^x])
                    minimum=std::min(minimum,12*int(triangles[x])+slope[0]*std::popcount(x));
        } else {
            std::vector<int16_t> price_sum(count);
            for(unsigned x=0;x<count;++x){
                if(x){const unsigned high=std::bit_width(x)-1;price_sum[x]=price_sum[x^(1u<<high)]+slope[high];}
                if(!forbidden[all^x])
                    minimum=std::min(minimum,12*int(triangles[x])+int(price_sum[x]));
            }
        }
        int baseline=0;
        for(unsigned i=0;i<n;++i) baseline+=slope[i]*(23-std::popcount(graph[i]));
        int margin=18*minimum-baseline-36*int(all_triangles);
        int max_price=-*std::min_element(slope.begin(),slope.end());
        int minimum_deficit=(margin+max_price-1)/max_price;
        require(margin>3*max_price,"three deficits would satisfy the local inequality");
        least_margin=std::min(least_margin,margin);
        ++seen;
        std::cout<<index<<" "<<edges<<" "<<all_triangles<<" "<<minimum<<" "<<margin<<" "<<minimum_deficit<<"\n";
    }
    std::string extra;
    require(index==352366 && seen==1027 && !(prices>>extra),"catalog or price stream length");
    std::cout<<"verified "<<seen<<" of "<<index<<" graphs; smallest positive scaled margin "<<least_margin<<"\n";
}
