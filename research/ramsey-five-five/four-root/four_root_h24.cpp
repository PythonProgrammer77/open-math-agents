// Exact triangle profiles in a pointed order-24 (4,5) neighborhood.
// A key is the unordered triple (degree of v, common neighbors of the
// opposite edge other than v), for the three vertices of a red triangle.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>

using Mask=std::uint32_t;
using Frequency=std::uint64_t;
static std::array<Frequency,64*64*64> counts{};
int main(int argc,char** argv){
    if(argc!=2)return 2;
    std::ifstream input(argv[1]);if(!input)return 3;
    std::string line;Frequency rows=0,triangles=0;
    while(std::getline(input,line)){
        if(line.size()!=47||line.at(0)!='W')throw std::runtime_error("invalid graph6 order-24 row");
        std::array<Mask,24> neighbors{};
        for(int j=0,k=0;j<24;++j)for(int i=0;i<j;++i,++k)
            if((line.at(1+k/6)-63)>>(5-k%6)&1){neighbors[i]|=Mask{1}<<j;neighbors[j]|=Mask{1}<<i;}
        std::array<unsigned,24> degrees{};
        for(int i=0;i<24;++i)degrees[i]=std::popcount(neighbors[i]);
        for(int i=0;i<24;++i){Mask later=neighbors[i]&(~Mask{0}<<(i+1));
            for(Mask rest=later;rest;rest&=rest-1){unsigned j=std::countr_zero(rest);Mask meet=later&neighbors[j]&(~Mask{0}<<(j+1));
                unsigned t_k=std::popcount(neighbors[i]&neighbors[j])-1;
                for(;meet;meet&=meet-1){unsigned k=std::countr_zero(meet);
                    unsigned t_i=std::popcount(neighbors[j]&neighbors[k])-1;
                    unsigned t_j=std::popcount(neighbors[k]&neighbors[i])-1;
                    if(t_i>3||t_j>3||t_k>3)throw std::runtime_error("red triangle has five common extension vertices");
                    std::array<unsigned,3> key{4*degrees[i]+t_i,4*degrees[j]+t_j,4*degrees[k]+t_k};
                    std::sort(key.begin(),key.end());++counts[(key[0]*64+key[1])*64+key[2]];++triangles;
                }
            }
        }
        ++rows;
    }
    unsigned types=0;
    std::cout<<"degree1\tcell1\tdegree2\tcell2\tdegree3\tcell3\toccurrences\n";
    for(unsigned id=0;id<counts.size();++id)if(counts[id]){
        unsigned a=id/4096,b=id/64%64,c=id%64;
        std::cout<<a/4<<'\t'<<a%4<<'\t'<<b/4<<'\t'<<b%4<<'\t'<<c/4<<'\t'<<c%4<<'\t'<<counts[id]<<'\n';++types;
    }
    std::cerr<<rows<<" catalogue graphs, "<<triangles<<" red triangles, "<<types<<" distinct profiles\n";
    return rows==352366?0:4;
}
