// Partition every order-24 donor by the invariants used by the global model.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
int main(int argc,char** argv) {
    if(argc!=3)throw std::runtime_error("catalog_groups r45_24.g6 size-profile.tsv");
    std::ifstream g(argv[1]),d(argv[2]);if(!g||!d)throw std::runtime_error("input");
    std::map<int,int> deficit;
    std::string s;
    while(std::getline(d,s)) {
        int id,e,t,b;std::istringstream line(s);
        if(!(line>>id>>e>>t>>b)||deficit.contains(id))throw std::runtime_error("profile");
        deficit[id]=b;
    }
    if(deficit.size()!=1027)throw std::runtime_error("profile length");
    // Costs verified separately by the weighted-triangle proof. This row
    // raises the lower bound from the uniform-size relaxation.
    deficit.at(259331)=std::max(29,deficit.at(259331));
    std::map<std::array<int,4>,int> counts;
    int id=0;
    while(std::getline(g,s)) {
        ++id;if(s.size()!=47||s[0]!='W')throw std::runtime_error("graph6");
        std::array<unsigned,24> a{};
        for(int j=1,k=0;j<24;++j)for(int i=0;i<j;++i,++k) {
            if((s[1+k/6]-63)>>(5-k%6)&1){a[i]|=1u<<j;a[j]|=1u<<i;}
        }
        int e=0,t=0,high=0;
        for(int i=0;i<24;++i) {
            e+=std::popcount(a[i]);high+=std::popcount(a[i])>=12;
            for(unsigned r=a[i];r;r&=r-1)t+=std::popcount(a[i]&a[std::countr_zero(r)]);
        }
        if(e%2||t%6||high>8)throw std::runtime_error("incidences");
        int floor=std::max(24,deficit.contains(id)?deficit[id]:0);
        ++counts[{e/2,t/6,floor,high}];
    }
    if(id!=352366)throw std::runtime_error("incomplete catalog");
    for(auto [key,n]:counts)std::cout<<key[0]<<" "<<key[1]<<" "<<key[2]<<" "<<key[3]<<" "<<n<<"\n";
}
