// Exact integer relaxation: put each of the 18 exterior columns into a size
// class. Compute the least possible total size subject to aggregate triangle slots.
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
constexpr Mask size=1u<<24, all=size-1;
void require(bool v) { if(!v) throw std::runtime_error("bad catalog input"); }
int main(int argc,char** argv) {
    require(argc==2);
    std::ifstream f(argv[1]); require(f.good());
    std::vector<std::uint8_t> edges(size),tri(size),alpha(size),weight(size);
    for(Mask s=0;s<size;++s)weight[s]=std::popcount(s);
    int id=0,covered=0;
    std::string line;
    while(std::getline(f,line)) {
        ++id;require(line.size()==47&&line[0]=='W');
        int e=0;
        for(int i=1;i<47;++i)e+=std::popcount(unsigned(line[i]-63));
        if(e<128)continue;
        std::array<Mask,24> adj{};
        for(int j=1,k=0;j<24;++j)for(int i=0;i<j;++i,++k)
            if(((line[1+k/6]-63)>>(5-k%6))&1) {adj[i]|=1u<<j;adj[j]|=1u<<i;}
        int allTri=0;
        for(int i=0;i<24;++i)for(int j=0;j<i;++j)if((adj[i]>>j)&1)
            allTri+=std::popcount(adj[i]&adj[j]);
        require(allTri%3==0&&allTri/3<256);
        for(Mask s=1;s<size;++s) {
            int i=std::countr_zero(s);
            Mask rest=s&(s-1),nbr=rest&adj[i];
            edges[s]=edges[rest]+weight[nbr];
            tri[s]=tri[rest]+edges[nbr];
            alpha[s]=std::max<int>(alpha[rest],1+alpha[rest&~adj[i]]);
        }
        require(tri[all]==allTri/3&&edges[all]==e);
        constexpr int absent=10000;
        std::array<int,25> mins;mins.fill(absent);
        for(Mask s=0;s<size;++s)if(alpha[s]<=3)
            mins[weight[s]]=std::min<int>(mins[weight[s]],tri[all^s]);
        std::array<int,18*24+1> dp;dp.fill(absent);dp[0]=0;
        for(int step=0;step<18;++step) {
            std::array<int,18*24+1> next;next.fill(absent);
            for(int k=0;k<=24;++k)if(mins[k]!=absent)
                for(int i=0;i<=step*24;++i)next[i+k]=std::min(next[i+k],dp[i]+mins[k]);
            dp=next;
        }
        int total=0;
        while(total<=18*24&&dp[total]>allTri)++total;
        require(total<=18*24);
        std::cout<<id<<" "<<e<<" "<<allTri/3<<" "<<total+120-2*e;
        for(int x:mins)std::cout<<" "<<(x==absent?-1:x);
        std::cout<<'\n';
        ++covered;
    }
    require(id==352366&&covered==1027);
}
