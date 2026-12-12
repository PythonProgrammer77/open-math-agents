// Independent complete replay. Use subset transforms, then optimize total
// exterior-column size at each allowed triangle budget instead of optimizing
// triangle count at each size as in the producer.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using Mask=std::uint32_t;
constexpr int n=24;
constexpr Mask extent=1u<<n,maskAll=extent-1;
void ensure(bool b) { if(!b) throw std::runtime_error("profile mismatch"); }
int main(int argc,char** argv) {
    ensure(argc==3);
    std::ifstream gs(argv[1]), cert(argv[2]);ensure(gs.good()&&cert.good());
    std::vector<std::uint8_t> tri(extent),illegal(extent);
    int id=0,checked=0,enhanced=0;
    std::string graph,record;
    while(std::getline(gs,graph)) {
        ++id;ensure(graph.size()==47&&graph[0]=='W');
        int e=0;
        for(unsigned k=1;k<graph.size();++k)e+=std::popcount(unsigned(graph[k]-63));
        if(e<128) continue;
        ensure(bool(std::getline(cert,record)));
        std::istringstream in(record);int givenID,givenE,givenT,givenD;
        ensure(bool(in>>givenID>>givenE>>givenT>>givenD)&&givenID==id&&givenE==e);
        std::fill(tri.begin(),tri.end(),0);std::fill(illegal.begin(),illegal.end(),0);
        auto edge=[&](int x,int y){
            int p=y*(y-1)/2+x;
            return (graph[1+p/6]-63)>>(5-p%6)&1;
        };
        int triangles=0;
        for(int a=0;a<n;++a)for(int b=a+1;b<n;++b)for(int c=b+1;c<n;++c) {
            int edges=edge(a,b)+edge(a,c)+edge(b,c);
            Mask abc=(1u<<a)|(1u<<b)|(1u<<c);
            if(edges==3) { tri[abc]=1; ++triangles; }
            if(!edges) for(int d=c+1;d<n;++d)
                if(!edge(a,d)&&!edge(b,d)&&!edge(c,d)) illegal[abc|(1u<<d)]=1;
        }
        ensure(triangles<256&&triangles==givenT);
        for(Mask bit=1;bit<extent;bit*=2)for(Mask i=0;i<extent;i+=2*bit)
            for(Mask j=0;j<bit;++j){
                tri[i+bit+j]+=tri[i+j];illegal[i+bit+j]|=illegal[i+j];
            }
        std::array<int,25> minima;minima.fill(10000);
        for(Mask s=0;s<extent;++s) if(!illegal[s]){
            int k=std::popcount(s);minima[k]=std::min(minima[k],int(tri[maskAll^s]));
        }
        for(int m:minima){int actual;ensure(bool(in>>actual)&&actual==(m==10000?-1:m));}
        std::string extra;ensure(!(in>>extra));
        const int budget=3*triangles;
        std::vector<int> best(budget+1,0);
        for(int r=1;r<=18;++r){
            std::vector<int> next(budget+1,10000);
            for(int t=0;t<=budget;++t)for(int k=0;k<=24;++k)
                if(minima[k]<=t) next[t]=std::min(next[t],k+best[t-minima[k]]);
            best.swap(next);
        }
        ensure(best[budget]+120-2*e==givenD);
        if(givenD>24) {
            std::cout<<"catalog "<<id<<" edges "<<e<<" local deficit >= "<<givenD<<"\n";
            ++enhanced;
        }
        ++checked;
    }
    ensure(id==352366&&checked==1027&&!std::getline(cert,record));
    std::cout<<"Verified all "<<checked<<" dense catalog types; "<<enhanced<<" exceed deficit 24.\n";
}
