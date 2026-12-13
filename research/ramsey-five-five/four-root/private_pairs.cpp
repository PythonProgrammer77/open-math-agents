// For two red-marked subsets of a (4,4)-private class, compute the exact
// maximum ambient order (up to the supplied complete catalogs).
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using Mask=unsigned;
using Graph=std::vector<Mask>;
using Cube=std::array<std::array<std::array<int,4>,9>,9>;
Graph decode(const std::string& line){
    int n=line.at(0)-63,k=0;Graph g(n);
    for(int v=0;v<n;++v)for(int w=0;w<v;++w,++k){
        if(((line.at(1+k/6)-63)>>(5-k%6))&1){g[v]|=1u<<w; g[w]|=1u<<v;}
    }
    return g;
}
void profile(const Graph& g,Cube& possible){
    const int n=g.size();const Mask end=1u<<n;
    std::vector<unsigned char> independent(end),alpha(end),triangle_free(end);
    independent[0]=triangle_free[0]=1;std::vector<Mask> maximal;
    for(Mask s=1;s<end;++s){
        int v=std::countr_zero(s);Mask rest=s&(s-1);
        independent[s]=independent[rest] && !(g[v]&rest);
        alpha[s]=std::max(int(alpha[rest]),1+alpha[rest&~g[v]]);
        triangle_free[s]=triangle_free[rest] && independent[g[v]&rest];
    }
    assert(alpha[end-1]<=3);
    for(Mask s=1;s<end;++s)if(triangle_free[s]){
        Mask missing=(end-1)^s;
        while(missing && !triangle_free[s|(missing&-missing)])missing&=missing-1;
        if(!missing){assert(std::popcount(s)<=8);maximal.push_back(s);}
    }
    for(auto a:maximal)for(auto b:maximal){
        auto& by_intersection=possible[std::popcount(a)][std::popcount(b)];
        int size=std::popcount(a|b);
        for(int s=0;s<=alpha[a&b];++s)by_intersection[s]=std::max(by_intersection[s],size);
    }
}
int main(int argc,char** argv){
    if(argc<2)return 2;std::cout<<"p u v s eligible witness\n";
    for(int f=1;f<argc;++f){
        std::ifstream in(argv[f]);assert(in);Cube possible{};for(auto& row:possible)for(auto& cell:row)cell.fill(-1);
        int count=0,n=0;std::string line;
        while(in>>line){auto g=decode(line);n=g.size();profile(g,possible);++count;}
        std::cerr<<"order "<<n<<" catalogs "<<count<<'\n';
        for(int u=0;u<=8;++u)for(int v=u;v<=8;++v)for(int s=0;s<=std::min(3,u);++s){
            int best=-1;for(int a=u;a<=8;++a)for(int b=v;b<=8;++b)best=std::max(best,possible[a][b][s]);
            if(u+v-s<=n)std::cout<<n<<' '<<u<<' '<<v<<' '<<s<<' '<<int(best>=u+v-s)<<' '<<best<<'\n';
        }
    }
}
