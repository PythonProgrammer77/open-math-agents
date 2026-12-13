#define main parent_aggregate_driver
#if __has_include("block_propagate.cpp")
#include "block_propagate.cpp"
#else
#include "../../../../coord/ramsey-structure/four-root/block_propagate.cpp"
#endif
#undef main
#include <sstream>
struct Pattern{int graph,multiplicity;A6 matrix;};
int main(int argc,char** argv){
    if(argc!=5)return 2;
    std::ifstream table(argv[1]),shapes(argv[2]),cases(argv[3]);std::ofstream all(argv[4]);
    std::map<std::array<int,4>,std::set<Profile>> correlated;
    int c,ta,tb,m,h,pp,pa,pb,ab;
    while(table>>c>>ta>>tb>>m>>h>>pp>>pa>>pb>>ab){
        correlated[{c,ta,tb,m}].insert({h,pp,pb,pa,ab});
        denom=std::lcm(denom,(long long)h);
    }
    std::map<std::array<int,3>,std::set<Profile>> unmarked;
    for(const auto& [key,items]:correlated)unmarked[{key[0],key[2],key[1]}].insert(items.begin(),items.end());
    for(const auto& [key,items]:unmarked)profiles[key]={items.begin(),items.end()};
    std::vector<Pattern> masks;Pattern p{};
    while(shapes>>p.graph>>p.multiplicity){for(int& z:p.matrix)shapes>>z;masks.push_back(p);}
    std::string line;std::getline(cases,line);int idx=0;
    while(std::getline(cases,line)){
        ++idx;std::istringstream s(line);int d;A4 t;A6 c;s>>d;for(int& z:t)s>>z;for(int& z:c)s>>z;
        if(t!=A4({1,2,3,4}))continue;
        System initial(d,t,c);System unrestricted=initial;int base=unrestricted.verify();
        int local=0,scoreok=0,ok=0,weighted=0;int first=-1;
        for(const auto& m:masks){
            System S=initial;bool applicable=true;long long upper=0;
            for(int z=0;z<6;z++){
                auto& L=S.links[z];auto comp=em[5-z];int a=std::countr_zero(unsigned(comp)),b=std::countr_zero(unsigned(comp^(1<<a)));
                auto it=correlated.find({c[z],t[a],t[b],m.matrix[5-z]});
                if(it==correlated.end()){applicable=false;break;}
                L.domain.assign(it->second.begin(),it->second.end());
                long long bscore=-(1LL<<60);for(const auto& k:L.domain)bscore=std::max(bscore,S.score(L,k));upper+=bscore;
            }
            if(!applicable){all<<idx<<" "<<m.graph<<" L\n";continue;}++local;
            if(upper*67<3*denom){all<<idx<<" "<<m.graph<<" S\n";continue;}++scoreok;
            int status=S.verify();all<<idx<<" "<<m.graph<<" "<<status<<"\n";
            if(status==0){++ok;weighted+=m.multiplicity;if(first<0)first=m.graph;}
        }
        std::cout<<idx<<' '<<d<<' '<<base<<' '<<local<<' '<<scoreok<<' '<<ok<<' '<<weighted<<' '<<first<<'\n'<<std::flush;
    }
}
