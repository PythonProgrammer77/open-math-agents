#define main parent_aggregate_driver
#if __has_include("block_propagate.cpp")
#include "block_propagate.cpp"
#else
#include "../../../../coord/ramsey-structure/four-root/block_propagate.cpp"
#endif
#undef main
#include <sstream>
struct Pattern { std::string status;A6 matrices{}; };
int main(int argc,char** argv){
    if(argc!=4)return 2;std::ifstream tab(argv[1]),cases(argv[2]),audits(argv[3]);
    std::map<std::array<int,4>,std::set<Profile>> full;std::map<std::array<int,3>,std::set<Profile>> coarse;
    int n,ta,tb,m,h,pp,pa,pb,xy;
    while(tab>>n>>ta>>tb>>m>>h>>pp>>pa>>pb>>xy){Profile z{h,pp,pb,pa,xy};full[{n,ta,tb,m}].insert(z);coarse[{n,tb,ta}].insert(z);denom=std::lcm(denom,(long long)h);}
    for(auto& [k,v]:coarse)profiles[k]={v.begin(),v.end()};
    std::string line;std::getline(cases,line);int id=0;
    while(std::getline(cases,line)){
        ++id;std::istringstream cs(line);int d;A4 t;A6 c;cs>>d;for(int& y:t)cs>>y;for(int& y:c)cs>>y;
        std::getline(audits,line);std::istringstream as(line);int ix,dd;std::string status,score,rest;as>>ix>>dd>>status>>score>>rest;
        if(id!=ix||d!=dd)std::abort();
        if(status!="WITNESS"){std::cout<<id<<" PRIOR_TRIPLE\n";continue;}
        std::replace(rest.begin(),rest.end(),',',' ');std::istringstream ms(rest);A6 mask;for(int& y:mask)ms>>y;
        System S(d,t,c);int broad=S.verify();
        if(broad){std::cout<<id<<" PRIOR_BLOCK\n";continue;}
        for(int z=0;z<6;z++){
            int pat=em[5-z],a=std::countr_zero(unsigned(pat)),b=std::countr_zero(unsigned(pat^(1<<a)));
            const auto& keep=full.at({c[z],t[a],t[b],mask[5-z]});auto& dom=S.links[z].domain;
            std::erase_if(dom,[&](const Profile& v){return !keep.count(v);});
        }
        int fine=S.verify();std::cout<<id<<' '<<(fine?"NEEDS_ALTERNATIVE":"FUSED_SURVIVOR")<<' '<<fine<<'\n';
    }
}
