// The host-induced graph on any union of outer cells shares one or more root colors.
#define main earlier_fusion_driver
#if __has_include("block_propagate.cpp")
#include "block_propagate.cpp"
#else
#include "../../../../coord/ramsey-structure/four-root/block_propagate.cpp"
#endif
#undef main
#include <sstream>
#include <tuple>
using EdgeTable=std::map<std::array<int,3>,Bound>;
void impose_unions(System& S,const EdgeTable& table,bool partial){
 std::set<int> subsets;
 for(int i=0;i<4;i++)for(int color=0;color<2;color++){
  int face=0;for(int p=0;p<15;p++)if(S.n[p]&&((p>>i&1)==color))face|=1<<p;
  for(int u=face;u;u=(u-1)&face)subsets.insert(u);
 }
 for(int U:subsets){
  int common=15,combined=0,n=0;std::vector<int> cells;
  for(int p=0;p<15;p++)if(U>>p&1){common&=p;combined|=p;n+=S.n[p];cells.push_back(p);}
  if(n<2)continue;
  int p=5-size(common),q=5-(combined!=15);
  auto it=table.find({p,q,n});if(it==table.end()){
   // Absence of a catalog size constitutes an obstruction if that size exceeds Ramsey bounds.
   if(n>=R(p,q)){S.equations.push_back({{},1,1});continue;}
   std::abort();
  }
  Bound bound=it->second;Row row{{},bound.low,bound.high};
  int lo=0,hi=0;
  for(int a:cells)for(int b:cells)if(a<=b){
   int k=S.id[a][b];
   if(!S.bounds[k].high)continue;
   lo+=S.bounds[k].low;hi+=S.bounds[k].high;
   row.terms.push_back({k,1});
  }
  if(lo<row.low||hi>row.high)S.equations.push_back(row);
  if(!partial)continue;
  for(int chosen:cells){
   const int r=S.n[chosen];
   if(r<2)continue;
   for(int k=1;k<r;k++){
    const int den=r*(r-1);Bound band=table.at({p,q,n-r+k});
    Row avg{{},den*band.low,den*band.high};int low=0,high=0;
    for(auto term:row.terms){
     auto [a,b]=S.pairs[term.var];int multiplicity=a==chosen&&b==chosen?k*(k-1):a==chosen||b==chosen?k*(r-1):den;
     if(!multiplicity)continue;
     low+=multiplicity*S.bounds[term.var].low;high+=multiplicity*S.bounds[term.var].high;
     avg.terms.push_back({term.var,multiplicity});
    }
    if(low<avg.low||high>avg.high)S.equations.push_back(std::move(avg));
   }
  }
 }
}
int main(int argc,char** argv){
 if(argc!=5&&argc!=6)return 2;std::ifstream ext(argv[1]),tab(argv[2]),pop(argv[3]);
 EdgeTable table;int p,q,n,lo,hi;while(ext>>p>>q>>n>>lo>>hi)table[{p,q,n}]={lo,hi};
 std::map<std::array<int,4>,std::set<Profile>> full;
 std::map<std::array<int,3>,std::set<Profile>> all;
 int a,b,m,h,pp,ta,tb,xy;
 while(tab>>n>>a>>b>>m>>h>>pp>>ta>>tb>>xy){
  Profile r{h,pp,tb,ta,xy};full[{n,a,b,m}].insert(r);all[{n,b,a}].insert(r);denom=std::lcm(denom,(long long)h);}
 for(auto&[k,s]:all)profiles[k]={s.begin(),s.end()};
 std::map<int,A6> matrices;std::string line;
 if(argc==6){
  std::ifstream input(argv[5]);
  while(getline(input,line)){std::replace(line.begin(),line.end(),',',' ');std::istringstream s(line);
   int id,d;std::string state,score;s>>id>>d>>state>>score;
   if(state!="WITNESS")continue;A6 m;for(int&v:m)s>>v;matrices[id]=m;
  }
 }
 std::getline(pop,line);int id=0;std::string filter=argv[4];bool partial=filter.starts_with("partial-");if(partial)filter=filter.substr(8);
 while(getline(pop,line)){
  ++id;std::istringstream s(line);int d;A4 t;A6 c;s>>d;for(int&v:t)s>>v;for(int&v:c)s>>v;
  if(filter=="8059"&&id!=8059)continue;
  if(filter=="c6"&&*std::min_element(c.begin(),c.end())!=6)continue;
  if(filter=="small"&&id>1500)continue;
  if(argc==6&&!matrices.count(id))continue;
  System S(d,t,c);
  if(argc==6){auto mats=matrices[id];for(int z=0;z<6;z++){
   int a=-1,b=-1;for(int i=0;i<4;i++)if(!(em[z]>>i&1))(a<0?a:b)=i;
   auto& dom=full.at({c[z],t[a],t[b],mats[5-z]});S.links[z].domain.assign(dom.begin(),dom.end());
  }}
  auto base=S.equations.size();int status=S.verify();if(!status){impose_unions(S,table,partial);status=S.verify();}
  std::cout<<id<<' '<<d<<' '<<status<<' '<<S.equations.size()-base<<'\n'<<std::flush;
 }
}
