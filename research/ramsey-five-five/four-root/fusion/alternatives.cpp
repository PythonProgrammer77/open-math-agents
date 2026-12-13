#include <cstdint>
#define main upstream_propagation_driver
#if __has_include("block_propagate.cpp")
#include "block_propagate.cpp"
#else
#include "../../../../coord/ramsey-structure/four-root/block_propagate.cpp"
#endif
#undef main
#include <sstream>
using Cross=std::array<std::uint64_t,13>;
struct Class {std::vector<Profile> profiles;std::vector<int> mats;long long maxweight;};
using Full=std::map<std::array<int,4>,std::set<Profile>>;
struct Explore {
 int id,d; A4 t;A6 c;const Full& full;
 std::array<std::vector<Class>,6> options;
 std::array<std::vector<int>,6> request;
 std::array<int,6> order{},choice{},witness{};
 int words=0;Cross target{};
 long long nodes=0,inner_nodes=0,cap;bool found=false,aborted=false;
 Explore(int rid,int degree,A4 t_,A6 c_,const Full& f,long long bound,System& base):id(rid),d(degree),t(t_),c(c_),full(f),cap(bound){
  std::array<std::vector<int>,4> g;int n=0;for(int i=0;i<4;i++)for(int z=1;z<t[i];z++)g[i].push_back(n++);
  std::vector<int> sets;for(int q=0;q<1<<n;q++)if(std::popcount(unsigned(q))==5)sets.push_back(q);words=(sets.size()+63)/64;
  for(int q=0;q<int(sets.size());q++)target[q/64]|=1ull<<(q%64);
  for(int p=0;p<6;p++){
   order[p]=p;int z=5-p;int vmask=em[p],a=std::countr_zero(unsigned(vmask)),b=std::countr_zero(unsigned(vmask^(1<<a)));
   for(int subset:sets){int m=0,j=0;for(int x:g[a])for(int y:g[b]){if((subset>>x&1)&&(subset>>y&1))m|=1<<j;j++;}request[p].push_back(m);}
   std::map<std::vector<Profile>,std::vector<int>> types;auto& link=base.links[z];std::set<Profile> basefull(link.domain.begin(),link.domain.end());
   for(auto it=full.lower_bound({c[z],t[a],t[b],0});it!=full.end();++it){
    auto key=it->first;if(key[0]!=c[z]||key[1]!=t[a]||key[2]!=t[b])break;
    std::vector<Profile> common;
    std::set_intersection(basefull.begin(),basefull.end(),it->second.begin(),it->second.end(),std::back_inserter(common));
    if(!common.empty())types[common].push_back(key[3]);
   }
   for(auto& [domain,ms]:types){long long w=-(1ll<<60);for(auto& h:domain)w=std::max(w,base.score(link,h));options[p].push_back({domain,ms,w});}
   std::sort(options[p].begin(),options[p].end(),[](const auto&x,const auto&y){if(x.maxweight!=y.maxweight)return x.maxweight>y.maxweight;return x.mats.size()>y.mats.size();});
  }
  std::sort(order.begin(),order.end(),[&](int a,int b){return options[a].size()<options[b].size();});
 }
 struct Label{int m;Cross bits{};};
 bool labelsearch(){
  std::array<std::vector<Label>,6> opts;std::array<int,6> ord;std::array<Cross,7> rem{};
  for(int p=0;p<6;p++){ord[p]=p;for(int m:options[p][choice[p]].mats){Label l{m};for(int q=0;q<int(request[p].size());q++)if(m&request[p][q])l.bits[q/64]|=1ull<<(q%64);opts[p].push_back(l);}}
  std::sort(ord.begin(),ord.end(),[&](int a,int b){return opts[a].size()<opts[b].size();});
  for(int i=5;i>=0;i--){rem[i]=rem[i+1];for(auto& l:opts[ord[i]])for(int j=0;j<words;j++)rem[i][j]|=l.bits[j];}
  auto rec=[&](auto&& self,int i,const Cross& got)->bool{
   if(++inner_nodes>cap*120){aborted=true;return false;}
   for(int j=0;j<words;j++)if((got[j]|rem[i][j])!=target[j])return false;
   if(i==6)return true;
   for(auto& l:opts[ord[i]]){Cross next=got;for(int j=0;j<words;j++)next[j]|=l.bits[j];witness[ord[i]]=l.m;if(self(self,i+1,next))return true;if(aborted)return false;}
   return false;};
  return rec(rec,0,{});
 }
 void run(int depth,const System& old){
  if(found||aborted)return;
  if(++nodes>cap){aborted=true;return;}
  if(depth==6){found=labelsearch();return;}
  int p=order[depth],z=5-p;
  for(int i=0;i<int(options[p].size())&&!found&&!aborted;i++){
   auto& type=options[p][i];System S=old;auto& domain=S.links[z].domain;
   std::erase_if(domain,[&](const Profile& h){return !std::binary_search(type.profiles.begin(),type.profiles.end(),h);});
   if(domain.empty()||S.verify())continue;
   choice[p]=i;run(depth+1,S);
  }
 }
};
int main(int argc,char** argv){
 if(argc!=5)return 2;std::ifstream f(argv[1]),g(argv[2]),fix(argv[3]);long long cap=std::stoll(argv[4]);Full full;std::map<std::array<int,3>,std::set<Profile>> all;
 int nc,a,b,m,h,pp,pa,pb,ab;
 while(f>>nc>>a>>b>>m>>h>>pp>>pa>>pb>>ab){Profile z{h,pp,pb,pa,ab};full[{nc,a,b,m}].insert(z);all[{nc,b,a}].insert(z);denom=std::lcm(denom,(long long)h);}
 for(auto& [s,k]:all)profiles[s]={k.begin(),k.end()};std::string line,sub;std::getline(g,line);
 int index=0;
 while(getline(g,line)){++index;getline(fix,sub);if(sub.find("NEEDS_ALTERNATIVE")==std::string::npos)continue;
  std::istringstream s(line);int d;A4 t;A6 c;s>>d;for(int&j:t)s>>j;for(int&j:c)s>>j;
  System base(d,t,c);if(base.verify())abort();
  Explore E(index,d,t,c,full,cap,base);E.run(0,base);
  std::cout<<index<<' '<<d<<' '<<(E.found?"FUSED_SURVIVOR":E.aborted?"BUDGET":"FUSED_EXCLUDED")<<' '<<E.nodes<<' '<<E.inner_nodes;
  for(int k:E.witness)std::cout<<' '<<k;std::cout<<'\n'<<std::flush;
 }
}
