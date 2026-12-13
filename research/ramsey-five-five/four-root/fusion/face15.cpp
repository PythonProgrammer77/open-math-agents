// Two other clique roots inside the common-red cell impose triangle-free neighborhoods on the directed (4,4;15) face.
#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <vector>
int pc(int x){return std::popcount(unsigned(x));}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 std::ifstream infile(argv[1]);std::string w;int gid=0;
 std::map<std::array<int,3>,long long> count,graphs;
 std::map<std::array<int,3>,std::array<int,3>> witness;
 while(infile>>w){
  gid++;constexpr int n=15;assert(w[0]-63==n);std::array<int,n>A{};int p=0;
  for(int j=0;j<n;j++)for(int i=0;i<j;i++,p++)if(((w[1+p/6]-63)>>(5-p%6))&1){A[i]|=1<<j;A[j]|=1<<i;}
  std::array<int,1<<n> clique{},indep{};std::array<std::vector<int>,9> tf;
  for(int s=1;s<1<<n;s++){
   int i=std::countr_zero(unsigned(s)),u=s&(s-1);
   clique[s]=std::max(clique[u],1+clique[u&A[i]]);indep[s]=std::max(indep[u],1+indep[u&~A[i]]);
   assert(clique[s]<4&&indep[s]<4);
   if(pc(s)>=6&&clique[s]<=2){assert(pc(s)<=8);tf[pc(s)].push_back(s);}
  }
  std::set<std::array<int,3>> seen;
  for(int a=6;a<=8;a++)for(int b=a;b<=8;b++)
  for(int s:tf[a])for(int t:tf[b]){
    int u=s&t;if(clique[u]>1)continue;
    std::array<int,3> key{a,b,pc(u)};
    if(key[2]<2||key[2]>3)continue;
    seen.insert(key);count[key]++;witness.try_emplace(key,std::array<int,3>{gid,s,t});
  }
  for(auto key:seen)graphs[key]++;
 }
 assert(gid==640);
 for(int a=6;a<=8;a++)for(int b=a;b<=8;b++)for(int c=2;c<=3;c++){
   std::array<int,3> key{a,b,c};std::cout<<a<<' '<<b<<' '<<c<<' '<<graphs[key]<<' '<<count[key];
   for(auto x:witness[key])std::cout<<' '<<x;std::cout<<'\n';
 }
}
