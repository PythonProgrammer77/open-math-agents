// Independent exact marked-load maximizer for the six links around an unavoidable red four-clique.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using I=long long;using K=std::array<int,3>;using Four=std::array<int,4>;using Six=std::array<int,6>;
const std::array<std::array<int,2>,6> edges{{{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}}};
int pop(int a){return std::popcount(unsigned(a));}
std::map<K,std::set<K>> library;I den=1;
void read_data(const std::string& path){
 for(int n=6;n<=13;n++){
  std::ifstream in(path+"/r35_"+std::to_string(n)+".g6");assert(in);std::string w;
  while(in>>w){
   int h=0;std::vector<int> adj(n);
   for(int j=0;j<n;j++)for(int i=0;i<j;i++){
    int k=i+j*(j-1)/2;if((w[1+k/6]-63)>>(5-k%6)&1){adj[i]|=1<<j;adj[j]|=1<<i;h++;}
   }
   den=std::lcm(den,I(h));
   auto blue=[&](int q){
    int count=0;for(int v=0;v<n;v++)if(!(q>>v&1)&&!(adj[v]&q))count++;return count;
   };
   for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(adj[a]>>b&1)
    library[{n,pop(adj[b]),pop(adj[a])}].insert({h,blue(adj[b]),blue(adj[a])});
  }
 }
}
struct Option {I w;int a,b,qa,qb,h;};
const I impossible=-(1LL<<60);
bool pass(I value){return value!=impossible && 67*value>=3*den;}
struct Search {
 Four T;Six C;std::array<std::vector<Option>,6> factors;std::array<I,7> rem{};I best=impossible;
 std::array<std::array<int,3>,4> tails{};Four count{};
 bool stop_at_cut;std::array<K,6> picked{},witness{};
 Search(Four t,Six c,int forced,bool usecuts,bool just_decide):T(t),C(c),stop_at_cut(just_decide){
  for(int z=0;z<6;z++){
   auto [a,b]=edges[5-z];std::map<std::pair<int,int>,Option> opts;
   for(auto [h,left,right]:library.at({C[z],T[a],T[b]})){
    if(forced>=0&&C[z]==6&&h!=forced)continue;
    if(!usecuts||T[a]!=2&&T[a]!=3)left=0;
    if(!usecuts||T[b]!=2&&T[b]!=3)right=0;
    I weight=(2*C[z]-19)*(den/h);auto key=std::make_pair(left,right);
    if(!opts.count(key)||weight>opts.at(key).w)opts[key]={weight,a,b,left,right,h};
   }
   for(auto [k,o]:opts)factors[z].push_back(o);
   if(factors[z].empty())return;
   std::sort(factors[z].begin(),factors[z].end(),[](auto&x,auto&y){return x.w>y.w;});
  }
  std::stable_sort(factors.begin(),factors.end(),[](auto&x,auto&y){return x.size()<y.size();});
  for(int i=5;i>=0;i--)rem[i]=rem[i+1]+factors[i][0].w;
  dfs(0,0);
 }
 bool valid(int a,int n){
  if(T[a]!=2&&T[a]!=3)return true;
  int total=n,largest=0;
  for(int j=0;j<count[a];j++){total+=tails[a][j];largest=std::max(largest,tails[a][j]);}
  return largest+n<=(T[a]==2?8:3)&&total<=(T[a]==2?13:4);
 }
 void dfs(int depth,I w){
  if(w+rem[depth]<=best)return;
  if(depth==6){best=w;witness=picked;return;}
  for(auto& o:factors[depth]){
   if(w+o.w+rem[depth+1]<=best)break;
   if(!valid(o.a,o.qa)||!valid(o.b,o.qb))continue;
   tails[o.a][count[o.a]++]=o.qa;tails[o.b][count[o.b]++]=o.qb;
   picked[5-std::distance(edges.begin(),std::find(edges.begin(),edges.end(),std::array<int,2>{o.a,o.b}))]={o.h,o.qa,o.qb};
   dfs(depth+1,w+o.w);--count[o.a];--count[o.b];
   if(stop_at_cut&&pass(best))return;
  }
 }
};
std::string fraction(I x){if(x==impossible)return "None";I g=std::gcd(x,den),b=den/g;return std::to_string(x/g)+(b==1?"":"/"+std::to_string(b));}
int main(int argc,char**argv){
 if(argc!=4)return 1;read_data(argv[1]);std::ifstream cases(argv[2]);std::string line;std::getline(cases,line);int id=0,d;Four t;Six c;bool details=std::string(argv[3])=="c6";
 while(cases>>d){
  ++id;for(int&x:t)cases>>x;for(int&x:c)cases>>x;
  if(details){
   int z=std::find(c.begin(),c.end(),6)-c.begin();if(z==6)continue;
   auto[a,b]=edges[5-z];std::set<int> hs;for(auto r:library.at({6,t[a],t[b]}))hs.insert(r[0]);
   for(int h:hs){Search base(t,c,h,false,false),joint(t,c,h,true,false);
    std::cout<<id<<' '<<h<<' '<<fraction(base.best)<<' '<<fraction(joint.best)<<' '<<(!pass(base.best)?"PRIOR":!pass(joint.best)?"NEW":"OPEN")<<'\n';}
  }else{
   Search joint(t,c,-1,true,true);std::cout<<id<<' '<<d<<' '<<(pass(joint.best)?"OPEN":"EXCLUDED")<<' '<<fraction(joint.best);
   for(auto rows:joint.witness)for(int v:rows)std::cout<<' '<<v;std::cout<<'\n';
  }
 }
}
