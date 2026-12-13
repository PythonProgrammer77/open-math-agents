#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using Mask=uint32_t;
using Adj=vector<Mask>;
using Score=int64_t;
using Weights=array<Score,4>;
constexpr Score unit=5354228880LL, absent=-1000*unit;
Weights missing(){return {absent,absent,absent,absent};}
Adj decode(const string&line){
 int n=line.front()-63;Adj g(n);int index=0;
 for(int v=1;v<n;v++)for(int u=0;u<v;u++,index++)
  if((line.at(1+index/6)-63)&(32>>(index%6))){g[u]|=1U<<v;g[v]|=1U<<u;}
 return g;
}
vector<int> bits(Mask z){vector<int> p;while(z){p.push_back(countr_zero(z));z&=z-1;}return p;}
// The high sentinel bit stores the order separately from all adjacency bits.
uint32_t graphcode(const Adj&g,const vector<int>&ord){
 int k=0;uint32_t x=0;
 for(int j=1;j<int(ord.size());j++)for(int i=0;i<j;i++,k++)
  if(g[ord[j]]&(1U<<ord[i]))x|=1U<<k;
 return x|(1U<<k);
}
struct Donor{int n;Adj graph;map<Mask,Weights> roles;};
uint64_t numbered(int n,uint32_t code){return (uint64_t(n)<<32)|code;}
using Lookup=unordered_map<uint64_t,vector<pair<Mask,Weights>>>;
struct Source{map<pair<int,int>,Score> marg;Lookup flags;};
Source make_sources(const string& dir){
 map<uint64_t,Donor> canonical;Source src;
 for(int n=2;n<=13;n++){
  vector<string> data;string s;
  if(n==2)data={"A?","A_"};else{ifstream in(dir+"/r35_"+to_string(n)+".g6");assert(in);while(in>>s)data.push_back(s);}
  for(auto&line:data){
   auto g=decode(line);int edges=0;for(auto row:g)edges+=popcount(row);edges/=2;if(!edges)continue;
   assert(unit%edges==0);Score cost=unit/edges*(2*n-19);Mask full=(1U<<n)-1;
   for(int x=0;x<n;x++)for(int y:bits(g[x])){
    int degree=popcount(g[x]);Mask A=full&~(g[x]|(1U<<x));Mask S=A&g[y];int u=popcount(A),s=popcount(S);
    auto key=make_pair(s,u*4+degree-1);auto [it,newrow]=src.marg.emplace(key,cost);if(!newrow)it->second=max(it->second,cost);
    auto ord=bits(A);
    // Vertex degrees give an invariant color partition. Permute each tied
    // degree block, minimizing the uncolored graph followed by the marked mask.
    auto rank=[&](int v){return popcount(g[v]&A);};
    sort(ord.begin(),ord.end(),[&](int a,int b){return pair(rank(a),a)<pair(rank(b),b);});
    vector<pair<int,int>> cells;for(int i=0;i<u;){int k=i+1;while(k<u&&rank(ord[i])==rank(ord[k]))k++;cells.emplace_back(i,k);i=k;}
    pair<uint32_t,Mask> best={UINT32_MAX,UINT32_MAX};vector<int> win;
    auto recur=[&](auto&&go,int c)->void{
      if(c==int(cells.size())){
       Mask flag=0;for(int j=0;j<u;j++)if(S>>ord[j]&1)flag|=1U<<j;
       auto z=pair(graphcode(g,ord),flag);
       if(z<best){best=z;win=ord;}return;
      }
      auto [first,last]=cells[c];do{go(go,c+1);}while(next_permutation(ord.begin()+first,ord.begin()+last));
    };recur(recur,0);
    auto uid=numbered(u,best.first);
    if(!canonical.count(uid)){Adj cg(u);for(int i=0;i<u;i++)for(int j=0;j<u;j++)if(g[win[i]]>>win[j]&1)cg[i]|=1U<<j;canonical[uid]=Donor{u,cg,{}};}
    auto& entry=canonical[uid].roles.try_emplace(best.second,missing()).first->second;
    entry[degree-1]=max(entry[degree-1],cost);
   }
  }
 }
 // Expand uncolored donor graphs. An arbitrary host vertex order is allowed,
 // with each supported subset S explicitly indexed in that same vertex order.
 unordered_map<uint64_t,unordered_map<Mask,Weights>> labelled;
 for(auto&[id,obj]:canonical){
   vector<int> ord(obj.n);iota(ord.begin(),ord.end(),0);
   do{
    auto& target=labelled[numbered(obj.n,graphcode(obj.graph,ord))];
    for(auto&[S,cost]:obj.roles){Mask m=0;for(int j=0;j<obj.n;j++)if(S>>ord[j]&1)m|=1U<<j;
     auto& w=target.try_emplace(m,missing()).first->second;for(int a=0;a<4;a++)w[a]=max(w[a],cost[a]);}
   }while(next_permutation(ord.begin(),ord.end()));
 }
 size_t nf=0;for(auto&[id,roles]:labelled){src.flags[id].assign(roles.begin(),roles.end());nf+=roles.size();}
 cerr<<"uncolored canonical donors "<<canonical.size()<<" labelled graphs "<<src.flags.size()<<" graph/marking pairs "<<nf<<'\n';
 return src;
}
struct Slot{Score value;Mask fringe;};
struct ScoreTable{
 Score val[4][36][36];
 ScoreTable(){for(auto& plane:val)for(auto& row:plane)fill(row,row+36,absent);}
};
using Bucket=array<vector<Slot>,36>;
struct Query{
 vector<Score> w;array<vector<uint64_t>,17> hit;
 explicit Query(vector<Slot>& cells,int n){
  sort(cells.begin(),cells.end(),[](auto&a,auto&b){return a.value>b.value;});
  size_t m=cells.size();w.resize(m);for(int i=0;i<n;i++)hit[i].assign((m+63)/64,0);
  for(size_t j=0;j<m;j++){w[j]=cells[j].value;for(int i:bits(cells[j].fringe))hit[i][j/64]|=1ULL<<(j%64);}
 }
 Score optimum(Mask forbidden,Score need)const{
  auto v=bits(forbidden);size_t m=w.size();
  for(size_t k=0;k<m;k+=64){
   if(w[k]<=need)break;
   uint64_t allowed=~0ULL;
   for(int t:v)allowed&=~hit[t][k/64];
   if(allowed){size_t idx=k+countr_zero(allowed);if(idx<m)return w[idx];}
  }
  return absent;
 }
};
void inspect(const Adj&g,const Source& src,ScoreTable& best,const ScoreTable& ceiling){
 int p=g.size();Mask full=(1U<<p)-1;array<array<bool,36>,4> use{};
 for(auto&[ka,one]:src.marg)for(auto&[kb,two]:src.marg)if(ka.first==kb.first){
  int s=ka.first,x=ka.second,y=kb.second;if(x>y||x/4+y/4-s>p)continue;
  if(best.val[s][x][y]<ceiling.val[s][x][y])use[s][x]=use[s][y]=true;
 }
 // Enumerate every subset whose graph occurs in the donor dictionary. A
 // precomputed adjacency code builds each restriction in increasing label order.
 vector<uint8_t> independent(full+1),triangle_free(full+1);independent[0]=triangle_free[0]=1;
 unordered_map<Mask,Bucket> owners;
 for(Mask m=0;m<=full;m++){
  if(m){int k=31-countl_zero(m);Mask rest=m^(1U<<k);
   independent[m]=independent[rest]&&!(g[k]&rest);triangle_free[m]=triangle_free[rest]&&independent[g[k]&rest];}
  if(!triangle_free[m])continue;
  auto u=bits(m);auto pos=src.flags.find(numbered(u.size(),graphcode(g,u)));if(pos==src.flags.end())continue;
  for(auto&[low,weights]:pos->second){
   int s=popcount(low),base=4*int(u.size());bool useful=false;
   for(int a=0;a<4;a++)useful|=use[s][base+a]&&weights[a]>absent;
   if(!useful)continue;Mask S=0;
   for(int j:bits(low))S|=1U<<u[j];
   auto& b=owners[S];for(int a=0;a<4;a++)if(use[s][base+a]&&weights[a]>absent)b[base+a].push_back({weights[a],m^S});
  }
 }
 for(auto&[common,b]:owners){
  int s=popcount(common);
  for(int y=0;y<36;y++)if(!b[y].empty()){
   Query q(b[y],p);
   for(int x=0;x<=y;x++)if(!b[x].empty()){
    auto& z=best.val[s][x][y];if(z==ceiling.val[s][x][y])continue;
    for(auto& a:b[x]){
     if(a.value+q.w[0]<=z)continue;
     Score other=q.optimum(a.fringe,z-a.value);
     if(other>absent)z=max(z,a.value+other);
     if(z==ceiling.val[s][x][y])break;
    }
   }
  }
 }
}
int main(int argc,char**argv){
 assert(argc==3);string dir=argv[1];auto src=make_sources(dir);ScoreTable upper;
 for(auto&[ka,a]:src.marg)for(auto&[kb,b]:src.marg)if(ka.first==kb.first&&ka.second<=kb.second)upper.val[ka.first][ka.second][kb.second]=a+b;
 ofstream out(argv[2]);out<<"p s u a v b marginal joint\n";
 for(int p:{17,16,15}){
  // Start afresh at each host order. No inheritance from larger donors.
  ScoreTable best;ifstream in(dir+"/r44_"+to_string(p)+".g6");assert(in);string s;int count=0;
  while(in>>s){inspect(decode(s),src,best,upper);count++;}
  int equal=0,less=0,no=0;
  for(int f=0;f<4;f++)for(int x=0;x<36;x++)for(int y=x;y<36;y++){
   auto ceil=upper.val[f][x][y];if(ceil==absent || x/4+y/4-f>p)continue;
   auto val=best.val[f][x][y];if(val==absent)no++;else if(val==ceil)equal++;else{assert(val<ceil);less++;}
   out<<p<<' '<<f<<' '<<x/4<<' '<<x%4+1<<' '<<y/4<<' '<<y%4+1<<' '<<ceil<<' '<<val<<'\n';
  }
  out.flush();cout<<p<<' '<<count<<' '<<equal<<' '<<less<<' '<<no<<endl;
 }
}
