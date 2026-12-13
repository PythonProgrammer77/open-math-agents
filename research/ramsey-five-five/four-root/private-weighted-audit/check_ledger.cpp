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
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using Score=int64_t;
constexpr Score unit=5354228880LL, absent=-1000LL*unit;
using F=array<int,4>;
using C=array<int,6>;
using Ten=array<int,10>;
constexpr int endpoints[6][2]={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
int idx(int i,int j){if(i>j)swap(i,j);for(int k=0;k<6;k++)if(endpoints[k][0]==i && endpoints[k][1]==j)return k;return -1;}
struct PairBound{Score marginal=absent,joint=absent;};
struct Constraint {int node,a,b;array<Score,25> damage{};};
using Matrix=array<array<Score,6>,6>;
Score twice_fractional(const Matrix& weights){
 // Symmetrizing a permutation of the bipartite double cover produces a
 // fractional matching. Conversely augment a fractional matching by diagonal
 // slack to a doubly stochastic matrix and decompose it into permutations.
 array<Score,64> best{};for(unsigned set=1;set<64;set++){
  int row=popcount(set)-1;for(unsigned rem=set;rem;rem&=rem-1){int col=countr_zero(rem);best[set]=max(best[set],best[set^(1u<<col)]+weights[row][col]);}
 }
 return best[63];
}
int main(int argc,char**argv){
 assert(argc==6);
 ifstream wt(argv[1]),fr(argv[2]),full(argv[3]),prior(argv[4]);assert(wt&&fr&&full&&prior);ofstream output(argv[5]);
 string s;getline(wt,s);getline(full,s);getline(prior,s);
 static PairBound bnd[18][4][36][36];
 static Score single[14][5][5];for(auto&r:single)for(auto&a:r)fill(a,a+5,absent);
 int p,z,u,a,v,b;Score w,y;
 while(wt>>p>>z>>u>>a>>v>>b>>w>>y){
  int x=4*u+a-1,h=4*v+b-1;bnd[p][z][x][h]=bnd[p][z][h][x]={w,y};
  if(p==17 && x==h){assert(w%2==0);single[u+a+1][a][z+1]=w/2;}
 }
 for(auto&r:single)for(int a=1;a<=4;a++)for(int b=1;b<=4;b++)assert(r[a][b]==r[b][a]);
 set<array<int,3>> H24;while(getline(full,s)){istringstream scan(s);array<int,3> flags;int d,c;for(int&k:flags){scan>>d>>c;k=10*d+c;}sort(flags.begin(),flags.end());H24.insert(flags);}assert(H24.size()==761);
 map<Ten,pair<Score,Score>> clamp;
 while(getline(prior,s)){istringstream in(s);Ten f;for(int& x:f)in>>x;Score old,now;in>>old>>now;assert(in);clamp[f]={old,now};}
 output<<"frame bad surviving previous improved_ub\n";int frame=0;Score total[5]{};int affected=0;Ten key;
 while(fr>>key[0]){
  for(int j=1;j<10;j++)fr>>key[j];++frame;F t;C c;copy(key.begin(),key.begin()+4,t.begin());copy(key.begin()+4,key.end(),c.begin());
  auto color=[&](int i,int j){return c[idx(i,j)];};array<Score,6> cost{};
  for(int e=0;e<6;e++){vector<int> tips;for(int i=0;i<4;i++)if(i!=endpoints[e][0]&&i!=endpoints[e][1])tips.push_back(t[i]);cost[e]=single[c[e]][tips[0]][tips[1]];assert(cost[e]!=absent);}
  Score marg=accumulate(cost.begin(),cost.end(),Score(0)),previous=marg;
  if(clamp.count(key)){assert(clamp[key].first==marg);previous=clamp[key].second;assert(previous<=marg);}
  F lo{},hi{},degree{};vector<Constraint> active;
  for(int j=0;j<4;j++){
   vector<int> rest;for(int i=0;i<4;i++)if(i!=j)rest.push_back(i);
   int sum=0,cap=24;array<int,3> flags;
   for(int k=0;k<3;k++){int i=rest[k],n=color(j,i);sum+=n-t[i];cap=min(cap,18+n);flags[k]=10*n+t[i]-1;}
   sort(flags.begin(),flags.end());if(cap==24&&!H24.count(flags))--cap;
   lo[j]=max(18,sum);hi[j]=cap;
   for(int i:rest){
    vector<int> other;for(int l:rest)if(l!=i)other.push_back(l);
    int x=other[0],y=other[1],e=idx(j,x),h=idx(j,y);
    int a=t[y],b=t[x],U=color(j,x)-a-1,V=color(j,y)-b-1;Constraint rule{j,e,h,{}};
    bool live=false;
    for(int deg=lo[j];deg<=hi[j];deg++){
     int p=deg-1-color(i,j);if(p<15||p>17)continue;
     assert(U+V-(t[i]-1)<=p);
     auto scored=bnd[p][t[i]-1][4*U+a-1][4*V+b-1];
     assert(scored.marginal==cost[e]+cost[h]);rule.damage[deg]=scored.marginal-scored.joint;
     live|=bool(rule.damage[deg]);
    }
    if(live)active.push_back(rule);
   }
  }
  F sigma={0,1,2,3};vector<F> sym;
  do{
   bool okay=true;for(int i=0;i<4;i++)okay&=t[i]==t[sigma[i]];
   for(auto edge:endpoints)okay&=color(edge[0],edge[1])==color(sigma[edge[0]],sigma[edge[1]]);
   if(okay)sym.push_back(sigma);
  }while(next_permutation(sigma.begin(),sigma.end()));
  const int sumMax=43+accumulate(c.begin(),c.end(),0)-accumulate(t.begin(),t.end(),0);
  Score weighted[5]{};
  for(degree[0]=lo[0];degree[0]<=hi[0];degree[0]++)
  for(degree[1]=lo[1];degree[1]<=hi[1];degree[1]++)
  for(degree[2]=lo[2];degree[2]<=hi[2];degree[2]++)
  for(degree[3]=lo[3];degree[3]<=hi[3];degree[3]++){
   if(accumulate(degree.begin(),degree.end(),0)>sumMax || count(degree.begin(),degree.end(),24)>1)continue;
   int S=0;for(int d:degree)S+=(d-21)*(d-21);if(S%2==0)S++;
   if(previous*(5719+S)<6*S*unit)continue;
   // This labeled degree assignment contributes |Stab(assignment)|/|Stab(frame)|.
   int fixed=0;for(auto& q:sym){bool same=true;for(int i=0;i<4;i++)same&=degree[i]==degree[q[i]];fixed+=same;}
   weighted[0]+=fixed;Matrix damage{};Score one=0;
   for(auto& rule:active){auto loss=rule.damage[degree[rule.node]];damage[rule.a][rule.b]=damage[rule.b][rule.a]=loss;one=max(one,loss);}
   if(!one)continue;
   Score gain=twice_fractional(damage),top=2*marg-gain;
   if(top<2*previous)weighted[1]+=fixed;
   if(top*(5719+S)<12*S*unit){
    weighted[2]+=fixed;if((marg-one)*(5719+S)<6*S*unit)weighted[3]+=fixed;
   }
  }
  for(int j=0;j<4;j++){assert(weighted[j]%sym.size()==0);weighted[j]/=sym.size();total[j]+=weighted[j];}
  if(weighted[1])output<<frame<<' '<<weighted[2]<<' '<<weighted[0]-weighted[2]<<' '<<weighted[0]<<' '<<weighted[1]<<'\n';
  if(weighted[2])affected++;
 }
 cout<<frame<<" frames; "<<total[0]<<" input, "<<total[1]<<" tightened, "<<total[2]<<" excluded in "<<affected<<" frames, "<<total[3]<<" by individual pairs, "<<total[0]-total[2]<<" remaining.\n";
}
