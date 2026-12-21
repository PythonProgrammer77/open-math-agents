#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
struct State {unsigned bit=0,quart=0,tern=0;};
struct Tuple {State s;unsigned packed=0;};
int main(int argc,char**argv){
 if(argc!=3)return 2;
 ifstream in(argv[1]);int b,q,t;in>>b>>q>>t;
 if(b+2*q>22||t>8)return 3;
 State names[7][12];
 for(auto&d:names)for(auto&x:d)in>>x.bit>>x.quart>>x.tern;
 array<array<unsigned,7>,144> rows;
 for(auto&r:rows)for(auto& a:r)in>>a;
 if(!in)return 4;
 unsigned dim2=1u<<(b+2*q),dim3=1,low=0;
 for(int j=0;j<t;++j)dim3*=3;
 for(int j=0;j<q;++j)low|=1u<<(2*j);
 vector<unsigned> terc(dim3*dim3);
 for(unsigned i=0;i<dim3;++i)for(unsigned j=0;j<dim3;++j){
  unsigned x=i,y=j,v=0;
  for(unsigned p=1;p<dim3;p*=3){v+=p*((x%3+y%3)%3);x/=3;y/=3;}
  terc[i*dim3+j]=v;
 }
 auto add=[&](State a,State c){return State{a.bit^c.bit,(a.quart^c.quart)^((a.quart&c.quart&low)<<1),terc[a.tern*dim3+c.tern]};};
 auto index=[&](State a){return a.bit+(a.quart<<b)+dim2*a.tern;};
 set<unsigned> actual;unsigned real=0;
 for(auto&r:rows){unsigned w=0;State s{};
  for(unsigned j=0;j<7;++j){s=add(s,names[j][r[j]]);w|=r[j]<<(4*j);}
  if(actual.empty())real=index(s);else if(real!=index(s))return 5;
  actual.insert(w);
 }
 auto make=[&](int a,int z){
  vector<Tuple> v(1);
  for(int j=a;j<z;++j){vector<Tuple> u;u.reserve(12*v.size());
   for(auto x:v)for(unsigned s=0;s<12;++s)u.push_back(Tuple{add(x.s,names[j][s]),x.packed|(s<<(4*j))});
   v=std::move(u);}
  return v;
 };
 auto aa=make(0,3),bb=make(3,7);
 vector<uint32_t> count(size_t(dim2)*dim3);
 for(auto x:aa)for(auto y:bb)++count[index(add(x.s,y.s))];
 map<unsigned,unsigned> pops;vector<unsigned> ha,hb;
 vector<int> heavy(count.size(),-1);vector<vector<unsigned>> cand;
 for(unsigned i=0;i<count.size();++i){
  ++pops[count[i]];
  if(count[i]>=144){heavy[i]=cand.size();cand.emplace_back();cand.back().reserve(count[i]);}
 }
 cout<<"group "<<count.size()<<" max "<<pops.rbegin()->first<<" real "<<count[real]<<" heavy "<<cand.size()<<"\n";
 for(auto x:aa)for(auto y:bb){
  unsigned h=index(add(x.s,y.s));if(heavy[h]>=0)cand[heavy[h]].push_back(x.packed|y.packed);
 }
 unsigned full=0,lit=0;ofstream out(argv[2]);
 for(auto&v:cand){
  unsigned worst=144;
  for(unsigned i=0;i<7;++i)for(unsigned j=0;j<i;++j){
   bool seen[144]={};unsigned k=0;
   for(auto w:v){unsigned t=((w>>(4*i))&15)*12+((w>>(4*j))&15);if(!seen[t]){seen[t]=true;++k;}}
   worst=min(worst,k);
  }
  if(worst==144){++full;lit+=v.size();
   out<<v.size();for(auto w:v)out<<' '<<w;out<<'\n';}
 }
 cout<<"all 21 pair projections complete: "<<full<<" total candidate tuples "<<lit<<"\n";
 auto v=cand[heavy[real]];set<unsigned> vset(v.begin(),v.end());cout<<"actual fiber equals original rows "<<(vset==actual)<<"\n";
 for(auto [size,n]:pops)if(size>=30)cout<<size<<':'<<n<<' ';
 cout<<'\n';
}
