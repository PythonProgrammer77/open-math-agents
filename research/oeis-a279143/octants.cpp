#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using Sig = array<uint32_t,9>;
struct Hash {
 size_t operator()(const Sig &a) const {
  uint64_t h=1469598103934665603ull;
  for(auto v:a){h^=v;h*=1099511628211ull;}
  return h;
 }
};
int main(int argc,char **argv){
 if(argc<3)return 2;
 int n=stoi(argv[1]);
 vector<unsigned char> data((size_t)n*n*n/8);
 ifstream f(argv[2],ios::binary);if(!f.read((char*)data.data(),data.size()))return 2;
 auto bit=[&](int t,int y,int x){
  size_t i=((size_t)t*n+y)*n+x;return uint32_t((data[i/8]>>(i%8))&1u);
 };
 vector<uint32_t> last;
 unsigned states=2;
 for(int side=n,level=1;side>=4;side/=2,level++){
  int m=side/2;
  vector<uint32_t> next((size_t)m*m*m),first(states,UINT32_MAX),count(states,0);
  vector<bool> conflict(states,false);
  unordered_map<Sig,uint32_t,Hash> idx;
  auto get=[&](int t,int y,int x){
   return last.empty()?bit(t,y,x):last[((size_t)t*side+y)*side+x];
  };
  for(int t=0;t<m;t++)for(int y=0;y<m;y++)for(int x=0;x<m;x++){
   Sig s; s[0]=bit(t,y,x);int pos=1;
   for(int dt=0;dt<2;dt++)for(int dy=0;dy<2;dy++)for(int dx=0;dx<2;dx++)
    s[pos++]=get(2*t+dt,2*y+dy,2*x+dx);
   auto result=idx.try_emplace(s,(uint32_t)idx.size());
   uint32_t id=result.first->second,p=get(t,y,x);
   next[((size_t)t*m+y)*m+x]=id;
   if(first[p]==UINT32_MAX)first[p]=id;
   else if(first[p]!=id)conflict[p]=true;
   count[p]++;
  }
  cout<<"depth "<<level<<" prefix side "<<m<<" types "<<idx.size()<<" old observed "
   <<count_if(count.begin(),count.end(),[](unsigned v){return v!=0;})<<" old types splitting "
   <<std::count(conflict.begin(),conflict.end(),true)<<endl;
  last=move(next);states=idx.size();
 }
}
