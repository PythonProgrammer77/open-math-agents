#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <set>
#include <string>

using Triple=std::array<int,3>;
int pc(int x){return std::popcount(unsigned(x));}
long long choose3(int n){return n*(n-1)*(n-2)/6;}
int main(int argc,char**argv){
 if(argc!=3)return 1;std::string mode=argv[1];int n=std::stoi(argv[2]);

 char buf[128];std::set<Triple> out;int count=0,used=0;
 while(std::fgets(buf,sizeof buf,stdin)){
  count++;if(buf[0]-63!=n)std::abort();std::array<int,18> red{},blue{};int off=0,e=0,J=0,tri=0;
  for(int b=0;b<n;b++)for(int a=0;a<b;a++,off++){bool r=((buf[1+off/6]-63)>>(5-off%6))&1;auto& adj=r?red:blue;adj[a]|=1<<b;adj[b]|=1<<a;e+=r;}
  if(mode=="small"){
   bool ok=true;
   for(int a=0;a<n&&ok;a++)for(int b=0;b<a&&ok;b++){const auto&adj=(red[a]>>b&1)?red:blue;int cm=adj[a]&adj[b];for(int w=cm;w;w&=w-1)if(adj[std::countr_zero(unsigned(w))]&cm){ok=false;break;}}
   if(!ok)continue;
  }
  int mixed=0;
  for(int a=0;a<n;a++){int deg=pc(red[a]);J+=deg*deg;mixed+=deg*(n-1-deg);
   for(int b=red[a]&((1<<a)-1);b;b&=b-1)tri+=pc(red[a]&red[std::countr_zero(unsigned(b))]);}
  if(tri%3||mixed%2)std::abort();tri/=3;mixed/=2;
  if(mode=="link"){int q=0;for(int a=0;a<n;a++)q+=pc(red[a])==0;out.insert({e,J,q});}
  else out.insert({e,tri,int(choose3(n))-tri-mixed});
  used++;
 }
 if(std::ferror(stdin))std::abort();
 for(const auto&k:out)std::cout<<n<<' '<<k[0]<<' '<<k[1]<<' '<<k[2]<<'\n';
 std::cerr<<mode<<' '<<n<<' '<<count<<' '<<used<<' '<<out.size()<<'\n';
}
