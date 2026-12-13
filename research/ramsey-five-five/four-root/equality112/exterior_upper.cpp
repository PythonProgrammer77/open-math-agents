// Determine the upper tail of the exterior E at a regular saturated triangle.
// Mark the two blue neighbors in E of one of the four common vertices.
// Removing them leaves a (4,4;10) graph in the blue coloring.
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
int main(int argc,char**argv){
 if(argc!=5)return 2;ifstream in(argv[1]);int threshold=stoi(argv[2]);ofstream log(argv[3]),witness(argv[4]);string word;int bases=0,best=0;
 map<int,array<long long,2>> counts;
 while(in>>word){
   assert(word.size()==9&&word.front()=='I');array<unsigned,12> g{};int k=0,edges=0;
   for(int j=1;j<10;++j)for(int i=0;i<j;++i,++k)if(((word[1+k/6]-63)>>(5-k%6))&1){g[i]|=1u<<j;g[j]|=1u<<i;++edges;}
   ++bases;if(edges+17<threshold)continue;
   vector<unsigned> red3,blue3;for(int i=0;i<10;++i)for(int j=i+1;j<10;++j)for(int l=j+1;l<10;++l){
     int n=((g[i]>>j)&1)+((g[i]>>l)&1)+((g[j]>>l)&1);unsigned m=(1<<i)|(1<<j)|(1<<l);
     if(!n)red3.push_back(m);if(n==3)blue3.push_back(m);
   }
   array<bool,1024> ok{},noRed3{},noBlue2{};
   vector<unsigned> roles;
   for(unsigned m=0;m<1024;++m){
     noRed3[m]=true;for(auto q:red3)if((q&m)==q){noRed3[m]=false;break;}
     noBlue2[m]=true;for(unsigned t=m;t;t&=t-1)if(g[__builtin_ctz(t)]&m){noBlue2[m]=false;break;}
     ok[m]=true;for(auto q:blue3)if((q&m)==q){ok[m]=false;break;}
     if(ok[m]&&edges+int(popcount(m))+9>=threshold){assert(popcount(m)<=8);roles.push_back(m);}
   }
   for(unsigned ix=0;ix<roles.size();++ix)for(unsigned iy=ix;iy<roles.size();++iy)for(int blue=0;blue<2;++blue){
     unsigned x=roles[ix],y=roles[iy];int score=edges+popcount(x)+popcount(y)+blue;if(score<threshold)continue;
     if(blue?!noBlue2[x&y]:!noRed3[1023^(x|y)])continue;
     ++counts[score][0];
     vector<unsigned> reds;
     for(unsigned q:red3){if(!(x&q))reds.push_back(q|1024);if(!(y&q))reds.push_back(q|2048);}
     if(!blue){unsigned common=1023^(x|y);
       for(unsigned t=common;t;t&=t-1){int u=__builtin_ctz(t);for(unsigned s=(t&(t-1))&~g[u];s;s&=s-1)reds.push_back(3072|(1u<<u)|(s&-s));}
     }
     unsigned intersection=4095;for(int i=0;i<12&&intersection;++i)for(int j=i+1;j<12&&intersection;++j){
       unsigned pair=(1u<<i)|(1u<<j);bool hits=true;for(auto q:reds)if(!(q&pair)){hits=false;break;}if(hits)intersection&=pair;
     }
     if(intersection)continue;
     ++counts[score][1];
     if(score>best){best=score;witness<<score<<' '<<word<<' '<<x<<' '<<y<<' '<<blue<<'\n';}
     log<<score<<' '<<word<<' '<<x<<' '<<y<<' '<<blue<<'\n';
   }
 }
 assert(bases==103706);cout<<"input "<<bases<<" rooted blue exterior extensions (two added vertices unordered, base as labeled in the catalog)\n";
 for(auto [s,c]:counts)cout<<s<<' '<<c[0]<<' '<<c[1]<<'\n';
 cout<<"maximum with all four common vertices "<<best<<'\n';
}
