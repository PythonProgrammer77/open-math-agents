// Enumerate exactly the one-vertex extension rows of a fixed 22-neighborhood.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using namespace std;using M=unsigned;
int main(int argc,char**argv){if(argc!=3)return 2;ifstream input(argv[1]);string line;input>>line;assert(line[0]-63==22);array<M,22> g{};int k=0;
 for(int i=0;i<22;++i)for(int j=0;j<i;++j,++k)if(((line[1+k/6]-63)>>(5-k%6))&1){g[i]|=1u<<j;g[j]|=1u<<i;}
 M tips=0,C=0;vector<int> T;for(int i=0;i<22;++i)if(popcount(g[i])==13){tips|=1u<<i;T.push_back(i);}assert(T.size()==2);C=g[T[0]]&g[T[1]];assert(popcount(C)==4);
 M end=(1u<<22),full=end-1;vector<unsigned char> independence(end),edges(end);vector<short> red(end),blue(end);
 for(M S=1;S<end;++S){int i=countr_zero(S);M rest=S&(S-1),R=rest&g[i],B=rest&~g[i];int b=popcount(B);
  independence[S]=max(int(independence[rest]),1+independence[B]);edges[S]=edges[rest]+popcount(R);red[S]=red[rest]+edges[R];blue[S]=blue[rest]+b*(b-1)/2-edges[B];}
 assert(red[full]==136 && blue[full]==212 && independence[full]==4);
 struct Profile{int count=0;int minimum[2]={1000,1000},maximum[2]{};M witness=0;};map<array<int,3>,Profile> table;array<int,4> maxsize{},maxcount{};array<unsigned long,4> sizes{};array<M,4>witness{};unsigned long long all=0;
 ofstream out(argv[2]);out<<"tips_blue common_blue size count min_red_triangles_complement min_blue_triangles max_red_triangles_complement max_blue_triangles example\n";
 for(M S=0;S<end;++S)if(independence[S]<4){int z=popcount(S&tips),c=popcount(S&C),v=popcount(S);++all;++sizes[z];auto&r=table[{z,c,v}];++r.count;r.witness=S;
  int cost[2]={red[full^S],blue[S]};for(int i=0;i<2;++i){r.minimum[i]=min(r.minimum[i],cost[i]);r.maximum[i]=max(r.maximum[i],cost[i]);}
  if(v>maxsize[z]){maxsize[z]=v;maxcount[z]=0;witness[z]=S;}maxcount[z]+=v==maxsize[z];}
 for(auto&[key,r]:table)out<<key[0]<<' '<<key[1]<<' '<<key[2]<<' '<<r.count<<' '<<r.minimum[0]<<' '<<r.minimum[1]<<' '<<r.maximum[0]<<' '<<r.maximum[1]<<' '<<r.witness<<'\n';
 cout<<"admissible one-vertex blue rows "<<all<<'\n';for(int z=0;z<3;++z)cout<<"blue tips "<<z<<" rows "<<sizes[z]<<" maximum size "<<maxsize[z]<<" maximum rows "<<maxcount[z]<<" example "<<witness[z]<<'\n';
}
