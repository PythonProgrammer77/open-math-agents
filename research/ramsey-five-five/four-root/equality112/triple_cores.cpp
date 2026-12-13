// Enumerate the 31-vertex core, using the 57 possible 111-edge donors.
// All three private shores must occur in any five-clique missed by a donor.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Word=uint64_t;
using Bits=array<Word,4>;
struct Choice{Word m; int donor;};
int pop(unsigned x){return __builtin_popcount(x);}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 ifstream in(argv[1]);ofstream out(argv[2],ios::binary);
 array<unsigned,31> fixed{};
 for(auto& a:fixed)in>>a;
 array<vector<Choice>,3> dom;
 for(auto& ds:dom){int k;in>>k;assert(k<=256);ds.resize(k);for(auto& v:ds)in>>v.m>>v.donor;}
 assert(in);
 unsigned long long raw=0, clean=0, eligible=0;
 array<bool,57> allowed;allowed.fill(true);
 for(int v:{7,9,10,14,18,19,23,24,27,28,33,45,46,48,53,56,57})allowed[v-1]=false;
 struct Root{int mask,color;};
 vector<Root> roots;
 vector<Bits> hit(6*65536);
 auto cell=[&](int c,int size,unsigned x,unsigned y)->Bits&{return hit[((c*3+size-2)<<16)|(x<<8)|y];};
 auto internal=[&](int m,int base,int c){
   while(m){int v=__builtin_ctz(m);m&=m-1;unsigned color=(fixed[base+v]>>base)^(c?0u:~0u);if(m&~color)return false;}return true;
 };
 for(int c:{0,1}){
   for(int L=1;L<4096;++L)if((L>>4)&&pop(L)<=3&&internal(L,3,c))roots.push_back({L,c});
   for(unsigned x=1;x<256;++x)for(unsigned y=1;y<256;++y){
     int n=pop(x)+pop(y);if(n>4||!internal(x,15,c)||!internal(y,23,c))continue;
     auto& flags=cell(c,n,x,y);
     for(unsigned k=0;k<dom[2].size();++k){Word mat=c?dom[2][k].m:~dom[2][k].m;bool good=true;
       for(unsigned z=x;z;z&=z-1){int r=__builtin_ctz(z);if((unsigned(mat>>(8*r))&y)!=y){good=false;break;}}
       if(good)flags[k/64]|=Word(1)<<(k%64);
     }
   }
   for(int n=2;n<=4;++n)for(int bit=0;bit<16;++bit){
     unsigned step=1u<<bit;auto* row=&cell(c,n,0,0);
     for(unsigned start=0;start<65536;start+=step*2)for(unsigned t=0;t<step;++t){
       const auto& prev=row[start+t];auto& next=row[start+t+step];for(int k=0;k<4;++k)next[k]|=prev[k];
     }
   }
 }
 auto windows=[&](const Choice& pick,int b){
   vector<int> result;
   for(const auto& r:roots){
     int set=255;
     for(int w=r.mask;w;w&=w-1){int i=__builtin_ctz(w);unsigned contacts=i<4?fixed[3+i]>>b:pick.m>>(8*(i-4));
       set&=r.color?contacts:~contacts;}
     result.push_back(set);
   }return result;
 };
 array<vector<vector<int>>,2> win;
 for(int t=0;t<2;++t)for(auto& d:dom[t])win[t].push_back(windows(d,15+8*t));
 for(unsigned a=0;a<dom[0].size();++a)for(unsigned b=0;b<dom[1].size();++b){
   Bits bad{};
   for(unsigned j=0;j<roots.size();++j){auto& r=roots[j];unsigned x=win[0][a][j],y=win[1][b][j];if(!x||!y)continue;
     const auto& hitset=cell(r.color,5-pop(r.mask),x,y);for(int k=0;k<4;++k)bad[k]|=hitset[k];}
   for(unsigned d=0;d<dom[2].size();++d){
     ++raw;if(bad[d/64]>>(d%64)&1)continue;++clean;
     if(allowed[dom[0][a].donor]&&allowed[dom[1][b].donor]&&allowed[dom[2][d].donor])++eligible;
     out.put(char(a));out.put(char(b));out.put(char(d));
   }
 }
 cout<<argv[1]<<" inputs "<<raw<<" clean "<<clean<<" clean with all donors in preliminary two-shore list "<<eligible<<"\n";
}
