// Independent check. Every physical monochromatic five-set forbids a Cartesian
// product of choices of the three crossing matrices. Cover this product literally.
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using W=uint64_t;
using Mask=array<W,4>;
int main(int argc,char**argv){
 if(argc!=3)return 2;ifstream in(argv[1]),cert(argv[2],ios::binary);array<uint32_t,31> fixed;
 for(auto& m:fixed)in>>m;
 array<vector<W>,3> choices;
 for(auto& ds:choices){int n;in>>n;assert(n<=256);ds.resize(n);for(auto& m:ds){int id;in>>m>>id;}}
 assert(in&&cert);vector<vector<Mask>> forbidden(choices[0].size(),vector<Mask>(choices[1].size()));
 array<map<pair<W,int>,Mask>,3> cache;
 auto match=[&](int d,W rectangle,int color)->const Mask&{
   auto [it,fresh]=cache[d].try_emplace({rectangle,color});auto& found=it->second;
   if(fresh)for(unsigned i=0;i<choices[d].size();++i){
     W local=choices[d][i];if((rectangle&(color?~local:local))==0)found[i/64]|=W(1)<<(i%64);
   }
   return found;
 };
 const int idx[3][3]={{-1,0,1},{-1,-1,2},{-1,-1,-1}};
 unsigned tested=0;
 for(int a=0;a<31;++a)for(int b=a+1;b<31;++b)for(int c=b+1;c<31;++c)for(int d=c+1;d<31;++d)for(int e=d+1;e<31;++e){
   array<int,5> set={a,b,c,d,e};array<W,3> rec{};int fixedColors=0;++tested;
   for(int i=0;i<5;++i)for(int j=i+1;j<5;++j){int u=set[i],v=set[j],s=(u-7)/8,t=(v-7)/8;
     if(u>=7&&s!=t)rec[idx[s][t]]|=W(1)<<(8*((u-7)%8)+(v-7)%8);else fixedColors|=1<<((fixed[u]>>v)&1);
   }
   for(int col:{0,1}){
     if(fixedColors&(1<<(1-col)))continue;
     const auto& x=match(0,rec[0],col);const auto& y=match(1,rec[1],col);const auto& z=match(2,rec[2],col);
     if(!(z[0]|z[1]|z[2]|z[3]))continue;
     for(int i=0;i<4;++i)for(W ux=x[i];ux;ux&=ux-1)for(int j=0;j<4;++j)for(W uy=y[j];uy;uy&=uy-1){
       auto& row=forbidden[64*i+__builtin_ctzll(ux)][64*j+__builtin_ctzll(uy)];for(int k=0;k<4;++k)row[k]|=z[k];
     }
   }
 }
 unsigned count=0;
 for(unsigned a=0;a<choices[0].size();++a)for(unsigned b=0;b<choices[1].size();++b)for(unsigned c=0;c<choices[2].size();++c)if(!(forbidden[a][b][c/64]>>(c%64)&1)){
   assert(cert.get()==int(a)&&cert.get()==int(b)&&cert.get()==int(c));++count;
 }
 assert(cert.get()==EOF);cout<<"PASS all "<<tested<<" physical five-sets, identical "<<count<<" surviving triples\n";
}
