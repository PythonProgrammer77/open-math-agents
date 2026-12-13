// Independent graph6 projection. Count each monochromatic triangle at its largest edge.
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <set>
#include <string>
int main(int argc,char**argv){
 if(argc!=3)return 1;
 std::string mode=argv[1];int n=std::stoi(argv[2]),universe=(1<<n)-1,count=0;
 std::set<std::array<int,3>> unique;std::string word;
 while(std::getline(std::cin,word)){
  ++count;assert(word[0]-63==n);std::array<unsigned,18> r{},b{};int e=0;
  for(int j=0;j<n;j++)for(int i=0;i<j;i++){
   int idx=j*(j-1)/2+i;bool edge=bool((unsigned(word[1+idx/6]-63)>>(5-idx%6))&1);
   if(edge){r[i]|=1u<<j;r[j]|=1u<<i;e++;}
  }
  for(int i=0;i<n;i++)b[i]=universe&~(r[i]|1u<<i);
  int red3=0,blue3=0,wedges=0,isolated=0;bool four=false;
  for(int j=0;j<n;j++){
   isolated+=r[j]==0;
   for(int i=0;i<j;i++){
    unsigned commonr=r[i]&r[j], commonb=b[i]&b[j];wedges+=std::popcount(commonr);
    bool red=r[i]>>j&1;auto&a=red?r:b;unsigned lower=(red?commonr:commonb)&((1u<<i)-1);
    (red?red3:blue3)+=std::popcount(lower);
    if(mode=="small")for(unsigned bits=lower;bits;bits&=bits-1)if(a[std::countr_zero(bits)]&lower){four=true;break;}
   }
  }
  if(four)continue;
  unique.insert(mode=="link"?std::array<int,3>{e,2*e+2*wedges,isolated}:std::array<int,3>{e,red3,blue3});
 }
 for(auto t:unique)std::cout<<n<<' '<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';
 std::cerr<<mode<<' '<<n<<' '<<count<<' '<<unique.size()<<'\n';
}
