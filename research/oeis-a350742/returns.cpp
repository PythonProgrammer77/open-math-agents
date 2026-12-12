#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using U=uint64_t;
U inc(U k) { return (8*k+4)*k+1; }
int main(int argc,char**argv){
 unsigned K=std::atoi(argv[1]); U y=std::strtoull(argv[2],nullptr,10);
 std::vector<unsigned> chain(K+1); unsigned maxlen=0,count=0;
 for(unsigned k=2;k<=K;++k){
   U v=y;
   for(unsigned j=k-1;j>=1;--j){
     U c=inc(j); if(v>=c)break;
     unsigned sh=std::bit_width(c)-std::bit_width(v);
     U n=v<<sh; if(n<=c)n*=2;
     v=n-c;
     if(v==y){
       chain[k]=chain[j]+1;maxlen=std::max(maxlen,chain[k]);++count;
       std::cout<<"edge "<<j<<" "<<k<<" length "<<chain[k]<<"\n";break;
     }
   }
 }
 std::cout<<"end "<<K<<" value "<<y<<" edges "<<count<<" max chain "<<maxlen<<"\n";
}
