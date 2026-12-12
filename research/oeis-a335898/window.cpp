#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
int main(int argc,char **argv){
  const unsigned N=std::stoul(argv[1]);
  std::vector<unsigned char> a(N+3),b(N+3);a[1]=a[2]=b[1]=b[2]=1;
  std::array<unsigned,256> count{},first{},early{},mix{},bothLow{},bothHigh{};
  std::array<unsigned,256> seen{};
  for(unsigned n=3;n<=N;++n){
    unsigned x=b[n-2],y=b[n-1],v=x+y;
    if(v>=256){std::cerr<<"increase table width\n";return 1;}
    a[n]=v;b[n]=a[n/v];if(!seen[v])seen[v]=n;
    for(unsigned k=std::max(1u,std::max(x,y)-1);k<=std::min(x,y);++k){
      if(a[n/(2*k)]!=k+1 || a[n/(2*k+2)]!=k)continue;
      ++count[k];if(!first[k])first[k]=n;
      if(x!=y)++mix[k];else if(x==k)++bothLow[k];else ++bothHigh[k];
      unsigned hit=v==2*k+1?n:n+1;
      if(!early[k] || early[k]>hit)early[k]=hit;
    }
  }
  std::cout<<"limit "<<N<<"\n";
  for(unsigned k=1;k<126 && seen[2*k+1];++k){
    std::cout<<k<<" "<<seen[2*k+1]<<" "<<early[k]<<" "<<count[k]<<" "<<mix[k]<<" "<<bothLow[k]<<" "<<bothHigh[k]<<"\n";
  }
}
