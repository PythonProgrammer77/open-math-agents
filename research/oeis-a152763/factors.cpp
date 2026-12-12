#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <vector>
int main(int argc,char**argv){
  const int last=std::atoi(argv[1]),bound=std::atoi(argv[2]);
  std::vector<bool> prime(bound+1,true);prime[0]=prime[1]=false;
  for(int i=2;i<=bound/i;i++) if(prime[i])
    for(int j=i*i;j<=bound;j+=i)prime[j]=false;
  for(int p=5;p<=bound;++p)if(prime[p]){
    int value=1,hit=0;
    for(int e=1;e<=last+1;++e){
      value*=2;if(value>=p)value-=p;
      if(value==3){hit=e;if(e>=4)std::cout<<e-1<<" "<<p<<"\n";}
      if(value==1){
        if(hit)for(int t=hit+e;t<=last+1;t+=e)if(t>=4)std::cout<<t-1<<" "<<p<<"\n";
        break;
      }
    }
  }
}
