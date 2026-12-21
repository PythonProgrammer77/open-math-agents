// g++ -O3 -std=c++20 -fopenmp adaptive.cpp -o adaptive
#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <vector>
using I=std::int64_t;
int main() {
  const int N=1000000;
  std::vector<int> phi(N+1);
  std::iota(phi.begin(),phi.end(),0);
  for(int i=2;i<=N;++i)if(phi[i]==i)
    for(int j=i;j<=N;j+=i) phi[j]-=phi[j]/i;
  struct Result {int b,c,nr,tc;};
  std::vector<Result> rows(N+1);
  #pragma omp parallel for schedule(dynamic,1000) num_threads(6)
  for(int n=16;n<=N;++n){
    int L=std::bit_width((unsigned)n)-1,J=std::bit_width((unsigned)L)-1;
    int k=1,count[8]={};
    for(;k*k<n;++k){
      I x=I(phi[k*k])*phi[n-k*k]-1;
      if(x<2) continue;
      I u=(I)std::sqrt((double)x);
      // Candidate square roots are between floor(sqrt(x)) and floor(sqrt(x))+J.
      for(I t0=u;t0<=u+J;++t0){
        I s=t0*t0-x;
        if(s<0)continue;
        if(s>=J*J)break;
        I h=I(std::sqrt((double)s));
        if(h*h==s&&t0>=h+2){for(int j=h+1;j<=J;++j)++count[j];break;}
      }
    }
    int margin=100000,at=-1;
    for(int j=2;j<=J;j++){
      int b=(k-1)*j/(L*J);
      if(b-count[j]<margin) {margin=b-count[j];at=j;}
    }
    rows[n]={(k-1)*at/(L*J),count[at],at,J};
  }
  for(int cap:{8192,16384,32768,65536,100000,250000,500000,N}){
    int last=0,mi=N,loc=0,lastj[8]={};
    for(int n=16;n<=cap;++n){
      auto [b,c,j,g]=rows[n];
      if(c>b){last=n;lastj[j]=n;}
      if(n>cap/2 && b-c<mi){mi=b-c;loc=n;}
    }
    printf("Through %d last excess %d. In upper half min(b_j-C_j)=%d at %d with j=%d, C=%d, b=%d.\n",cap,last,mi,loc,rows[loc].nr,rows[loc].c,rows[loc].b);
  }
}