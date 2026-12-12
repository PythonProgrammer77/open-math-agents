#include <gmp.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
struct Jump{unsigned long mul,offset;int odds;};
static constexpr int W=18, N=1<<W;
static vector<Jump> table(){
 vector<Jump>a(N);
 for(int r=0;r<N;r++){
  unsigned long y=r,p=1;int odds=0;
  for(int k=0;k<W;k++){if(y&1){y=(5*y-3)/2;p*=5;odds++;}else y/=2;}
  a[r]={p,y,odds};
 }
 return a;
}
int main(int argc,char**argv){
 if(argc<2)return 1;
 ifstream f(argv[1]);int t;unsigned long bound;
 vector<int> ranges;int maxPeriod=0;
 while(f>>t>>bound){if(bound>130000000){cerr<<"range cap\n";return 2;}if(ranges.size()<=bound)ranges.resize(bound+1);ranges[bound]=max(ranges[bound],t);maxPeriod=max(maxPeriod,t);}
 for(int i=(int)ranges.size()-2;i>=0;i--)ranges[i]=max(ranges[i],ranges[i+1]);
 auto data=table();mpz_t x;mpz_init(x);long long candidates=0,descents=0,jumps=0,steps=0;int maxbits=0;unsigned long largest=ranges.size()-1;
 for(unsigned long m=3;m<=largest;m+=2){
  if(m%3==0||m%5==0)continue;
  int budget=ranges[m];if(!budget)continue;
  candidates++;unsigned long initial=5*m-3;mpz_set_ui(x,initial>>__builtin_ctzl(initial));int count=1;steps++;
  const unsigned long threshold=m*(unsigned long)N;
  for(;;){
   if(mpz_even_p(x))mpz_tdiv_q_2exp(x,x,mpz_scan1(x,0));
   if(mpz_cmp_ui(x,m)<0){descents++;break;}
   if(mpz_cmp_ui(x,m)==0){cout<<"CYCLE minimum "<<m<<" first return "<<count<<endl;mpz_clear(x);return 3;}
   if(count>=budget)break;
   if(mpz_cmp_ui(x,threshold)>0){
    const auto &b=data[mpz_get_ui(x)&(N-1)];mpz_tdiv_q_2exp(x,x,W);mpz_mul_ui(x,x,b.mul);mpz_add_ui(x,x,b.offset);
    count+=b.odds;jumps++;
   }else{
    auto z=5*mpz_get_ui(x)-3;mpz_set_ui(x,z>>__builtin_ctzl(z));count++;steps++;
   }
  }
  maxbits=max(maxbits,(int)mpz_sizeinbase(x,2));
  if((m&0x3fffff)==1)cout<<"through "<<m<<" of "<<largest<<endl;
 }
 mpz_clear(x);cout<<"no nontrivial cycle in requested periods; largest period "<<maxPeriod<<" max candidate minimum "<<largest<<" candidates "<<candidates<<" early descents "<<descents<<" block jumps "<<jumps<<" individual odd steps "<<steps<<" max terminal bits "<<maxbits<<endl;
}
