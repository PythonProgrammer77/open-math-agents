#include <gmp.h>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
struct Integer {
 mpz_t v; Integer(){mpz_init(v);} ~Integer(){mpz_clear(v);}
 Integer(Integer&& x) noexcept {mpz_init(v);mpz_swap(v,x.v);}
 Integer(const Integer&)=delete;
};
struct Modulus {int r; Integer previous,modulus;};
int main(int argc,char**argv){
 int N=argc>1?atoi(argv[1]):400;
 vector<Integer> lcm(N+1);mpz_set_ui(lcm[0].v,1);
 for(int n=1;n<=N;++n){Integer f;mpz_fib_ui(f.v,n);mpz_lcm(lcm[n].v,lcm[n-1].v,f.v);}
 int bound=N*N;
 vector<bool> prime(bound+1,true);prime[0]=prime[1]=false;
 for(int i=2;i*i<=bound;++i)if(prime[i])for(int j=i*i;j<=bound;j+=i)prime[j]=false;
 vector<Modulus> mods;
 for(int r=5;r<=bound;++r){
   if(!(prime[r]||(r%2==0&&prime[r/2])))continue;
   Modulus m;m.r=r;mpz_fib2_ui(m.modulus.v,m.previous.v,r);
   if(mpz_cmp(m.modulus.v,lcm[N].v)>0)break;
   mods.push_back(std::move(m));
 }
 uint64_t total=0;Integer remainder;
 for(int n=4;n<=N;++n){
   for(const auto &x:mods){
     int p=prime[x.r]?x.r:x.r/2;
     if(p<=n)continue;
     if(mpz_cmp(x.modulus.v,lcm[n].v)>0)break;
     ++total;
     mpz_mod(remainder.v,lcm[n].v,x.modulus.v);
     if(mpz_cmp(remainder.v,x.previous.v)==0){cout<<"COUNTEREXAMPLE "<<n<<" "<<x.r<<endl;return 0;}
   }
   if(n%50==0||n==185||n==N)cout<<"all rough candidates through n="<<n<<" checked "<<total<<endl;
 }
}
