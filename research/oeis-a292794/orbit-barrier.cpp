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
 Integer div,num,rem,pcoef,qcoef,A,B,V,T,G,J;
 uint64_t raw=0,total[41]={};int peak=0;
 for(int n=4;n<=N;++n){
   const auto &L=lcm[n];
   for(const auto &x:mods){
     int p=prime[x.r]?x.r:x.r/2;
     if(p<=n)continue;
     if(mpz_cmp(x.modulus.v,L.v)>0)break;
     int c=x.r/p;++raw;
     mpz_sub(num.v,L.v,x.previous.v);mpz_fdiv_qr(div.v,rem.v,num.v,x.modulus.v);
     if(mpz_sgn(rem.v)==0){cout<<"COUNTEREXAMPLE "<<n<<" "<<x.r<<endl;return 0;}
     mpz_add_ui(T.v,div.v,1);mpz_fib_ui(J.v,n<16?0:n/2-4);if(mpz_cmp(T.v,J.v)<0)continue;
     mpz_mul(qcoef.v,div.v,div.v);mpz_sub(qcoef.v,qcoef.v,div.v);mpz_sub_ui(qcoef.v,qcoef.v,1);
     mpz_gcd(G.v,L.v,qcoef.v);if(mpz_cmp_ui(G.v,1)!=0)continue;++total[1];
     mpz_mul_ui(pcoef.v,div.v,2);mpz_ui_sub(pcoef.v,1,pcoef.v);mpz_mod(qcoef.v,qcoef.v,L.v);
     mpz_set_ui(A.v,0);mpz_set_ui(B.v,1);
     for(int m=2;m<=40;++m){
       mpz_mul(V.v,pcoef.v,B.v);mpz_submul(V.v,qcoef.v,A.v);mpz_mod(V.v,V.v,L.v);
       mpz_gcd(G.v,L.v,V.v);mpz_fib_ui(T.v,c*m);mpz_gcd(J.v,L.v,T.v);
       if(mpz_cmp(G.v,J.v)!=0)break;
       ++total[m];if(m==40) {cout<<"survivor n "<<n<<" r "<<x.r<<" u ";mpz_out_str(stdout,10,div.v);cout<<endl;} if(m>peak){peak=m;cout<<"new longest prefix n "<<n<<" r "<<x.r<<" through "<<m<<endl;}
       mpz_swap(A.v,B.v);mpz_swap(B.v,V.v);
     }
   }
   if(n%15==0||n==N){cout<<"through n "<<n<<" raw "<<raw<<" permitted by norm "<<total[1]<<" and through indices 2..16";for(int m=2;m<=16;++m)cout<<" "<<total[m];cout<<endl;}
 }
}
