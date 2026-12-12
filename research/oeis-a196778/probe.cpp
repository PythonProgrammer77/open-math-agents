#include <gmp.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
struct Prime {int p;vector<int> pow,log;};
vector<Prime> make_sieve(int lim){
 vector<bool> is(lim+1,true);vector<Prime> out;
 for(int p=2;p<=lim;p++){if(!is[p])continue;for(int j=p+p;j<=lim;j+=p)is[j]=false;if(p==2)continue;
  Prime q{p,{},vector<int>(p,-1)};
  for(int a=1;q.log[a]<0;a=4*a%p){q.log[a]=q.pow.size();q.pow.push_back(a);}
  out.emplace_back(move(q));
 }
 return out;
}
int main(int argc,char **argv){
 if(argc<3)return 2;
 ifstream in(argv[1]);int maxrows=stoi(argv[2]);
 vector<Prime>sieve=make_sieve(10007);
 int n,rows=0;double score;long aa,bb,cc;
 mpz_t m,powN;mpz_inits(m,powN,NULL);
 auto clock0=chrono::steady_clock::now();
 while(rows<maxrows&&in>>score>>n>>aa>>bb>>cc){
  vector<array<int,3>> marked(n);
  for(auto&q:sieve){
   int a=q.pow[n%q.pow.size()],mod=q.p;
   array<int,3> roots={(a+1)%mod,(mod+1-a)%mod,(mod+a-1)%mod};
   for(int sign=0;sign<3;sign++){
    int k=q.log[roots[sign]];if(k<0)continue;
    for(;k<n;k+=(int)q.pow.size())if(!marked[k][sign])marked[k][sign]=mod;
   }
  }
  vector<pair<int,int>> rest;
  for(int k=1;k<n;k++)for(int sign=0;sign<3;sign++){
   if(marked[k][sign])continue;
   int g=sign==0?gcd(n,2*k-1):sign==1?gcd(2*n+1,2*k+1):gcd(2*n-1,k);
   if(g>1)continue;
   rest.emplace_back(k,sign);
  }
  mt19937 gen(n);shuffle(rest.begin(),rest.end(),gen);
  mpz_set_ui(powN,0);mpz_setbit(powN,2*n);int count=0;
  cout<<"row "<<n<<" unsieved "<<rest.size()<<endl;
  bool ended=false;
  for(auto[k,sign]:rest){
   mpz_set_ui(m,0);mpz_setbit(m,2*k);
   if(sign==1)mpz_add(m,powN,m);else mpz_sub(m,powN,m);
   if(sign==0)mpz_add_ui(m,m,1);else mpz_sub_ui(m,m,1);
   count++;
   if(mpz_probab_prime_p(m,4)){cout<<"PRP "<<n<<" "<<k<<" "<<sign<<" trial "<<count<<endl;ended=true;break;}
   if(count%100==0)cout<<"progress "<<n<<" "<<count<<endl;
  }
  if(!ended){cout<<"ZERO CANDIDATE "<<n<<" tested "<<count<<endl;return 0;}
  rows++;cout<<"seconds "<<chrono::duration<double>(chrono::steady_clock::now()-clock0).count()<<endl;
 }
 mpz_clears(m,powN,NULL);
}
