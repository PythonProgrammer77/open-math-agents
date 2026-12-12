#include <algorithm>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
using namespace std;
struct Mod{int p;vector<int> fib;vector<unsigned char> sq;};
bool isprime(int p){for(int i=2;i*i<=p;i++)if(p%i==0)return false;return p>=2;}
int main(int argc,char**v){
 if(argc!=6)return 1;
 long long L=stoll(v[1]),first=stoll(v[2]),last=stoll(v[3]);ifstream input(v[4]);ofstream out(v[5]);
 vector<Mod> sieve;
 for(int p=7;p<4000&&sieve.size()<160;p++){
  if(!isprime(p))continue;Mod m{p,{},{}};int a=0,b=1;
  do{m.fib.push_back(a);int c=(a+b)%p;a=b;b=c;}while(a||b!=1);
  if(L%m.fib.size()==0)continue;
  m.sq.resize(p);for(int x=0;x<p;x++)m.sq[x*x%p]=1;sieve.push_back(move(m));
 }
 long long start=0,hits=0,pairs=0;int i,j,count;
 while(input>>i>>j>>count){
  pairs++;vector<int> W;for(const auto& m:sieve)W.push_back(m.fib[i%m.fib.size()]);
  for(int t=0;t<count;t++){
   long long k;input>>k;long long lo=max(first,(long long)i+1);
   if(k<lo)k+=(lo-k+L-1)/L*L;
   for(;k<=last;k+=L){
    start++;bool good=true;for(size_t m=0;m<sieve.size();m++){
     const auto& s=sieve[m];if(!s.sq[((W[m]*s.fib[k%s.fib.size()]%s.p)*s.fib[(k+j)%s.fib.size()]+s.p-1)%s.p]){good=false;break;}
    }
    if(good){out<<i<<" "<<k<<" "<<k+j<<"\n";hits++;}
   }
  }
 }
 cout<<"pair groups "<<pairs<<" range "<<first<<" "<<last<<" input candidates "<<start<<" independent primes "<<sieve.size()<<" survivors "<<hits<<"\n";
}
