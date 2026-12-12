#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <vector>
using U=std::uint64_t;
struct State{
  U lost,j,guard;
  bool operator==(const State &s) const{return lost==s.lost && j==s.j;}
};
struct Hash{
  std::size_t operator()(const State& s)const {return s.lost*0x9e3779b97f4a7c15ULL+(s.j^(s.lost>>7));}
};
std::vector<unsigned> primes;
std::vector<U> divisors(U n){
  std::vector<U> result;
  for(U d=1;d*d<=n;d++)if(n%d==0){
    if(d>1 && d%2)result.push_back(d);
    if(n/d!=d && n/d>1 && (n/d)%2)result.push_back(n/d);
  }
  return result;
}
U smallest(U n){for(U d=3;d*d<=n;d+=2)if(n%d==0)return d;return n;}
struct Result{U visited=0,largestJ=0,witness=0;bool complete=true;};
Result run(U H,U prime,U cap,U testT=0,U testK=0){
  std::vector<State> work={{0,0,prime}};
  std::unordered_set<State,Hash> seen;
  Result out;
  while(!work.empty()){
    State s=work.back();work.pop_back();
    if(!seen.insert(s).second)continue;
    if(++out.visited>cap){out.complete=false;break;}
    U t=H-s.lost,j=s.j,diag=(t-1)/2;
    if(j>diag)continue;
    out.largestJ=std::max(out.largestJ,j);
    U stop=(j/s.guard+1)*s.guard;
    // Any certified divisor furnishes a valid upper bound on the plateau.
    for(U p:primes){if(p>97)break;if(t%p==0)stop=std::min(stop,(j/p+1)*p);}
    U desired=testT?testK:diag;
    if((!testT||t==testT)&&j<=desired&&desired<stop){
      bool valid=true;
      for(U z=j+1;z<=desired;z++)if(std::gcd(t,z)>1){valid=false;break;}
      if(valid){out.witness=desired+1;return out;}
    }
    for(U z=j+1;z<=std::min(stop,diag);z++){
      U q=std::gcd(t+1,z);
      if(q>1){
        for(U g:divisors(q))if(g<t && std::gcd(t+1-g,z)==g){
          work.push_back({s.lost+g-1,z,smallest(g)});
        }
      }
      if(std::gcd(t,z)>1)break;
    }
  }
  return out;
}
int main(int argc,char**argv){
  if(argc<3)return 1;
  std::string mode=argv[1];
  for(unsigned d=3;d<=97;d+=2)if(smallest(d)==d)primes.push_back(d);
  if(mode=="test"){
    U tests=0;
    for(U t=3;t<=399;t+=2)for(U k=1;k<=std::min<U>(60,(t-1)/2);k++){
      U H=t;for(U j=k;j;j--)H+=std::gcd(H,j)-1;
      if(!run(H,smallest(H),100000,t,k).witness){std::cout<<"FAIL "<<t<<" "<<k<<" "<<H<<std::endl;return 2;}
      ++tests;
    }
    std::cout<<"validated every known trajectory from "<<tests<<" small odd starts, including nondiagonal starts"<<std::endl;return 0;
  }
  U cap=std::stoull(argv[2]),tries=0,done=0,hits=0,nodes=0,maxJ=0,maxNodes=0,H,p;
  std::ofstream left(argv[3]);
  while(std::cin>>H>>p){
    if(p<3||p>=H||H%p||H%2==0||H>=1000000000000000000ULL)return 2;
    auto r=run(H,p,cap);++tries;done+=r.complete;nodes+=r.visited;
    maxJ=std::max(maxJ,r.largestJ);maxNodes=std::max(maxNodes,r.visited);
    if(!r.complete)left<<H<<" "<<p<<" "<<r.largestJ<<"\n";
    if(r.witness){++hits;std::cout<<"WITNESS "<<r.witness<<" "<<H<<" factor "<<p<<std::endl;}
  }
  std::cout<<"targets "<<tries<<" complete "<<done<<" cutoffs "<<tries-done<<" witnesses "<<hits
    <<" states "<<nodes<<" largest countdown "<<maxJ<<" largest search "<<maxNodes<<std::endl;
}
