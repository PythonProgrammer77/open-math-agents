#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
U power(U a,U k,U n) {U r=1;for(;k;k/=2,a=W(a)*a%n)if(k&1)r=W(r)*a%n;return r;}
bool prime(U n) {
  static const int small[]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97};
  for(U p:small)if(n%p==0)return n==p;
  if(n<2)return false;
  unsigned s=__builtin_ctzll(n-1);U d=(n-1)>>s;
  for(U base:{2ULL,325ULL,9375ULL,28178ULL,450775ULL,9780504ULL,1795265022ULL}) {
    if(base%n==0)continue;
    U x=power(base%n,d,n);
    if(x==1||x==n-1)continue;
    unsigned i=1;
    for(;i<s;++i){x=W(x)*x%n;if(x==n-1)break;}
    if(i==s)return false;
  }
  return true;
}
int main(int argc,char**argv) {
 ifstream in(argv[1]);int cap=argc>2?atoi(argv[2]):3500;
 U low,high,M,res,nrem,total=0;vector<int> small;
 for(int j=2;j<3500;++j)if(prime(j))small.push_back(j);
 while(in>>low>>high>>M>>res>>nrem) {
  vector<U> shifts,full;
  for(U e=1;e<=high;e*=2) for(U s=e;s<=high;s*=3){
    full.push_back(s);
    if(gcd((res+M-s%M)%M,M)==1)shifts.push_back(s);
  }
  assert(shifts.size()==nrem);
  sort(shifts.begin(),shifts.end());
  U k0=(low+M-1-res)/M, k1=(high-res)/M;
  U tries=min<U>(cap,k1-k0+1),stride=max<U>(1,(k1-k0+1)/tries);
  while(stride>1 && gcd(stride,M)!=1)--stride;
  U start=res+k0*M,step=stride*M;vector<bool> eligible(tries,true);
  for(int l:small)if(step%l) {
    U first=((l-start%l)%l)*power(step%l,l-2,l)%l;
    for(U i=first;i<tries;i+=l)eligible[i]=false;
  }
  int count=0,minreps=3;U hard=0;
  for(U i=0;i<tries;++i)if(eligible[i]){
    U p=start+i*step;if(!prime(p))continue;
    ++count;int reps=0;
    for(U s:shifts) {
      if(s>=p)break;
      if(prime(p-s) && ++reps==3)break;
    }
    if(reps<3) {
      reps=0;
      for(U s:full)if(s<p && prime(p-s))++reps;
      if(reps<minreps){minreps=reps;hard=p;}
      if(!reps){cout<<"CANDIDATE "<<p<<endl;return 0;}
    }
  }
  total+=count;
  cout<<"lower "<<low<<" class "<<res<<" mod "<<M<<" prime_inputs "<<count
      <<" minimum_representations_at_least "<<minreps<<" exceptional_p "<<hard
      <<" cumulative "<<total<<endl;
 }
}
