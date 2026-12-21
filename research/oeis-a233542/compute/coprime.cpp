#include<bits/stdc++.h>
using namespace std;
using ull=unsigned long long;
inline ull mul(ull a,ull b,ull m){if(m<=UINT_MAX)return a*b%m; return __uint128_t(a)*b%m;}
bool prime(ull x){
 if(x<2)return 0;
 for(int p:{2,3,5,7,11,13,17,19,23,29,31,37}) if(x%p==0)return x==p;
 ull t=x-1,s=__builtin_ctzll(t);t>>=s;
 for(ull a:{2ull,3ull,5ull,7ull,11ull,13ull,17ull}){
 a%=x;if(!a)continue;
 ull y=1;
 for(ull b=t;b;b>>=1,a=mul(a,a,x)) if(b&1)y=mul(y,a,x);
 if(y==1||y==x-1)continue;
 bool valid=false;
 for(ull r=1;r<s;r++){y=mul(y,y,x); if(y==x-1){valid=true;break;}}
 if(!valid)return false;
 }
 return true;
}
int main(){int N=20000000;vector<int>phi(N+1);iota(phi.begin(),phi.end(),0);for(int i=2;i<=N;i++)if(phi[i]==i)for(int j=i;j<=N;j+=i)phi[j]-=phi[j]/i;
 int maxk=0;
 #pragma omp parallel for schedule(dynamic,4096) reduction(max:maxk)
 for(int n=6;n<=N;n++){
 int k;
 for(k=1;k*k<n;k++)if(gcd(k,n)==1&&prime(ull(phi[k*k])*phi[n-k*k]-1))break;
 if(k*k>=n){
 int ming=INT_MAX, mink=0;
 for(k=1;k*k<n;k++)if(prime(ull(phi[k*k])*phi[n-k*k]-1)){int g=gcd(k,n);if(g<ming){ming=g;mink=k;}}
 printf("%d %d %d\n",n,ming,mink);fflush(stdout);
 }else maxk=max(k,maxk);
 }
 cerr<<"maxk="<<maxk<<endl;
}
