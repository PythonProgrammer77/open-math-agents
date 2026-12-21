// Stress tests for OEIS A233542.R2 counts. Bounded to 32769 <= n <= 3e9.
// Compile with g++ -std=c++20 -O3 -fopenmp attack.cpp -o attack
#include <bits/stdc++.h>
using namespace std;
using u64=uint64_t;
using u128=__uint128_t;
constexpr unsigned PHIMAX=12000000;
vector<unsigned> phi(PHIMAX+1);
vector<unsigned> primes;
void setup(){
    iota(phi.begin(),phi.end(),0);
    for(unsigned p=2;p<=PHIMAX;p++)if(phi[p]==p){
        if(p<=55000)primes.push_back(p);
        for(unsigned x=p;x<=PHIMAX;x+=p)phi[x]-=phi[x]/p;
    }
}
u64 totient(unsigned m){
    if(m<=PHIMAX)return phi[m];
    unsigned a=m;
    for(unsigned p:primes){
        if(p*p>m)break;
        if(m%p==0){a-=a/p; do m/=p; while(m%p==0);}
    }
    return m>1?a-a/m:a;
}
inline u64 prod(u64 a,u64 b,u64 n){return (u128)a*b%n;}
bool prime(u64 n){
    if(n<2)return false;
    if(n<=PHIMAX)return phi[n]==n-1;
    if(!(n&1))return false;
    int s=countr_zero(n-1);u64 t=(n-1)>>s;
    int rounds=n<2152302898747ULL?5:n<341550071728321ULL?7:9;
    for(int i=0;i<rounds;i++){
        u64 a=primes[i], x=1;
        for(u64 v=t;v;v>>=1,a=prod(a,a,n))if(v&1)x=prod(x,a,n);
        if(x==1||x==n-1)continue;
        bool good=false;
        for(int r=1;r<s;r++)if((x=prod(x,x,n))==n-1){good=true;break;}
        if(!good)return false;
    }
    return true;
}
// Standard Pollard-Brent for splitting a known composite. Only a proper divisor
// is needed. Each result is checked against n before using it.
u64 split(u64 n){
    for(u64 c=1;c<=12;c++){
        auto f=[&](u64 x){return (prod(x,x,n)+c)%n;};
        u64 y=2,g=1;
        for(unsigned s=1;s<=131072 && g==1;s*=2){
            u64 x=y;
            for(unsigned j=0;j<s;j++)y=f(y);
            for(unsigned i=0;i<s && g==1;i+=64){
                u64 z=1;
                for(unsigned j=i;j<min(i+64,s);j++){
                    y=f(y);z=prod(z,x>y?x-y:y-x,n);
                }
                g=gcd(n,z);
            }
        }
        if(1<g && g<n)return g;
    }
    for(u64 p=3;p*p<=n;p+=2)if(n%p==0)return p;
    abort();
}
struct Case{unsigned n;string label;};
constexpr int C=10;
constexpr int num[C]={101,105,11,5,3,2,3,4,8,16},den[C]={100,100,10,4,2,1,1,1,1,1};
struct Data{
    unsigned M,b,A=0,cube=0,sq=0,twin=0,dup=0,dupP=0,dupT=0,phiMax=0;
    unsigned T[C]={};
    unsigned eqPhi=0,sqphi=0,smallk=0,noncoprime=0;
};
u64 isqrt(u64 a){
    u64 d=sqrt((long double)a);
    while((d+1)*(d+1)<=a)++d;
    while(d*d>a)--d;
    return d;
}
#ifndef R3_SCAN
Data run(unsigned n){
    Data d;d.M=isqrt(n-1);d.b=d.M/(bit_width(n)-1);
    unordered_map<u64,unsigned> vals;vals.reserve(d.M*2);
    unordered_map<unsigned,unsigned> phis;phis.reserve(d.M*2);
    for(unsigned k=1;k<=d.M;k++){
        unsigned m=n-k*k, pm=totient(m);
        u64 v=u64(k)*phi[k]*pm-1;
        assert(v>=2 && v<3825123056546413051ULL);
        auto &cached=vals[v];
        if(cached==0){
            // Encode one prime as 1, composite with no tested property as 2.
            // Every other code is a bit mask with a nonzero offset.
            u64 f=0;
            for(unsigned p:primes){
                if(p>73||u64(p)*p>v)break;
                if(v%p==0){f=p;break;}
            }
            if(!f&&prime(v))cached=1;
            else{
                if(!f)f=split(v);
                assert(f>1&&f<v&&v%f==0);
                u64 p=f,q=v/f;if(p>q)swap(p,q);
                cached=2;
                if((u128(p)*p*p>v || q<16*p) && prime(p)&&prime(q)){
                    if(u128(p)*p*p>v)cached|=4;
                    if(p==q)cached|=8;
                    if(p+2==q)cached|=16;
                    for(int j=0;j<C;j++)if(q*den[j]<p*num[j])cached|=32u<<j;
                }
            }
        }else{
            d.dup++;
            if(cached==1)d.dupP++;
            if(cached&(32u<<5))d.dupT++;
        }
        d.phiMax=max(d.phiMax,++phis[pm]);
        if(phis[pm]>1)d.eqPhi++;
        auto rt=isqrt(v+1);
        if(rt*rt==v+1)d.sqphi++;
        if(cached==1){
            d.A++;
            if(k<=d.b)d.smallk++;
            if(gcd(k,n)>1)d.noncoprime++;
        }
        if(cached&4)d.cube++;
        if(cached&8)d.sq++;
        if(cached&16)d.twin++;
        for(int j=0;j<C;j++)if(cached&(32u<<j))d.T[j]++;
    }
    return d;
}
int main(){
    setup();
    vector<Case> cases;
    for(Case c;cin>>c.n>>c.label;){
        assert(c.n>=32769&&c.n<=3000000000u);
        cases.push_back(c);
    }
    vector<Data> result(cases.size());
    #pragma omp parallel for num_threads(5) schedule(dynamic,1)
    for(int i=int(cases.size())-1;i>=0;i--)result[i]=run(cases[i].n);
    cout<<"n label M b A S T sq twin T101 T105 T110 T125 T150 T300 T400 T800 T1600 Tcube dup dupP dupT dupPhi maxPhiMult squareProduct smallPrime noncoprimePrime\n";
    for(size_t i=0;i<cases.size();i++){
        auto d=result[i];
        cout<<cases[i].n<<" "<<cases[i].label<<" "<<d.M<<" "<<d.b<<" "<<d.A<<" "<<d.A+d.T[5]<<" "<<d.T[5]<<" "<<d.sq<<" "<<d.twin;
        for(int j=0;j<C;j++)if(j!=5)cout<<" "<<d.T[j];
        cout<<" "<<d.cube<<" "<<d.dup<<" "<<d.dupP<<" "<<d.dupT<<" "<<d.eqPhi<<" "<<d.phiMax<<" "<<d.sqphi<<" "<<d.smallk<<" "<<d.noncoprime<<"\n";
    }
}
#endif
