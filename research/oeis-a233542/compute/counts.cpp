// Test the two proposed sieve inequalities by direct factorization.
// g++ -O3 -std=c++20 -fopenmp counts.cpp -o counts
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <numeric>
int main() {
    constexpr int N=250000;
    std::vector<int> phi(N+1), primes;
    std::iota(phi.begin(),phi.end(),0);
    for(int p=2;p<=N;++p) if(phi[p]==p) {
        primes.push_back(p);
        for(int a=p;a<=N;a+=p) phi[a]-=phi[a]/p;
    }
    struct Count {int survivors, balanced, threshold;};
    std::vector<Count> data(N+1);
    #pragma omp parallel for schedule(dynamic,256) num_threads(8)
    for(int n=6;n<=N;++n){
        int s=0,t=0,k=1;
        for(;k*k<n;++k) {
            int64_t x=int64_t(phi[k*k])*phi[n-k*k]-1;
            if(x<2)continue;
            for(int64_t p:primes) {
                if(p*p>x){++s;break;}
                if(x%p==0) {
                    if (x<2*p*p){++s;++t;}
                    break;
                }
            }
        }
        data[n]={s,t,(k-1)/int(std::bit_width(unsigned(n))-1)};
    }
    int countA=0,countB=0,lastA=0,lastB=0,lowA=N,lowB=N,nA=0,nB=0;
    for(int n=6;n<=N;++n) {
        auto [s,t,b]=data[n];
        if(s<=b){++countA;lastA=n;}
        if(t>b){++countB;lastB=n;}
        if(n>32768){
            if(s-b<lowA){lowA=s-b;nA=n;}
            if(b-t<lowB){lowB=b-t;nB=n;}
        }
        if(n==N || n==50000 || n==32768)
            printf("Through %d, S<=b in %d cases, last %d. T>b in %d cases, last %d.\n",n,countA,lastA,countB,lastB);
    }
    printf("Above 32768, min(S-b)=%d at n=%d, min(b-T)=%d at n=%d.\n",lowA,nA,lowB,nB);
    for(int n:{7,lastA,lastB,nA,nB})
        printf("n=%d S=%d T=%d b=%d\n",n,data[n].survivors,data[n].balanced,data[n].threshold);
}
