// Scan the positive-square totient representation in OEIS A233542(i).
// g++ -std=c++20 -march=native -O3 -fopenmp -Wall -Wextra a233542.cpp -o a233542
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <memory>
#include <vector>
#include <omp.h>
using u32=std::uint32_t;
using u64=std::uint64_t;
using u128=__uint128_t;
using Clock=std::chrono::steady_clock;
const auto start_time=Clock::now();
double seconds(){return std::chrono::duration<double>(Clock::now()-start_time).count();}
constexpr u32 maxN=1'000'000'000;
void check(bool ok,const char *msg){if(!ok){std::cerr<<"FAIL "<<msg<<std::endl; std::abort();}}
u32 slow_phi(u32 n){
    u32 phi=n;
    for(u32 d=2;u64(d)*d<=n;d++) if(n%d==0){
        phi-=phi/d;
        do n/=d; while(n%d==0);
    }
    if(n>1) phi-=phi/n;
    return phi;
}
bool trial(u64 n){
    if(n<=1) return false;
    if(n%2==0) return n==2;
    for(u64 d=3;d*d<=n;d+=2) if(n%d==0) return false;
    return true;
}
// Arithmetic modulo odd n using R=2^64. The caller has n<=maxN^2/4.
struct Montgomery {
    u64 n,neg_inv,one;
    explicit Montgomery(u64 x):n(x),neg_inv(x),one((-x)%x) {
        // x*x=1 mod 8 for odd x. Each Newton step doubles the correct bits.
        for(int i=0;i<5;++i) neg_inv*=2-n*neg_inv;
        neg_inv=-neg_inv;
    }
    u64 mul(u64 a,u64 b) const {
        u128 t=u128(a)*b;
        u64 m=u64(t)*neg_inv;
        u64 v=(t+u128(m)*n)>>64;
        return v>=n ? v-n:v;
    }
    bool passes(u64 a,int s,u64 d) const {
        u64 base=(a*one)%n;
        u64 x=base;
        for(int i=int(std::bit_width(d))-2;i>=0;--i){
            x=mul(x,x);
            if((d>>i)&1) x=mul(x,base);
        }
        if(x==one || x==n-one) return true;
        for(int j=1;j<s;++j){
            x=mul(x,x);
            if(x==n-one) return true;
        }
        return false;
    }
};
bool prime(u64 n){
    if(n<=97) return trial(n);
    if(!(n&1) || n%3==0 || n%5==0 || n%7==0 || n%11==0 || n%13==0 || n%17==0 ||
       n%19==0 || n%23==0 || n%29==0 || n%31==0 || n%37==0 || n%41==0 ||
       n%43==0 || n%47==0 || n%53==0 || n%59==0 || n%61==0 || n%67==0 ||
       n%71==0 || n%73==0 || n%79==0 || n%83==0 || n%89==0 || n%97==0) return false;
    // First strong pseudoprimes to the first 5, 7, 9 prime bases (OEIS A014233).
    check(n<=u64(maxN)*maxN/4,"candidate bound");
    int count=n<2'152'302'898'747ULL ? 5:n<341'550'071'728'321ULL ? 7:9;
    constexpr u64 bases[]={2,3,5,7,11,13,17,19,23};
    Montgomery M(n);
    int s=std::countr_zero(n-1);
    u64 d=(n-1)>>s;
    for(int i=0;i<count;++i) if(!M.passes(bases[i],s,d)) return false;
    return true;
}
// Store phi only for odd numbers. For n=2^e t with t odd, multiply phi(t)
// by 2^(e-1) if e>0.
std::unique_ptr<u32[]> odd;
u32 phi(u32 n){
    int e=std::countr_zero(n);
    return odd[(n>>e)/2]<<std::max(e-1,0);
}
void sieve(u32 N){
    odd.reset(new u32[N/2+1]);
    std::vector<u32> primes;
    for(u32 p=3;u64(p)*p<=N;p+=2) if(trial(p)) primes.push_back(p);
    constexpr u32 B=32768;
    u32 blocks=((N+1)/2+B-1)/B;
    #pragma omp parallel for schedule(dynamic)
    for(u32 b=0;b<blocks;++b){
        u32 l=2*b*B+1,len=std::min(B,(N-l)/2+1),h=l+2*(len-1);
        u32 *tot=odd.get()+b*B;
        std::array<u32,B> rem;
        for(u32 j=0;j<len;++j) tot[j]=rem[j]=l+2*j;
        for(u32 p:primes){
            if(u64(p)*p>h) break;
            u32 first=(p-l%p)%p;
            if(first&1) first+=p;
            for(u32 j=first/2;j<len;j+=p){
                tot[j]-=tot[j]/p;
                do rem[j]/=p; while(rem[j]%p==0);
            }
        }
        for(u32 j=0;j<len;++j) if(rem[j]>1) tot[j]-=tot[j]/rem[j];
    }
}
std::vector<u32> factor;
std::unique_ptr<std::atomic<u32>[]> memo;
bool good(u32 k,u32 t){
    u64 p=u64(factor[k])*t-1;
    if(k>16 || (t&3u)) return prime(p);
    // Bit k-1 records that the value is known, bit k+15 records primality.
    // A single atomic operation publishes both bits and preserves other keys.
    auto& word=memo[t/4];
    u32 mask=1u<<(k-1),v=word.load(std::memory_order_relaxed);
    if(v&mask) return (v&(mask<<16))!=0;
    bool result=prime(p);
    word.fetch_or(mask|(result?mask<<16:0),std::memory_order_relaxed);
    return result;
}
u32 least(u32 n){
    for(u32 k=1;k*k<n;++k) if(good(k,phi(n-k*k))) return k;
    return 0;
}
u32 slow_least(u32 n){
    for(u32 k=1;k*k<n;++k)
        if(trial(u64(slow_phi(k*k))*slow_phi(n-k*k)-1)) return k;
    return 0;
}
void validate(u32 N,const char* path){
    std::ifstream ref(path);
    for(u32 n=1;n<=10000;++n){
        u32 id,a;
        ref>>id>>a;
        check(bool(ref)&&id==n,"OEIS index");
        u32 cnt=0;
        for(u32 k=1;k*k<n;++k){
            u32 m=n-k*k;
            u64 p=u64(slow_phi(k*k))*slow_phi(m)-1;
            bool ok=trial(p);
            check(p==u64(factor[k])*phi(m)-1,"candidate vs trial division");
            check(good(k,phi(m))==ok,"prime vs trial division");
            cnt+=ok;
        }
        check(cnt==a,"OEIS count");
    }
    for(u32 n=1;n<=std::min(N,100000u);++n){
        check(phi(n)==slow_phi(n),"initial totient");
        check(least(n)==slow_least(n),"initial minimum");
    }
    for(u32 n=1;n<=200000;++n) check(prime(n)==trial(n),"primality prefix");
    for(u64 n:{3215031751ULL,2152302898747ULL,3474749660383ULL,341550071728321ULL})
        check(!prime(n),"pseudoprime boundary");
    u64 state=1;
    for(int i=0;i<5000;++i){
        state=state*6364136223846793005ULL+1;
        u32 n=u32((state>>16)%N)+1;
        check(phi(n)==slow_phi(n),"sample totient");
        check(least(n)==slow_least(n),"sample minimum");
    }
}
struct Record {u32 n,k;};
struct Part {
    std::vector<Record> records;
    u64 sum=0;
    u32 fail=0;
};
int main(int argc,char**argv){
    u64 arg=argc>=2?std::strtoull(argv[1],nullptr,10):maxN;
    check(arg>=10000 && arg<=maxN,"limit");
    u32 N=arg;
    omp_set_num_threads(std::min(8,omp_get_max_threads()));
    std::cout<<std::fixed<<std::setprecision(3);
    std::cout<<"# N="<<N<<" threads="<<omp_get_max_threads()<<std::endl;
    sieve(N);
    factor.push_back(0);
    for(u32 k=1;k*k<=N;++k) factor.push_back(k*phi(k));
    memo.reset(new std::atomic<u32>[N/4+1]());
    std::cout<<"# sieve and cache ready "<<seconds()<<" s"<<std::endl;
    validate(N,argc>=3?argv[2]:"b.txt");
    std::cout<<"# passed OEIS counts 1..10000, independent minima through "<<std::min(N,100000u)
             <<", 5000 samples and primality tests "<<seconds()<<" s"<<std::endl;
    std::cout<<"# record n least_k m phi(k^2) phi(m) prime\n# checkpoint upper_bound cases sum_least_k max_least_k wall_seconds"<<std::endl;
    u32 record=0;
    u64 sum=0;
    constexpr u32 chunk=65536;
    for(u32 lo=6;lo<=N;){
        u32 hi=std::min(N, lo<=1'000'000 ? 1'000'000u :
                 lo<=10'000'000 ? 10'000'000u :
                 lo<=20'000'000 ? 20'000'000u :
                 lo<=50'000'000 ? 50'000'000u : ((lo-1)/50'000'000u+1)*50'000'000u);
        u32 size=(hi-lo+chunk)/chunk;
        std::vector<Part> parts(size);
        #pragma omp parallel for schedule(dynamic)
        for(u32 i=0;i<size;++i){
            auto& part=parts[i];
            u32 r=record;
            u64 subtotal=0;
            for(u32 n=lo+i*chunk,last=std::min(hi,lo+(i+1)*chunk-1);n<=last;++n){
                u32 k=least(n);
                if(!k){part.fail=n;break;}
                subtotal+=k;
                if(k>r){part.records.push_back({n,k});r=k;}
            }
            part.sum=subtotal;
        }
        for(auto& part:parts){
            for(auto [n,k]:part.records) if(k>record){
                check(slow_least(n)==k,"record independent check");
                u32 m=n-k*k;
                std::cout<<"record "<<n<<" "<<k<<" "<<m<<" "<<factor[k]<<" "<<phi(m)<<" "
                         <<u64(factor[k])*phi(m)-1<<std::endl;
                record=k;
            }
            if(part.fail){
                std::cout<<"NO WITNESS "<<part.fail<<std::endl;
                return 2;
            }
            sum+=part.sum;
        }
        std::cout<<"checkpoint "<<hi<<" "<<hi-5<<" "<<sum<<" "<<record<<" "<<seconds()<<std::endl;
        lo=hi+1;
    }
    std::cout<<"# completed"<<std::endl;
}
