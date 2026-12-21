// Independent full-range check: Euler's linear totient sieve and ordinary
// unsigned-128 remainders for deterministic strong probable-prime tests.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <omp.h>
using U=std::uint64_t;
using I=std::uint32_t;
using Big=__uint128_t;
void require(bool condition){
    if(!condition){std::cerr<<"Verification failed.\n";std::abort();}
}
using Clock=std::chrono::steady_clock;
const auto start=Clock::now();
double seconds(){return std::chrono::duration<double>(Clock::now()-start).count();}
U power(U a,U b,U m){
    U x=1;
    while(b) {
        if(b&1) x=(Big(x)*a)%m;
        b>>=1;
        if(b) a=(Big(a)*a)%m;
    }
    return x;
}
bool verify_prime(U m){
    if(m<2) return false;
    if(m<=101) {
        for(U d=2;d*d<=m;++d) if(m%d==0) return false;
        return true;
    }
    if(m%2==0 || m%3==0 || m%5==0 || m%7==0 || m%11==0 || m%13==0 ||
       m%17==0 || m%19==0 || m%23==0 || m%29==0 || m%31==0 || m%37==0 ||
       m%41==0 || m%43==0 || m%47==0 || m%53==0 || m%59==0 || m%61==0 ||
       m%67==0 || m%71==0 || m%73==0 || m%79==0 || m%83==0 || m%89==0 ||
       m%97==0 || m%101==0) return false;
    require(m<341550071728321ULL);
    U d=m-1;
    while(d%2==0) d/=2;
    for(U base:{2,3,5,7,11,13,17}){
        U t=d, v=power(base,t,m);
        if(v==1) continue;
        while(v!=m-1 && t<(m-1)/2) {
            t*=2;
            v=(Big(v)*v)%m;
        }
        if(v!=m-1) return false;
    }
    return true;
}
struct Checkpoint{U hi,cases,sum,maximum;};
using Record=std::array<U,6>;
int main(int argc,char **argv) {
    omp_set_num_threads(std::min(8,omp_get_max_threads()));
    I limit=argc>1 ? std::strtoul(argv[1],nullptr,10) : 1000000000;
    require(limit>=10000 && limit<=1000000000);
    std::vector<Checkpoint> milestones;
    std::vector<Record> records;
    std::string line;
    while(std::getline(std::cin,line)){
        std::istringstream in(line);
        std::string tag;
        in>>tag;
        if(tag=="record"){
            Record r;
            for(auto& z:r) in>>z;
            require(bool(in));
            if(r[0]<=limit) records.push_back(r);
        } else if(tag=="checkpoint"){
            Checkpoint c;
            in>>c.hi>>c.cases>>c.sum>>c.maximum;
            require(bool(in));
            if(c.hi<=limit) milestones.push_back(c);
        }
    }
    require(!milestones.empty() && milestones.back().hi==limit);
    std::vector<I> T(limit+1),primes;
    T[1]=1;
    for(U i=2;i<=limit;++i) {
        if(!T[i]) {
            T[i]=i-1;
            if(i*i<=limit) primes.push_back(i);
        }
        for(U p:primes) {
            if(i*p>limit) break;
            if(i%p==0) {T[i*p]=T[i]*p;break;}
            T[i*p]=T[i]*(p-1);
        }
    }
    std::cout<<"Euler sieve ready after "<<seconds()<<" s"<<std::endl;
    U sum=0,record=0,lo=6,idx=0;
    constexpr U batch=50000;
    for(auto c:milestones) {
        U blocks=(c.hi-lo+batch)/batch;
        std::vector<U> subtotal(blocks);
        std::vector<std::vector<Record>> changes(blocks);
        #pragma omp parallel for schedule(dynamic)
        for(U b=0;b<blocks;++b){
            U high=record, acc=0;
            for(U n=lo+b*batch;n<=std::min(c.hi,lo+(b+1)*batch-1);++n) {
                U k=1;
                while(k<=136 && k*k<n && !verify_prime(U(T[k*k])*T[n-k*k]-1)) ++k;
                require(k<=136 && k*k<n);
                acc+=k;
                if(k>high) {
                    high=k;
                    U m=n-k*k, a=T[k*k], e=T[m];
                    changes[b].push_back({n,k,m,a,e,a*e-1});
                }
            }
            subtotal[b]=acc;
        }
        for(U b=0;b<blocks;++b) {
            sum+=subtotal[b];
            for(auto r:changes[b]) if(r[1]>record) {
                require(idx<records.size() && r==records[idx]);
                record=r[1];
                ++idx;
            }
        }
        require(sum==c.sum && record==c.maximum && c.hi-5==c.cases);
        std::cout<<"Checked "<<c.hi<<" sum="<<sum<<" max="<<record<<" seconds="<<seconds()<<std::endl;
        lo=c.hi+1;
    }
    require(idx==records.size());
    std::cout<<"All "<<idx<<" records and "<<milestones.size()<<" milestones agree."<<std::endl;
}
