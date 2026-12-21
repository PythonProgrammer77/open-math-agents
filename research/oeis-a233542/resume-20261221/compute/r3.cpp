// R3 scan for 6 <= n <= 3*10^9. Reuse only elementary number-theory routines.
#define R3_SCAN
#include "attack.cpp"

struct R3 {
    unsigned M,L,G,A=0;
    unsigned S[5]{}, C[5]{}, hits[4]{}, first[4]{}, factors[4]{};
};
R3 scan(unsigned n) {
    R3 d;
    d.M=isqrt(n-1);
    d.L=bit_width(n)-1;
    d.G=bit_width(d.L)-1;
    assert(d.G<=4 && (n<=8192 || d.G>=3));
    for(unsigned k=1;k<=d.M;k++){
        unsigned m=n-k*k;
        u64 v=u64(k)*phi[k]*totient(m)-1;
        assert(v%2==1 && v<3825123056546413051ULL);
        if(v<2)continue;
        bool is_prime=prime(v);
        d.A+=is_prime;
        unsigned defect=4,survivor=4;
        if(n>8192){
            for(unsigned h=0;h<d.G;h++){
                u64 y=v+h*h,t=isqrt(y);
                if(t*t!=y || t<h+2)continue;
                assert(!is_prime);
                d.hits[h]++;
                defect=min(defect,h);
                u64 p=t-h, q=t+h;
                assert(p*q==v && (p&1) && p>=3 && q<=p+6);
                // p is the least prime divisor iff p is prime and q has no
                // prime divisor below p. Here q<=p+6 < p² when p>=5.
                // For p=3, q is odd, so no smaller prime divides it.
                if(prime(p) && (p==3 || prime(q))){
                    survivor=min(survivor,h);
                    d.factors[h]++;
                }
            }
            if(defect<4)d.first[defect]++;
            for(unsigned j=3;j<=d.G;j++){
                d.C[j]+=defect<j;
                d.S[j]+=is_prime || survivor<j;
            }
        }else d.S[0]+=is_prime;
    }
    return d;
}
int main(){
    setup();
    vector<unsigned> cases;
    for(Case c;cin>>c.n>>c.label;){
        assert(c.n>=6 && c.n<=3000000000u);
        cases.push_back(c.n);
    }
    vector<R3> result(cases.size());
    #pragma omp parallel for num_threads(5) schedule(dynamic,1)
    for(int i=int(cases.size())-1;i>=0;i--)result[i]=scan(cases[i]);
    cout<<"n M L G A S0 S3 C3 S4 C4 hit0 hit1 hit2 hit3 first0 first1 first2 first3 fac0 fac1 fac2 fac3\n";
    for(size_t i=0;i<cases.size();i++){
        auto d=result[i];
        cout<<cases[i]<<" "<<d.M<<" "<<d.L<<" "<<d.G<<" "<<d.A
            <<" "<<d.S[0]<<" "<<d.S[3]<<" "<<d.C[3]<<" "<<d.S[4]<<" "<<d.C[4];
        for(auto v:d.hits)cout<<" "<<v;
        for(auto v:d.first)cout<<" "<<v;
        for(auto v:d.factors)cout<<" "<<v;
        cout<<"\n";
    }
}
