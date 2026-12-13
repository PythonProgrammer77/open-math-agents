// Necessary local triangle and heavy-neighbor incidence cuts on all degree histograms.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using Five=std::array<int,5>;
const Five lower={57,68,77,88,101}; Five upper={90,96,101,105,110};
struct List {
    std::array<int,43> prefix{};
    explicit List(Five counts){int n=0;for(int k=0;k<5;++k)for(int j=0;j<counts[k];++j){prefix[n+1]=prefix[n]+19+k;++n;}assert(n==42);}
    int low(int k)const{return prefix[k];}int high(int k)const{return prefix[42]-prefix[42-k];}
};
// With a fixed sum of all neighbor degrees, the four heavy neighbors use
// at most the pool maximum and leave at least the d-4 smallest red degrees.
int max_triangles(int d,int neighbors,const List& pool){
    int types=std::min(pool.high(4),neighbors-pool.low(d-4));
    int withFour=std::min(9*d+16,11*d+types-112)/2;
    int withThree=(9*d+12)/2;if(d==20)withThree=std::min(withThree,95);
    return std::min(upper[d-19],std::max(withThree,withFour));
}
int quantify(const Five&ns,int m,int S){
    int totalTriangle2=0, square=0;
    for(int k=0;k<5;++k){totalTriangle2+=2*ns[k]*(upper[k]+upper[4-k]);square+=ns[k]*(19+k)*(19+k);}
    if(totalTriangle2<3*(5719+S))return 1;
    int loSum=0,hiSum=0;bool anyMissing=false;
    for(int k=0;k<5;++k)if(ns[k]){
        int d=19+k,b=42-d;Five rem=ns;--rem[k];List red(rem);std::reverse(rem.begin(),rem.end());List blue(rem);
        int lo=1000,hi=-1;
        for(int a=red.low(d);a<=red.high(d);++a){
            int bsum=42*b-(2*m-d-a);
            int tr=b*(b-1)/2-m+a;
            if(tr<lower[k]+lower[4-k] || tr>max_triangles(d,a,red)+max_triangles(b,bsum,blue))continue;
            lo=std::min(lo,a);hi=std::max(hi,a);
        }
        anyMissing|=hi<0;loSum+=lo*ns[k];hiSum+=hi*ns[k];
    }
    if(anyMissing)return 2;
    if(square<loSum || square>hiSum)return 3;
    return 4;
}
int main(int argc,char**argv){if(argc!=2 && argc!=3)return 1;
    if(argc==3){if(std::string(argv[2])!="sharp21")return 2;upper[2]=100;}
    std::ofstream out(argv[1]);out<<"n19 n20 n21 n22 n23 edges S stage\n";std::array<int,5> tally{};
    for(int a=0;a<=43;++a)for(int b=0;b<=43-a;++b)for(int c=0;c<=43-a-b;++c)for(int d=0;d<=43-a-b-c;++d){
        Five ns={a,b,c,d,43-a-b-c-d};int m2=0,S=0;
        for(int k=0;k<5;++k){m2+=ns[k]*(19+k);S+=ns[k]*(k-2)*(k-2);}
        if(m2%2 || m2>902)continue;
        int stage=quantify(ns,m2/2,S);++tally[stage];
        for(int n:ns)out<<n<<' ';
        out<<m2/2<<' '<<S<<' '<<stage<<'\n';
    }
    std::cout<<"canonical orientations (at most 451 edges) "<<std::accumulate(tally.begin(),tally.end(),0)<<'\n';
    for(int k=1;k<=4;++k)std::cout<<k<<' '<<tally[k]<<'\n';
}
