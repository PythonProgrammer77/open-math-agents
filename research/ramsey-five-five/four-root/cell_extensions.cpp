// Complete induced-cell catalog. Record the range of red attachments of a
// vertex in another class, separately for every pair of shared-root capacities.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
using Signature=std::array<int,21>;
int main(int argc,char**argv){
    if(argc!=2)return 1;
    std::set<Signature> found;
    const int counts[10]={1,1,2,4,11,34,156,1044,12346,274668};
    for(int n=1;n<=9;++n){
        std::ifstream input(std::string(argv[1])+"/graph"+std::to_string(n)+".g6");
        int checked=0;std::string line;
        while(n==1?checked==0:bool(std::getline(input,line))){
            ++checked;int g[9]{},e=0,full=(1<<n)-1;
            if(n>1)assert((int)line.size()==1+(n*(n-1)/2+5)/6 && line.at(0)-63==n);
            for(int j=0,k=0;j<n;++j)for(int i=0;i<j;++i,++k){
                if((line[1+k/6]-63)>>(5-k%6)&1){++e;g[i]|=1<<j;g[j]|=1<<i;}
            }
            int omega[512]{},alpha[512]{};
            for(int z=1;z<=full;++z){
                int without=z&(z-1),v=std::countr_zero((unsigned)z);
                omega[z]=std::max(omega[without],1+omega[without&g[v]]);
                alpha[z]=std::max(alpha[without],1+alpha[without&~g[v]]);
            }
            if(omega[full]>4||alpha[full]>3)continue;
            int minimum[5][4],maximum[5][4];
            for(int a=0;a<=4;++a)for(int b=0;b<=3;++b){minimum[a][b]=10;maximum[a][b]=-1;}
            for(int z=0;z<=full;++z){
                int a=omega[z],b=alpha[full^z],k=std::popcount((unsigned)z);
                minimum[a][b]=std::min(minimum[a][b],k);maximum[a][b]=std::max(maximum[a][b],k);
            }
            for(int a=0;a<=4;++a)for(int b=0;b<=3;++b){
                if(a){
                    minimum[a][b]=std::min(minimum[a][b],minimum[a-1][b]);
                    maximum[a][b]=std::max(maximum[a][b],maximum[a-1][b]);
                }
                if(b){
                    minimum[a][b]=std::min(minimum[a][b],minimum[a][b-1]);
                    maximum[a][b]=std::max(maximum[a][b],maximum[a][b-1]);
                }
            }
            Signature table{};table[0]=n;table[1]=omega[full];table[2]=alpha[full];table[3]=e;
            for(int red=0;red<4;++red)for(int blue=0;blue<2;++blue){
                int offset=4+4*red+2*blue;
                table[offset]=minimum[3-red][3-blue];
                table[offset+1]=maximum[3-red][3-blue];
            }
            table[20]=0;found.insert(table);
        }
        assert(checked==counts[n]);
    }
    std::cout<<"n omega alpha edges then min/max red row sizes for (shared_red,shared_blue) lexicographically\n";
    for(auto s:found){for(int i=0;i<20;++i)std::cout<<(i?" ":"")<<s[i];std::cout<<'\n';}
}
