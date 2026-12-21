// Test all developed pairs directly; no orbit reduction or Python group code is used.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Perm=array<int,12>;
struct Check {
    int m[12][12]{},inverse[12]{},known=0,holes=0,exception=0;
    Perm f{},h{};int avail[12][12]{};
    vector<Perm> trans;ostream& witness;
    Check(int type,ostream& out):witness(out){
        if(type==4){
            array<int,4> p{0,1,2,3};vector<array<int,4>> A;
            do{int parity=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)parity^=p[i]>p[j];if(!parity)A.push_back(p);}while(next_permutation(p.begin(),p.end()));
            for(int i=0;i<12;i++)for(int j=0;j<12;j++){array<int,4> z;
                for(int a=0;a<4;a++)z[a]=A[i][A[j][a]];m[i][j]=find(A.begin(),A.end(),z)-A.begin();}
        }else for(int i=0;i<12;i++)for(int j=0;j<12;j++){
            if(type==0)m[i][j]=(i+j)%12;
            else {int e=i/6,u=j/6,a=i%6,b=j%6;
                m[i][j]=6*(e^u)+(12+a+(type>=2&&e?-b:b)+(type==3&&e&&u?3:0))%6;}}
        for(int i=0;i<12;i++){inverse[i]=find(m[i],m[i]+12,0)-m[i];
            if(inverse[i]>=12||m[inverse[i]][i]!=0||m[i][0]!=i||m[0][i]!=i)throw runtime_error("invalid group");
            for(int j=0;j<12;j++)for(int k=0;k<12;k++)if(m[i][m[j][k]]!=m[m[i][j]][k])throw runtime_error("associativity");}
    }
    void transversal(int r,unsigned columns,unsigned first,unsigned second){
        if(r==12){trans.push_back(h);return;}
        for(unsigned free=4095^columns;free;free&=free-1){int c=countr_zero(free);
            unsigned a=1u<<m[r][c],z=1u<<m[f[r]][c];
            if((first&a)||(second&z))continue;
            h[r]=c;transversal(r+1,columns|(1u<<c),first|a,second|z);}
    }
    void test(){
        known++;trans.clear();h[0]=0;transversal(1,1,1,1);
        // For a fixed row pair each transversal orbit supplies exactly one difference.
        for(int i=0;i<12;i++)for(int j=i+1;j<12;j++){
            unsigned required=4095^(1u|1u<<m[inverse[j]][i]|1u<<m[inverse[f[j]]][f[i]]);
            for(auto& x:trans)required&=~(1u<<m[x[j]][inverse[x[i]]]);
            if(required){holes++;return;}
        }
        exception++;if(trans.size()>63)throw runtime_error("exception too large for bit encoding");
        set<uint64_t> equations;
        for(int i=0;i<12;i++)for(int j=i+1;j<12;j++){
            uint64_t parts[12]{};
            for(size_t k=0;k<trans.size();k++)parts[m[trans[k][j]][inverse[trans[k][i]]]]|=uint64_t(1)<<k;
            for(auto v:parts)if(v)equations.insert(v);
        }
        witness<<trans.size()<<" "<<equations.size();for(auto v:equations)witness<<" "<<v;witness<<'\n';
    }
    void mappings(int r,unsigned before,unsigned difference){
        if(r==12){test();return;}
        for(unsigned free=4095^before;free;free&=free-1){int y=countr_zero(free);
            unsigned d=1u<<m[y][inverse[r]];if(difference&d)continue;
            f[r]=y;mappings(r+1,before|(1u<<y),difference|d);}
    }
};
int main(int n,char** argv){
    if(n!=2)return 2;ofstream out(argv[1]);int no=0;
    for(int t=0;t<5;t++){Check c(t,out);c.mappings(1,1,1);no+=c.exception;cout<<t<<" "<<c.known<<" "<<c.holes<<" "<<c.exception<<endl;}
    if(no!=12||!out)return 1;
}
