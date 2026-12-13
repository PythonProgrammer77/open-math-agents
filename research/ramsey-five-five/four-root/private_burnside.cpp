// Independent orbit count. Recreate private classes from the fifteen mask cells,
// then count fixed degree lists using cycles of each stabilizing relabeling.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;using Four=array<int,4>;using Mask=unsigned;using Wide=long long;
const array<int,6> edges={3,5,9,6,10,12};
int main(int argc,char** argv){
 if(argc!=4)return 2;ifstream frames(argv[1]),h24(argv[2]);ofstream ledger(argv[3]);string line;getline(frames,line);getline(h24,line);
 set<array<int,3>> flags;array<int,3> f;int d,t;Wide n;
 while(h24>>d>>t){f[0]=4*d+t;for(int i=1;i<3;++i){h24>>d>>t;f[i]=4*d+t;}h24>>n;sort(f.begin(),f.end());flags.insert(f);}
 vector<Four> perm;Four p={0,1,2,3};do{perm.push_back(p);}while(next_permutation(p.begin(),p.end()));
 int adjacent;Wide all=0,pass=0,excl=0;int affected=0;
 while(frames>>adjacent){Four tr;array<int,16> code{},x{};int before,after;
  for(int i=0;i<4;++i){frames>>tr[i];x[15^(1<<i)]=tr[i]-1;}
  for(int mask:edges){frames>>code[mask];int above=0;for(int i=0;i<4;++i)if(!(mask>>i&1))above+=x[15^(1<<i)];x[mask]=code[mask]-2-above;assert(x[mask]>=0);}
  frames>>before>>after;if(!adjacent)continue;
  int occupied=accumulate(x.begin(),x.end(),0);Four fixed_degree{},upper{};array<Mask,4> bad{};
  for(int j=0;j<4;++j){fixed_degree[j]=3;int count=0;f={};
   for(int mask=0;mask<15;++mask)if(mask>>j&1)fixed_degree[j]+=x[mask];
   upper[j]=24;for(int i=0;i<4;++i)if(i!=j){int pair=(1<<j)|(1<<i);f[count++]=4*code[pair]+tr[i]-1;upper[j]=min(upper[j],18+code[pair]);}
   sort(f.begin(),f.end());if(upper[j]==24 && !flags.count(f))--upper[j];
   for(int i=0;i<4;++i)if(i!=j){int other=15^(1<<i)^(1<<j),s=0,part=0;array<int,2> uv{};
    for(int mask=0;mask<15;++mask)if((mask>>j&1)&&!(mask>>i&1)){
     part+=x[mask];if((mask&other)==other)s+=x[mask];
     uv[0]+=(mask&(other&-other))?x[mask]:0;uv[1]+=(mask&(other&(other-1)))?x[mask]:0;
    }
    int want=fixed_degree[j]+17-part;if(s==1 && uv==array<int,2>{8,8} && want>=18 && want<=upper[j])bad[j]|=1u<<want;
   }
  }
  int maxcount=count(upper.begin(),upper.end(),24);
  if(maxcount<2 && !(bad[0]|bad[1]|bad[2]|bad[3])){all+=after;pass+=after;continue;}
  Wide stay=0,badcnt=0;int stabilizer=0;
  for(const auto&q:perm){bool ok=true;for(int i=0;i<4;++i)ok&=tr[i]==tr[q[i]];
   for(int i=0;i<4;++i)for(int j=i+1;j<4;++j)ok&=code[(1<<i)|(1<<j)]==code[(1<<q[i])|(1<<q[j])];if(!ok)continue;
   ++stabilizer;vector<Mask> cycles;Mask covered=0;
   for(int i=0;i<4;++i)if(!(covered>>i&1)){Mask cycle=0;for(int j=i;!(cycle>>j&1);j=q[j])cycle|=1u<<j;cycles.push_back(cycle);covered|=cycle;}
   auto visit=[&](auto&&self,int k,int free,int num24,bool fail)->void{
    if(k==int(cycles.size())){++stay;badcnt+=fail;return;}auto cy=cycles[k];int size=popcount(cy),lo=18,hi=24,offset=0;Mask avoid=0;
    for(int j=0;j<4;++j)if(cy>>j&1){lo=max(lo,fixed_degree[j]);hi=min(hi,upper[j]);offset+=fixed_degree[j];avoid|=bad[j];}
    for(int v=lo;v<=hi && size*v-offset<=free;++v)if(num24+(v==24)*size<=1)self(self,k+1,free-(size*v-offset),num24+(v==24)*size,fail||((avoid>>v)&1u));
   };visit(visit,0,39-occupied,0,false);
  }
  assert(stabilizer && stay%stabilizer==0 && badcnt%stabilizer==0);stay/=stabilizer;badcnt/=stabilizer;
  assert(stay<=after);all+=after;pass+=stay;excl+=badcnt;
  if(badcnt){++affected;ledger<<1;for(auto v:tr)ledger<<' '<<v;for(int m:edges)ledger<<' '<<code[m];ledger<<' '<<stay<<' '<<badcnt<<'\n';}
 }
 cout<<"catalog flags "<<flags.size()<<" unrestricted "<<all<<" degree-24 independent "<<pass<<" private-set obstruction "<<excl<<" on "<<affected<<" frames; passing "<<pass-excl<<'\n';
}
