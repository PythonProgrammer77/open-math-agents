#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using namespace std;
using Mask=uint64_t;
struct Face {Mask support;vector<Mask> edges;};
int main(int argc,char**v){
 if(argc!=4)return 1;int n=stoi(v[1]),samples=stoi(v[2]),maxtries=stoi(v[3]);
 if(n<2||n>6)return 2;
 int nv=1<<n,nf=1;for(int i=0;i<n;i++)nf*=3;
 int fac=1;for(int i=2;i<=n;i++)fac*=i;
 auto fact=[](int k){int v=1;while(k>1)v*=k--;return v;};
 vector<int> score(1<<(n+1));for(int y=0;y<(int)score.size();y++){
  for(int k=0;k<=n;)if(!(y>>k&1))k++;else{
   int a=k;while(k<=n&&(y>>k&1))k++;
   score[y]+=fac/(fact(a)*fact(k-1-a)*fact(n-k+1));
  }
 }
 vector<Face> faces(nf);vector<int> p3(n,1);
 for(int i=1;i<n;i++)p3[i]=3*p3[i-1];
 for(int f=0;f<nf;f++){
  int lo=0,free=0;
  for(int k=0;k<n;k++){int t=f/p3[k]%3;if(t==1)lo|=1<<k;if(t==2)free|=1<<k;}
  for(int x=free;;x=(x-1)&free){faces[f].support|=Mask(1)<<(lo|x);if(!x)break;}
 }
 for(int f=0;f<nf;f++)for(int k=0;k<n;k++){int t=f/p3[k]%3;if(t!=2)faces[f].edges.push_back(faces[f+(2-t)*p3[k]].support);}

 auto count=[&](Mask truth){int c=0;for(auto& face:faces){if(face.support&~truth)continue;bool good=true;for(auto x:face.edges)if(!(x&~truth)){good=false;break;}if(good)c++;}return c;};
 auto compat=[&](Mask f){
   vector<int> vals(n,-1);vector<vector<pair<int,int>>> g(n);
   for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int a=0;a<nv;a++)if(!(a>>i&1)&&!(a>>j&1)){
    int b=a^(1<<i),c=a^(1<<j),d=b^(1<<j);
    if(((f>>a&1)+(f>>b&1)+(f>>c&1)+(f>>d&1))!=3)continue;
    int miss=!(f>>a&1)?a:!(f>>b&1)?b:!(f>>c&1)?c:d;
    int parity=((miss>>i)^(miss>>j))&1;g[i].push_back({j,parity});g[j].push_back({i,parity});
   }
   for(int x=0;x<n;x++)if(vals[x]<0){vals[x]=0;vector<int> q{x};for(size_t j=0;j<q.size();j++)for(auto [b,f]:g[q[j]]){
     int expected=vals[q[j]]^f;if(vals[b]<0){vals[b]=expected;q.push_back(b);}else if(vals[b]!=expected)return false;}}
   return true;
 };
 mt19937_64 rng(87435);int found=0,strict=0;Mask full=n<6?((Mask(1)<<nv)-1):~Mask(0);
 for(int trial=0;trial<samples;trial++){
  Mask f=rng()&full;int score=count(f);
  for(int step=0;step<70;step++){
   int best=score,ties=0;bool equal=false;Mask selected=f;
   for(int i=0;i<nv;i++)for(int j=-1;j<i;j++){
    Mask next=f^(Mask(1)<<i);if(j>=0)next^=Mask(1)<<j;
    int v=count(next);if(v==score)equal=true;
    if(v>best){best=v;selected=next;ties=1;}else if(v==best&&v>score){if(rng()%++ties==0)selected=next;}
   }
   if(best==score){if(!equal){strict++;if(!compat(f)){cout<<"strict incompatible two-edit local maximum n "<<n<<" mask "<<f<<" prime count "<<score<<endl;found++;}}
     break;}
   f=selected;score=best;
  }
  if(found>=maxtries)break;
 }
 cout<<"trials requested "<<samples<<" strict two-edit peaks "<<strict<<" incompatible peaks "<<found<<"\n";
}
