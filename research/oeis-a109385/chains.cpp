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
 vector<vector<int>> chains;
 vector<int> pi(n);iota(pi.begin(),pi.end(),0);
 do{vector<int> l={0};for(int i:pi)l.push_back(l.back()^(1<<i));chains.push_back(l);}while(next_permutation(pi.begin(),pi.end()));
 long long tested=0,gaps=0,weakgaps=0,convex=0;int worst=0;Mask worstf=0;
 mt19937_64 rng(147297);
 for(Mask i=0;i< (samples ? (Mask)samples:Mask(1)<<nv);i++){
  Mask truth=samples?rng():i;
  if(samples&&i%4==0){
   truth=0;int optimal=max_element(score.begin(),score.end())-score.begin();int origin=rng()%nv;
   for(int x=0;x<nv;x++)if(optimal>>popcount((unsigned)(x^origin))&1)truth|=Mask(1)<<x;
   for(int k=0;k<1+(int)(i%11);k++)truth^=Mask(1)<<(rng()%nv);
  }
  if(n<6)truth&=(Mask(1)<<nv)-1;
  int count=0;bool endpoint=true;
  for(int f=0;f<nf;f++){auto& face=faces[f];if(face.support&~truth)continue;
   bool good=true;for(auto e:face.edges)if(!(e&~truth)){good=false;break;}
   if(!good)continue;count++;
   int lo=countr_zero(face.support),hi=63-countl_zero(face.support);
   for(int j=0;j<n;j++)if((lo>>j&1)&&(truth>>(lo^(1<<j))&1))endpoint=false;
   else if(!(hi>>j&1)&&(truth>>(hi|(1<<j))&1))endpoint=false;
  }
  if(endpoint)convex++;
  int best=0,bestsingle=0,min=100000;
  for(int origin=0;origin<nv;origin++){int sum=0;
   for(auto& c:chains){int m=0;for(int j=0;j<=n;j++)m|=((truth>>(origin^c[j]))&1)<<j;
    sum+=score[m];bestsingle=max(bestsingle,score[m]);}
   best=max(best,sum);min=std::min(min,sum);
  }
  tested++;
  if(best<count*fac){if(gaps++<maxtries)cout<<"averaging gap "<<truth<<" prime "<<count<<" best mean times factorial "<<best<<" strongest chain "<<bestsingle<<"\n";}
  if(bestsingle<count){weakgaps++;if(weakgaps<=maxtries)cout<<"single-chain gap "<<truth<<" prime "<<count<<" strongest chain "<<bestsingle<<"\n";}
  if(count*fac-best>worst){worst=count*fac-best;worstf=truth;}
 }
 cout<<"n "<<n<<" tested "<<tested<<" failures of best orientation mean "<<gaps<<" failures of best single chain "<<weakgaps<<" endpoint condition (standard orientation) "<<convex<<" worst scaled mean gap "<<worst<<" at "<<worstf<<"\n";
}
