#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using Mask=uint64_t;using Value=int64_t;
Value choose[45][45];
struct Face {int a,b,bit;vector<int> vertices,up;};
int main(int argc,char**v){
 if(argc!=6)return 1;
 int n=stoi(v[1]),k=stoi(v[2]),restarts=stoi(v[3]),steps=stoi(v[4]),m=n-k;
 if(n>38||k<1||k>5||k>n)return 2;
 string file=v[5];mt19937_64 rng(298453+n*271+k*1385);
 for(int i=0;i<=n;i++){choose[i][0]=choose[i][i]=1;for(int j=1;j<i;j++)choose[i][j]=choose[i-1][j-1]+choose[i-1][j];}
 auto segment=[](int a,int b){return ((Mask(2)<<b)-1)^((Mask(1)<<a)-1);};
 vector<Value> dp(n+2);vector<Mask> profile(n+2);
 for(int b=0;b<=n;b++){
  dp[b+1]=dp[b];profile[b+1]=profile[b];
  for(int a=0;a<=b;a++){
   Value value=dp[max(0,a-1)]+choose[n][b]*choose[b][a];
   if(value>dp[b+1]){dp[b+1]=value;profile[b+1]=profile[max(0,a-1)]|segment(a,b);}
  }
 }
 Value target=dp[n+1];int p=1<<k,c=1;
 for(int i=0;i<k;i++)c*=3;
 vector<int> pow3(k,1);for(int i=1;i<k;i++)pow3[i]=3*pow3[i-1];
 vector<Face> f(c);
 for(int i=0;i<c;i++){
  int lo=0,fr=0;
  for(int j=0;j<k;j++){int a=i/pow3[j]%3;if(a==1)lo|=1<<j;if(a==2)fr|=1<<j;else f[i].up.push_back(i+(2-a)*pow3[j]);}
  f[i].bit=fr?countr_zero((unsigned)fr):-1;f[i].a=lo;
  if(fr)f[i].b=pow3[f[i].bit];
  for(int s=fr;;s=(s-1)&fr){f[i].vertices.push_back(s|lo);if(!s)break;}
 }
 vector<Mask> all(c);Mask allowed=segment(0,m);
 auto count=[&](const vector<Mask>& s){
  for(int i=0;i<c;i++)all[i]=f[i].bit<0?s[f[i].a]:(all[i-f[i].b]&all[i-2*f[i].b]);
  Value total=0;
  for(int i=0;i<c;i++){
   Mask t=all[i];
   while(t){
    int a=countr_zero(t),b=a+countr_one(t>>a)-1;Mask run=segment(a,b);t^=run;
    bool max=true;for(int e:f[i].up)if((all[e]&run)==run){max=false;break;}
    if(max)total+=choose[m][b]*choose[b][a];
   }
  }
  return total;
 };
 vector<Mask> symmetric(p);for(int x=0;x<p;x++)symmetric[x]=(profile[n+1]>>popcount((unsigned)x))&allowed;
 if(count(symmetric)!=target)return 3;
 Value best=target,bestDistinct=0;size_t eval=0;uniform_real_distribution<double> unit(0.0,1.0);
 for(int restart=0;restart<restarts;restart++){
  vector<Mask> s=symmetric;
  if(restart%4==1){for(int i=0;i<p;i++){int distance=(int)(rng()%7)-3;s[i]=(distance<0?s[i]>>-distance:s[i]<<distance)&allowed;}}
  if(restart%4==2){for(auto& x:s)x=rng()&allowed;}
  Value cur=count(s);
  for(int t=0;t<steps;t++){
   vector<Mask> next=s;int ty=rng()%8,r=rng()%(m+1),x=rng()%p,fi=rng()%c;
   if(ty<=2){next[x]^=Mask(1)<<r;}
   else if(ty==3){next[x]=(rng()%2?next[x]>>1:next[x]<<1)&allowed;}
   else if(ty==4){next[x]=next[x^(1<<(rng()%k))];}
   else if(ty==5){int level=rng()%(n+1);for(int y:f[fi].vertices){int rr=level-popcount((unsigned)y);if(rr>=0&&rr<=m)next[y]^=Mask(1)<<rr;}}
   else if(ty==6){Mask flip=Mask(1)<<r;for(int y:f[fi].vertices)next[y]^=flip;}
   else {int end=min(m,r+int(rng()%4));next[x]^=segment(r,end);}
   Value val=count(next);eval++;
   double temp=max(0.002,1.0-((double)t/steps))*target*(restart%5+1)*0.004;
   if(val>=cur||unit(rng)<exp((double)(val-cur)/temp)){s=move(next);cur=val;}
   if(cur<target)bestDistinct=max(bestDistinct,cur);
   if(cur>best){
    best=cur;ofstream out(file);out<<n<<" "<<k<<" "<<best<<" "<<target<<"\n";for(auto x:s)out<<x<<" ";out<<"\n";
    cout<<"witness "<<n<<" "<<k<<" "<<cur<<" exceeds "<<target<<endl;
   }
  }
 }
 cout<<"n "<<n<<" distinguished "<<k<<" best "<<best<<" symmetric exact "<<target<<" best strictly below "<<bestDistinct<<" evaluations "<<eval<<"\n";
}
