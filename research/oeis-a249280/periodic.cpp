#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
struct Row {unsigned char q=0,l=0,h=0,g=0,s=0;int m=0;};
using Rows=vector<Row>;
int p,depthmax,maxSeen;long long work,cap,initial,cycles;vector<long> widthCount;
unordered_map<string,char> used;vector<Rows> path;
string key(const Rows&a){string k;for(auto x:a){int j=(((x.m*2+x.g)*10+x.h)*2+x.l)*2+x.q;k+=char(j);k+=char(j>>8);k+=char(j>>16);}return k;}
void report(){if(cycles++>3)return;cout<<"SPATIAL CYCLE p="<<p<<" depth="<<path.size()<<'\n';for(const auto &a:path){for(auto x:a)cout<<int(x.s)<<','<<int(x.q)<<','<<int(x.l)<<','<<int(x.g)<<','<<x.m<<' ';cout<<'\n';}cout<<flush;}
void visit(const Rows& a,int depth);
void child(const Rows&a,Rows&b,int i,int s,int start,int depth){
 if(work>=cap)return;
 if(i==p){if(s==start)visit(b,depth+1);return;}
 auto x=a[i];
 for(int q=0;q<2;q++){if((s+q)/10!=x.q)continue;int l=(s+x.l)%10,h=(s+q)%10,y=x.g?int(x.h):h;int m=x.m|(1<<l)|(1<<y);if(m==1023)continue;
  b[i]={(unsigned char)q,(unsigned char)((s+x.l)/10),(unsigned char)h,x.g,(unsigned char)s,m};child(a,b,i+1,l+y,start,depth);}
}
void visit(const Rows&a,int depth){
 if(work>=cap)return;auto k=key(a);auto it=used.find(k);if(it!=used.end()){if(it->second==1){path.push_back(a);report();path.pop_back();}return;}
 used[k]=1;work++;widthCount[min(depth,depthmax)]++;maxSeen=max(maxSeen,depth);
 if(depth<depthmax){path.push_back(a);Rows b(p);for(int s=0;s<19;s++)child(a,b,0,s,s,depth);path.pop_back();}
 used[k]=2;
}
void outer(Rows&a,int i,int s,int start){
 if(work>=cap)return;
 if(i==p){if(s!=start)return;
  for(int k=1;k<p;k++)for(int j=0;j<p;j++){int x=2*a[(j+k)%p].s+a[(j+k)%p].q,y=2*a[j].s+a[j].q;if(x<y)return;if(x>y)break;}
  initial++;visit(a,1);return;}
 for(int q=0;q<2;q++){int h=(s+q)%10,g=(s+q)/10,l=s%10,y=g?1:h;
  a[i]={(unsigned char)q,(unsigned char)(s/10),(unsigned char)h,(unsigned char)g,(unsigned char)s,(1<<l)|(1<<y)};outer(a,i+1,l+y,start);}
}
int main(int argc,char**argv){p=atoi(argv[1]);depthmax=argc>2?atoi(argv[2]):55;cap=argc>3?atoll(argv[3]):500000;Rows a(p);widthCount.resize(depthmax+1);
 for(int s=1;s<19;s++)outer(a,0,s,s);
 cout<<"period "<<p<<" visited "<<work<<" cap "<<cap<<" root necklaces "<<initial<<" max width "<<maxSeen<<" spatial cycles "<<cycles<<" depthlimit "<<depthmax<<endl;
}
