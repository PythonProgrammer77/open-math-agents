#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
struct Edge {int to=-1;uint16_t mask=0;bool grow=false;};
struct Node {array<Edge,2> edge;uint8_t last=0,lowerCarry=0;};
struct Frame {int v;int next;};
static vector<Node> cyclic(vector<Node>& a,int r) {
 const int n=a.size(); vector<int> tim(n,-1),low(n),on(n,-1),stk,grp(n,-1),size;
 vector<Frame> dfs;int seen=0;
 auto enter=[&](int v){tim[v]=low[v]=seen++;on[v]=stk.size();stk.push_back(v);dfs.push_back({v,0});};
 for(int v=0;v<n;v++) if(tim[v]<0) {
  enter(v);
  while(!dfs.empty()) {
   auto &f=dfs.back();int x=f.v;
   if(f.next<2){int y=a[x].edge[f.next++].to;if(y<0)continue;
    if(tim[y]<0){enter(y);continue;}
    if(on[y]>=0)low[x]=min(low[x],tim[y]);continue;
   }
   if(low[x]==tim[x]) {int cnt=0;while(true){int y=stk.back();stk.pop_back();on[y]=-1;grp[y]=size.size();cnt++;if(y==x)break;}size.push_back(cnt);}
   dfs.pop_back();if(!dfs.empty()){int p=dfs.back().v;low[p]=min(low[p],low[x]);}
  }
 }
 vector<int> idx(n,-1);long kept=0,edges=0,numcomp=0,maxcomp=0;vector<char> used(size.size());
 for(int v=0;v<n;v++)if(size[grp[v]]>1||a[v].edge[0].to==v||a[v].edge[1].to==v){idx[v]=kept++;if(!used[grp[v]]){used[grp[v]]=1;numcomp++;maxcomp=max(maxcomp,long(size[grp[v]]));}}
 vector<Node> result;result.reserve(kept);
 for(int v=0;v<n;v++)if(idx[v]>=0){Node p=a[v];for(auto &e:p.edge){if(e.to>=0 && grp[v]==grp[e.to]) {e.to=idx[e.to];edges++;} else e.to=-1;}result.push_back(p);}
 cout<<"width "<<r<<" candidate "<<n<<" recurrent "<<kept<<" edge "<<edges<<" SCC "<<numcomp<<" largest "<<maxcomp<<endl;
 return result;
}
int main(int argc,char**argv){
 int goal=argc>3?atoi(argv[3]):1023;
 int limit=argc>1?atoi(argv[1]):80;size_t cap=argc>2?strtoull(argv[2],nullptr,10):5000000;
 // Node zero is unused at positive width, since the leading digit is nonzero.
 vector<Node>a(19);
 for(int s=1;s<=18;s++){a[s].last=s;a[s].lowerCarry=s/10;
  for(int q=0;q<2;q++){bool g=s+q>=10;int l=s%10,h=g?1:(s+q)%10;
   if((((1<<l)|(1<<h))&goal)==goal)continue;
   a[s].edge[q]={l+h,(uint16_t)((1<<l)|(1<<h)),g};}}
 auto prev=cyclic(a,1);a.clear();
 for(int r=2;!prev.empty()&&r<=limit;r++){
  if(prev.size()*19>cap){cout<<"candidate cap "<<cap<<" at width "<<r<<endl;return 2;}
  vector<Node> next(prev.size()*19);
  for(int p=0;p<(int)prev.size();p++)for(int s=0;s<19;s++){
   auto& x=next[p*19+s];const auto& par=prev[p];x.last=s;x.lowerCarry=(s+par.lowerCarry)/10;
   for(int q=0;q<=1;q++){int inner=(s+q)/10;auto e=par.edge[inner];if(e.to<0)continue;
    int l=(s+par.lowerCarry)%10;int h=e.grow?(par.last+inner)%10:(s+q)%10;
    int m=e.mask|(1<<l)|(1<<h);if((m&goal)==goal)continue;
    x.edge[q]={e.to*19+l+h,(uint16_t)m,e.grow};}}
  prev=cyclic(next,r);
 }
}
