// Count exactly the marked population orbits violating the published degree-24 independent-set result.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;using Four=array<int,4>;using Six=array<int,6>;
const Six masks={3,5,9,6,10,12};
int pos(int i,int j){return find(masks.begin(),masks.end(),(1<<i)|(1<<j))-masks.begin();}
struct Action{Four p;Six q;};
int main(int argc,char**v){
 if(argc!=3)return 2;
 ifstream frames(v[1]),allowed(v[2]);string line;getline(allowed,line);getline(frames,line);
 set<array<int,3>> flagged;int a,b,c,d,e,f;long long freq;
 while(allowed>>a>>b>>c>>d>>e>>f>>freq){
    array<int,3> k={4*a+b,4*c+d,4*e+f};sort(k.begin(),k.end());flagged.insert(k);
 }
 vector<Action> group;Four p={0,1,2,3};do{Six q={pos(p[0],p[1]),pos(p[0],p[2]),pos(p[0],p[3]),pos(p[1],p[2]),pos(p[1],p[3]),pos(p[2],p[3])};group.push_back({p,q});}while(next_permutation(p.begin(),p.end()));
 int branch,affected=0;long long all=0,loss=0;
 while(frames>>branch){
    Four t;Six c;int pre,post;for(int&k:t)frames>>k;for(int&k:c)frames>>k;frames>>pre>>post;
    if(!branch)continue;all+=post;int candidates=0,cap=43;for(int k:t)cap-=k;for(int k:c)cap+=k;
    Four lo,hi;for(int i=0;i<4;++i){int floor=0,ceil=24,n=0;array<int,3> k{};
        for(int j=0;j<4;++j)if(i!=j){int c0=c[pos(i,j)];floor+=c0-t[j];ceil=min(ceil,c0+18);k[n++]=4*c0+t[j]-1;}
        sort(k.begin(),k.end());lo[i]=max(18,floor);hi[i]=min(23,ceil);
        if(floor<=24 && ceil==24 && flagged.count(k))candidates+=1<<i;
    }
    if(popcount(unsigned(candidates))<2)continue;
    vector<Four> stab;
    for(auto&op:group){bool yes=true;for(int i=0;i<4;++i)yes&=t[i]==t[op.p[i]];for(int i=0;i<6;++i)yes&=c[i]==c[op.q[i]];if(yes)stab.push_back(op.p);}
    int bad=0;
    for(int set=candidates;set;set=(set-1)&candidates)if(popcount(unsigned(set))>=2){
        Four degree{};auto go=[&](auto&&self,int i,int sum)->void{
            if(sum>cap)return;if(i==4){for(auto&m:stab)if(Four{degree[m[0]],degree[m[1]],degree[m[2]],degree[m[3]]}<degree)return;++bad;return;}
            int low=set>>i&1?24:lo[i];int high=set>>i&1?24:hi[i];
            for(degree[i]=low;degree[i]<=high;++degree[i])self(self,i+1,sum+degree[i]);
        };go(go,0,0);
    }
    assert(bad<=post);affected+=bad>0;loss+=bad;
 }
 assert(all==110050642);cout<<"H24 "<<all<<" multiple full-degree removed "<<loss<<" remaining "<<all-loss<<" affected frames "<<affected<<'\n';
}
