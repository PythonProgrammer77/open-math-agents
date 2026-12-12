#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
using namespace std;
struct Face {unsigned body;vector<unsigned> up;int lo,hi;};
int main(int argc,char**v){
 if(argc!=2)return 1;int n=stoi(v[1]);if(n<1||n>4)return 2;
 int N=1<<n,states=1<<N;
 vector<Face> faces;
 for(int hi=0;hi<N;hi++)for(int lo=hi;;lo=(lo-1)&hi){
  unsigned body=0;for(int x=lo;;x=(x+1)|lo){if((x&~hi)==0)body|=1u<<x;if(x==hi)break;}
  vector<unsigned> sup;
  for(int i=0;i<n;i++)if((lo>>i&1)||!(hi>>i&1)){
   unsigned other=0;for(int x=0;x<N;x++)if(body>>x&1)other|=1u<<(x^(1<<i));
   sup.push_back(other);
  }
  faces.push_back({body,sup,lo,hi});if(!lo)break;
 }
 vector<int> pi(states),end(states),comp(states);
 for(unsigned f=0;f<(unsigned)states;f++){
  vector<Face> prime;
  for(auto& face:faces){
   if((face.body&f)!=face.body)continue;bool good=true;
   for(unsigned extra:face.up)if((extra&f)==extra){good=false;break;}
   if(good)prime.push_back(face);
  }
  pi[f]=prime.size();
  vector<unsigned> forbidden;
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int a=0;a<N;a++){
   if((a>>i&1)||(a>>j&1))continue;int b=a^(1<<i),c=a^(1<<j),d=b^(1<<j);
   if(((f>>a&1)+(f>>b&1)+(f>>c&1)+(f>>d&1))!=3)continue;
   int corner=!(f>>a&1)?a:!(f>>b&1)?b:!(f>>c&1)?c:d;
   for(int m=0;m<N;m++)if(((corner^m)>>i ^ (corner^m)>>j)&1)forbidden.push_back(m);
  }
  sort(forbidden.begin(),forbidden.end());forbidden.erase(unique(forbidden.begin(),forbidden.end()),forbidden.end());
  comp[f]=(int)forbidden.size()<N;
  for(int origin=0;origin<N;origin++){
   bool clear=true;
   for(auto& face:prime){
    int free=face.lo^face.hi,lo=face.lo|(origin&free),hi=face.hi&~(origin&free);
    for(int i=0;i<n;i++)if(!(free>>i&1)){
     int corner=((face.lo^origin)>>i&1)?lo:hi;
     if(f>>(corner^(1<<i))&1){clear=false;break;}
    }if(!clear)break;
   }if(clear){end[f]=1;break;}
  }
  if(comp[f]&&!end[f])return 3;
 }
 for(auto* seed:{&comp,&end}){
  for(int flips=1;flips<=2;flips++){
   vector<int> seen=*seed,Q;for(int i=0;i<states;i++)if(seen[i])Q.push_back(i);
   int starts=Q.size();
   for(size_t t=0;t<Q.size();t++){int g=Q[t];auto relax=[&](int f){if(!seen[f]&&pi[f]<=pi[g]){seen[f]=1;Q.push_back(f);}};
    for(int i=0;i<N;i++){int f=g^(1<<i);relax(f);if(flips==2)for(int j=0;j<i;j++)relax(f^(1<<j));}
   }
   int fail=0,example=-1,largest=-1;
   for(int i=0;i<states;i++)if(!seen[i]){fail++;if(pi[i]>largest){largest=pi[i];example=i;}}
   cout<<"n "<<n<<" target "<<(seed==&comp?"compatible":"exposed")<<" flips "<<flips<<" starts "<<starts<<" reach "<<Q.size()<<" fail "<<fail<<" largest blocked prime count "<<largest<<" example "<<example<<"\n";
  }
 }
}
