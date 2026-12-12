#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Mask=uint64_t;
using Perm=vector<int>;
int power(int a,int e,int p){int b=1;while(e){if(e&1)b=b*a%p; a=a*a%p;e>>=1;}return b;}
int primitive(int p){for(int g=2;g<p;g++){int k=1,x=g;while(x!=1){x=x*g%p;k++;}if(k==p-1)return g;}return 1;}
vector<Perm> generators(int n,const string& group){
  if(group=="trivial")return {};
  if(group=="rotate3pairs"||group=="rotate2pairs"||group=="rotate4pairs"||group=="rotate5"){
    int length=group=="rotate3pairs"?3:group=="rotate4pairs"?4:group=="rotate5"?5:2;
    int blocks=group=="rotate5"?1:n/length;
    Perm g(n);iota(g.begin(),g.end(),0);
    for(int block=0;block<blocks;block++)for(int k=0;k<length;k++)
      g[block*length+k]=block*length+(k+1)%length;
    return {g};
  }
  if(group=="binaryaffine"){
    vector<Perm> out;
    for(int k=0;k<3;k++){
      Perm g(n);int d=countr_zero((unsigned)n);
      for(int x=0;x<n;x++){
        if(k==0)g[x]=x^1;
        if(k==1)g[x]=((x<<1)&(n-1)) | (x>>(d-1));
        if(k==2)g[x]=x^((x&1)<<1);
      }out.push_back(g);
    }return out;
  }
  vector<Perm> out;int p=n-(group=="projective"||group=="psl");
  auto add=[&](auto action){Perm a(n);for(int i=0;i<n;i++)a[i]=i<p?action(i):i;out.push_back(a);};
  add([&](int i){return (i+1)%p;});
  if(group=="sym"){add([](int i){return i==0?1:(i==1?0:i);});return out;}
  if(group=="dihedral")add([&](int i){return (p-i)%p;});
  if(group=="affine"||group=="projective"||group=="psl"){
    int mul=primitive(p);if(group=="psl")mul=mul*mul%p;add([&](int i){return i*mul%p;});
    if(p<n){
      Perm inv(n);inv[0]=p;inv[p]=0;
      for(int i=1;i<p;i++)inv[i]=(p-power(i,p-2,p))%p;
      out.push_back(inv);
    }
  }
  return out;
}
int main(int argc,char**v){
  if(argc!=5)return 1;
  int n=stoi(v[1]),limit=stoi(v[3]);string group=v[2],file=v[4];
  if(n<2||n>16)return 2;
  auto gens=generators(n,group);int vertices=1<<n;
  vector<vector<int>> image;
  for(auto g:gens){
    vector<int> a(vertices);
    for(int x=1;x<vertices;x++)a[x]=a[x&(x-1)]|1<<g[countr_zero((unsigned)x)];
    image.push_back(move(a));
  }
  vector<int> label(vertices,-1),queue;int r=0;
  for(int a=0;a<vertices;a++)if(label[a]<0){
    queue={a};label[a]=r;
    for(size_t i=0;i<queue.size();i++)for(auto& g:image){int q=g[queue[i]];if(label[q]<0){label[q]=r;queue.push_back(q);}}
    r++;
  }
  cout<<"n "<<n<<" group "<<group<<" vertex orbits "<<r<<flush;
  if(r>64){cout<<" above requested exact-enumeration limit\n";return 0;}
  vector<int> p3(n+1,1),tricode(vertices);
  for(int k=1;k<=n;k++)p3[k]=p3[k-1]*3;
  for(int x=1;x<vertices;x++)tricode[x]=tricode[x&(x-1)]+p3[countr_zero((unsigned)x)];
  int faces=p3[n];
  vector<uint16_t> lower(faces),freebits(faces);
  vector<Mask> support(faces);
  for(int x=0;x<vertices;x++)support[tricode[x]]=Mask(1)<<label[x];
  for(int k=0;k<n;k++){
    for(int f=0;f<p3[k];f++){
      int a=f+p3[k],b=a+p3[k];
      lower[a]=lower[f]|(1<<k);freebits[a]=freebits[f];
      lower[b]=lower[f];freebits[b]=freebits[f]|(1<<k);
    }
  }
  for(int f=0;f<faces;f++)if(freebits[f]){
    int bit=countr_zero((unsigned)freebits[f]),delta=p3[bit];
    support[f]=support[f-delta]|support[f-2*delta];
  }
  vector<char> visited(faces);
  struct Record {Mask need;vector<Mask> forbid;int weight;};
  vector<Record> records;size_t norbits=0,productive=0;int64_t terms=0;
  for(int f=0;f<faces;f++)if(!visited[f]){
    norbits++;queue={f};visited[f]=1;
    for(size_t t=0;t<queue.size();t++)for(auto& g:image){
      int x=queue[t];int q=tricode[g[lower[x]]]+2*tricode[g[freebits[x]]];
      if(!visited[q]){visited[q]=1;queue.push_back(q);}
    }
    vector<Mask> ext;
    bool impossible=false;
    for(int b=0;b<n;b++)if(!(freebits[f]>>b&1)){
      int q=f+p3[b]*(2-(lower[f]>>b&1));
      Mask extra=support[q]&~support[f];
      if(!extra){impossible=true;break;}
      ext.push_back(extra);
    }
    if(impossible)continue;
    productive++;
    sort(ext.begin(),ext.end(),[](Mask a,Mask b){int x=popcount(a),y=popcount(b);return x==y?a<b:x<y;});
    vector<Mask> minimal;
    for(auto p:ext){bool covered=false;for(auto a:minimal)if((p&a)==a){covered=true;break;}if(!covered)minimal.push_back(p);}
    records.push_back({support[f],minimal,(int)queue.size()});
  }
  int threshold=limit;
  Mask bestMask=0;long long nodes=0,leaves=0;
  vector<int> initial(records.size());iota(initial.begin(),initial.end(),0);
  auto branch=[&](auto&& self,const vector<int>& active,Mask yes,Mask no,int guaranteed)->void{
    nodes++;int upper=guaranteed,lowerBound=guaranteed;
    int lossIfZero[64]={},lossIfOne[64]={};vector<int> undecided;undecided.reserve(active.size());
    for(int idx:active){
      const auto& c=records[idx];if(no&c.need)continue;
      Mask allowed=c.need&~yes, singles=0;bool blocked=false,complete=true;
      for(Mask ext:c.forbid){
        if(ext&no)continue;Mask gap=ext&~yes;
        if(!gap){blocked=true;break;}
        complete=false;if(has_single_bit(gap))singles|=gap;
      }
      if(blocked)continue;
      upper+=c.weight;
      if(!allowed&&complete){lowerBound+=c.weight;continue;}
      undecided.push_back(idx);
      for(Mask u=allowed;u;u&=u-1)lossIfZero[countr_zero(u)]+=c.weight;
      for(Mask u=singles;u;u&=u-1)lossIfOne[countr_zero(u)]+=c.weight;
    }
    if(lowerBound>threshold){threshold=lowerBound;bestMask=yes;cout<<" verified lower bound "<<threshold<<" profile "<<yes<<endl;}
    if(upper<=threshold){leaves++;return;}
    int bit=-1;int64_t bestScore=-1;
    for(int j=0;j<r;j++)if(!((yes|no)>>j&1)){
      int64_t score=(1LL+lossIfZero[j])*(1+lossIfOne[j])*100LL+lossIfZero[j]+lossIfOne[j];
      if(score>bestScore){bestScore=score;bit=j;}
    }
    if(bit<0){cerr<<"unresolved full profile"<<endl;exit(4);}
    Mask b=Mask(1)<<bit;
    self(self,undecided,yes|b,no,lowerBound);
    self(self,undecided,yes,no|b,lowerBound);
  };
  cout<<" face orbits "<<norbits<<" viable terms "<<productive<<" search starts"<<endl;
  branch(branch,initial,0,0,0);
  cout<<"certified upper bound "<<threshold<<" nodes "<<nodes<<" leaves "<<leaves<<" starting bound "<<limit<<" original winner "<<bestMask<<endl;
  if(threshold>limit){ofstream out(file);for(int i=0;i<vertices;i++)out<<(bestMask>>label[i]&1);out<<"\n";}
}