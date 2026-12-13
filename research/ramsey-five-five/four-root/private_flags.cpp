// Exact two-donor projection into one (4,4)-private class. A colored flagged
// graph is stored in all labelings with the shared set first. Lookup is exact.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;using M=unsigned;using Key=unsigned long long;using G=vector<M>;
G decode(const string&s){int n=s.at(0)-63,k=0;G g(n);for(int i=0;i<n;++i)for(int j=0;j<i;++j,++k)if(((s.at(1+k/6)-63)>>(5-k%6))&1){g[i]|=1u<<j;g[j]|=1u<<i;}return g;}
vector<int> points(M m){vector<int> a;while(m){a.push_back(countr_zero(m));m&=m-1;}return a;}
Key pack(const G&g,const vector<int>&w,int s){Key key=size(w)*4+s;for(int i=0;i<int(size(w));++i)for(int j=0;j<i;++j)key=2*key+((g[w[i]]>>w[j])&1);return key;}
using Types=unordered_map<Key,M>;
struct Result{bool good[4][36][36]{};};
ofstream witness;
M role[4][9]{};
Types donors(const string&dir){
 Types raw,out;
 for(int n=2;n<=13;++n){ifstream in(dir+"/r35_"+to_string(n)+".g6");vector<string> lines;string line;if(!in && n==2)lines={"A?","A_"};else{assert(in);while(in>>line)lines.push_back(line);}
  for(auto&s:lines){auto g=decode(s);M universe=(1u<<n)-1;
   for(int i=0;i<n;++i)for(auto l:points(g[i])){int a=popcount(g[i]);M A=universe&~(g[i]|(1u<<i)),S=g[l]&A;int left=popcount(S),u=popcount(A);assert(a>=1 && a<=4 && left==popcount(g[l])-1 && left<=3 && u<=8);
    auto v=points(S),extra=points(A&~S);v.insert(v.end(),extra.begin(),extra.end());auto key=pack(g,v,left);M flag=1u<<(a-1);role[left][u]|=flag;
    if(raw[key]&flag)continue;raw[key]|=flag;
    do{do{out[pack(g,v,left)]|=flag;}while(next_permutation(v.begin()+left,v.end()));}while(next_permutation(v.begin(),v.begin()+left));
   }
  }
 }
 return out;
}
void add_graph(const Types&roles,const G&g,const string& raw,Result&r){
 int n=size(g);M full=(1u<<n)-1;vector<unsigned char> ind(full+1),clean(full+1);ind[0]=clean[0]=1;
 using Buckets=array<vector<M>,36>;unordered_map<M,Buckets> cells;
 for(M A=1;A<=full;++A){int i=countr_zero(A);M rest=A&(A-1);ind[A]=ind[rest] && !(rest&g[i]);clean[A]=clean[rest] && ind[rest&g[i]];}
 for(M A=0;A<=full;++A)if(clean[A]){int u=popcount(A);assert(u<=8);
  for(M S=A;;S=(S-1)&A){int s=popcount(S);
   if(s<=3 && ind[S] && role[s][u]){auto vertices=points(S),extra=points(A&~S);vertices.insert(vertices.end(),extra.begin(),extra.end());auto loc=roles.find(pack(g,vertices,s));
    if(loc!=roles.end()){auto& blocks=cells[S];for(auto a:points(loc->second))blocks[u*4+a].push_back(A&~S);}}
   if(!S)break;
  }
 }
 for(auto&[S,sets]:cells){int s=popcount(S);for(int a=0;a<36;++a)if(!sets[a].empty())for(int b=a;b<36;++b)if(!r.good[s][a][b] && !sets[b].empty()){
    bool works=false;for(auto x:sets[a]){for(auto y:sets[b])if(!(x&y)){works=true;witness<<n<<' '<<s<<' '<<a/4<<' '<<a%4+1<<' '<<b/4<<' '<<b%4+1<<' '<<raw<<' '<<(S|x)<<' '<<(S|y)<<'\n';break;}if(works)break;}
    if(works)r.good[s][a][b]=r.good[s][b][a]=true;
 }}
}
#ifndef RAMSEY_PRIVATE_DONORS_ONLY
int main(int argc,char**argv){if(argc<4)return 2;witness.open(argv[2]);assert(witness);auto types=donors(argv[1]);std::cerr<<types.size()<<" exact labeled flagged graphs\n";
 cout<<"p s u a v b admissible\n";
 for(int z=3;z<argc;++z){int p=stoi(argv[z]);ifstream src(string(argv[1])+"/r44_"+to_string(p)+".g6");assert(src);Result r{};string g;int count=0;
  while(src>>g){add_graph(types,decode(g),g,r);++count;}
  int inputs=0,ok=0;for(int s=0;s<=3;++s)for(int x=0;x<36;++x)if((role[s][x/4]>>(x%4))&1)for(int y=x;y<36;++y)if((role[s][y/4]>>(y%4))&1){
   int u=x/4,v=y/4;if(u+v-s>p)continue;++inputs;ok+=r.good[s][x][y];cout<<p<<' '<<s<<' '<<u<<' '<<x%4+1<<' '<<v<<' '<<y%4+1<<' '<<r.good[s][x][y]<<'\n';}
  cerr<<"private order "<<p<<" graphs "<<count<<" eligible roles "<<inputs<<" compatible "<<ok<<" impossible "<<inputs-ok<<'\n';
 }
}

#endif
