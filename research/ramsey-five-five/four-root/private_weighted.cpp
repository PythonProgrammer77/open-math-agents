// Calculate the optimal joint reciprocal contribution of the two common links
// that meet in an ordered private class. Link choices respect actual induced graphs.
#define RAMSEY_PRIVATE_DONORS_ONLY
#include "private_flags.cpp"
using Score=long long;constexpr Score D=5354228880LL, none=-1000*D;
using W=array<Score,4>;using Weighted=unordered_map<Key,W>;
struct Frontier{Score w[4][36][36];Frontier(){for(auto& p:w)for(auto& q:p)fill(q,q+36,none);}};
W empty_weights(){return {none,none,none,none};}
Weighted tables(const string&dir,Frontier&upper){
 Weighted rows,joined;Score maximal[4][36];for(auto&r:maximal)fill(r,r+36,none);
 for(int n=2;n<=13;++n){ifstream in(dir+"/r35_"+to_string(n)+".g6");vector<string> graphs;string line;if(n==2)graphs={"A?","A_"};else{assert(in);while(in>>line)graphs.push_back(line);}
  for(auto&source:graphs){auto g=decode(source);int h=0;for(auto r:g)h+=popcount(r);h/=2;if(!h)continue;assert(D%h==0);Score weight=(2*n-19)*(D/h);
   for(int i=0;i<n;++i)for(auto l:points(g[i])){M A=((1u<<n)-1)&~(g[i]|1u<<i),S=A&g[l];int s=popcount(S),u=popcount(A),a=popcount(g[i])-1;
    auto v=points(S),extra=points(A&~S);v.insert(v.end(),extra.begin(),extra.end());auto& entry=rows.try_emplace(pack(g,v,s),empty_weights()).first->second;
    entry[a]=max(entry[a],weight);maximal[s][4*u+a]=max(maximal[s][4*u+a],weight);
   }
  }
 }
 for(auto& [key,ws]:rows){int n=-1,s=-1;
  for(int u=0;u<=8;++u){int m=u*(u-1)/2;if((key>>m)/4==unsigned(u)){n=u;s=(key>>m)%4;break;}}
  assert(n>=0 && s<=n);G g(n);int bits=n*(n-1)/2;
  for(int i=0;i<n;++i)for(int j=0;j<i;++j)if(key>>(--bits)&1){g[i]|=1u<<j;g[j]|=1u<<i;}
  auto v=points((1u<<n)-1);
  do{do{auto&entry=joined.try_emplace(pack(g,v,s),empty_weights()).first->second;for(int a=0;a<4;++a)entry[a]=max(entry[a],ws[a]);}while(next_permutation(v.begin()+s,v.end()));}while(next_permutation(v.begin(),v.begin()+s));
 }
 for(int s=0;s<4;++s)for(int x=0;x<36;++x)for(int y=0;y<36;++y)if(maximal[s][x]>none && maximal[s][y]>none)upper.w[s][x][y]=maximal[s][x]+maximal[s][y];
 return joined;
}
using Entry=pair<Score,M>;
void weighted_graph(const Weighted&rw,const G&g,Frontier&f,const Frontier&upper){
 int n=size(g);M full=(1u<<n)-1;vector<unsigned char> ind(full+1),clean(full+1);ind[0]=clean[0]=1;
 array<array<bool,9>,4> needed{};
 for(int s=0;s<4;++s)for(int x=0;x<36;++x)for(int y=x;y<36;++y)if(x/4+y/4-s<=n && f.w[s][x][y]<upper.w[s][x][y])needed[s][x/4]=needed[s][y/4]=true;
 unordered_map<M,array<vector<Entry>,36>> groups;
 for(M A=1;A<=full;++A){int i=countr_zero(A);M rest=A&(A-1);ind[A]=ind[rest] && !(rest&g[i]);clean[A]=clean[rest] && ind[rest&g[i]];}
 for(M A=0;A<=full;++A)if(clean[A]){int u=popcount(A);assert(u<=8);
  for(M S=A;;S=(S-1)&A){int s=popcount(S);
   if(s<=3 && ind[S] && needed[s][u]){auto v=points(S),other=points(A&~S);v.insert(v.end(),other.begin(),other.end());auto k=rw.find(pack(g,v,s));
    if(k!=rw.end()){auto& choices=groups[S];for(int a=0;a<4;++a)if(k->second[a]>none)choices[4*u+a].emplace_back(k->second[a],A&~S);}}
   if(!S)break;
  }
 }
 for(auto&[S,gp]:groups){int s=popcount(S);for(auto& options:gp)sort(options.rbegin(),options.rend());
  for(int x=0;x<36;++x)if(!gp[x].empty())for(int y=x;y<36;++y)if(!gp[y].empty()){
   auto&best=f.w[s][x][y];if(best==upper.w[s][x][y])continue;
   for(auto [wx,X]:gp[x]){if(wx+gp[y].front().first<=best)break;
    for(auto [wy,Y]:gp[y]){if(wx+wy<=best)break;if(!(X&Y)){best=wx+wy;break;}}
   }
  }
 }
}
int main(int argc,char**argv){if(argc<4)return 2;Frontier upper;auto rows=tables(argv[1],upper);cerr<<rows.size()<<" labeled flagged weight domains\n";
 Frontier f;int previous=18;cout<<"p s u a v b marginal joint\n";
 for(int k=2;k<argc;++k){int p=stoi(argv[k]);assert(p<previous);previous=p;ifstream in(string(argv[1])+"/r44_"+to_string(p)+".g6");assert(in);string line;int count=0;
  bool attained_all=false;
  auto all_at_max=[&](){for(int s=0;s<4;++s)for(int x=0;x<36;++x)for(int y=x;y<36;++y)if(x/4+y/4-s<=p && f.w[s][x][y]<upper.w[s][x][y])return false;return true;};
  while(in>>line){weighted_graph(rows,decode(line),f,upper);++count;if(all_at_max()){attained_all=true;break;}
    if(p<=14 && getenv("RAMSEY_PRIVATE_SAMPLE") && count>=stoi(getenv("RAMSEY_PRIVATE_SAMPLE")))break;}
  bool complete=in.eof() || attained_all;
  int equal=0,smaller=0,impossible=0;
  for(int s=0;s<=3;++s)for(int x=0;x<36;++x)for(int y=x;y<36;++y){auto hi=upper.w[s][x][y],lo=f.w[s][x][y];if(hi==none || x/4+y/4-s>p)continue;
   if(lo==none)++impossible;else if(lo<hi)++smaller;else{assert(lo==hi);++equal;}
   cout<<p<<' '<<s<<' '<<x/4<<' '<<x%4+1<<' '<<y/4<<' '<<y%4+1<<' '<<hi<<' '<<lo<<'\n';}
  cout.flush();cerr<<p<<" donors "<<count<<" equal "<<equal<<" strictly lower "<<smaller<<" impossible "<<impossible<<" certified "<<complete<<'\n';
 }
}
