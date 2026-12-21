// Targeted search on signed lines carrying two or three negative points.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U = unsigned;
const U all = 4095;
struct Line {U n,p;};
struct Search {
 vector<Line> tris, selected;
 vector<U> edges; vector<vector<U>> initial;
 array<U,12> cover{}, neighbours{}; array<int,12> ps{},nr{},ct{};
 vector<int> misses; vector<Line> witness; unsigned long long nodes=0,leaves=0,limit; bool limited=false;
 static int card(U x){return popcount(x);}
 template<class F> static void bits(U x,F f){while(x){int i=countr_zero(x);f(i);x&=x-1;}}
 void change(Line l,bool add){
   bits(l.n,[&](int i){if(add)cover[i]|=l.p;else cover[i]^=l.p;});
   bits(l.p,[&](int i){if(add)neighbours[i]|=l.p&~(1u<<i);else neighbours[i]^=l.p&~(1u<<i);ps[i]+=add?1:-1;});
 }
 void init(){
   for(auto l:tris){change(l,true);bits(l.p,[&](int i){ct[i]++;});}
   for(auto e:edges)bits(e,[&](int i){nr[i]++;});
   for(auto l:tris)bits(l.n,[&](int i){nr[i]++;});
   for(auto e:edges){vector<U> opts;
     for(U p=0;p<=all;p++)if(card(p)==3&&!(e&p)){
       bool ok=true;for(auto t:tris)if(card(e&t.n)+card(p&t.p)!=1)ok=false;
       if(ok)opts.push_back(p);
     }initial.push_back(move(opts));}
 }
 bool extendSingles(int i,vector<Line>& chosen,array<U,12>& used,vector<int>& vacant){
   if(i==12){for(int v:vacant)if(v!=1)return false;witness=tris;witness.insert(witness.end(),selected.begin(),selected.end());witness.insert(witness.end(),chosen.begin(),chosen.end());return true;}
   U rem=all&~((1u<<i)|cover[i]);int u=countr_zero(rem);
   vector<U> pairs;bits(rem&~(1u<<u),[&](int v){pairs.push_back((1u<<u)|(1u<<v));});
   for(U first:pairs){vector<U> parts={first};if(rem!=first)parts.push_back(rem^first);
     auto fresh=used;auto next=vacant;bool ok=true;
     for(U p:parts){if(card(p)!=2){ok=false;break;}int f=countr_zero(p);U q=p^(1u<<f);int v=countr_zero(q);
       if((neighbours[f]|fresh[f])&q){ok=false;break;}fresh[f]|=q;fresh[v]|=1u<<f;
       for(int j=0;j<(int)tris.size();j++)if(!(tris[j].n&(1u<<i))&&!(tris[j].p&p)){
         U adj=0;for(U e:edges)if(e&tris[j].n)adj|=e&~tris[j].n;
         if(!(tris[j].p&~adj&(1u<<i))||++next[j]>1){ok=false;break;}}
     }
     if(!ok)continue;
     for(U p:parts)chosen.push_back({1u<<i,p});
     if(extendSingles(i+1,chosen,fresh,next))return true;
     chosen.resize(chosen.size()-parts.size());
   }return false;
 }
 bool dfs(U todo){
   if(limit&&++nodes>limit){limited=true;return false;}if(!limit)++nodes;
   int h=edges.size()+tris.size();
   if(!todo){++leaves;
     for(auto t:tris){int s=0;bits(t.p,[&](int i){s+=ps[i];});if(s!=h)return false;}
     for(int i=0;i<(int)selected.size();i++){int s=0;auto l=selected[i];bits(l.p,[&](int x){s+=ps[x];});bits(l.n,[&](int x){s+=nr[x];});if(s!=h+4-misses[i])return false;}
     vector<Line> chosen;array<U,12> used{};vector<int> vacant(tris.size());return extendSingles(0,chosen,used,vacant);
   }
   int best=-1;vector<pair<U,int>> options;
   for(U left=todo;left;left&=left-1){int j=countr_zero(left);U e=edges[j];vector<pair<U,int>> opts;
     for(U p:initial[j]){
       bool ok=true;bits(e,[&](int i){if(cover[i]&p)ok=false;});
       bits(p,[&](int i){if((neighbours[i]&p)||2*(ps[i]+1)+ct[i]>11)ok=false;});if(!ok)continue;
       int miss=-1;for(int i=0;i<(int)selected.size();i++)if(!(selected[i].n&e)&&!(selected[i].p&p)){
         if(miss!=-1||misses[i]){ok=false;break;}miss=i;}
       if(ok)opts.push_back({p,miss});
     }
     if(opts.empty())return false;
     if(best<0||opts.size()<options.size()){best=j;options=move(opts);}
   }
   for(auto [p,miss]:options){Line l{edges[best],p};change(l,true);selected.push_back(l);misses.push_back(miss!=-1);if(miss!=-1)misses[miss]++;
     if(dfs(todo^(1u<<best)))return true;
     if(limited)return false;
     if(miss!=-1)misses[miss]--;misses.pop_back();selected.pop_back();change(l,false);
   }return false;
 }
};
int main(int argc,char**argv){if(argc!=6)return 2;int start=stoi(argv[2]),end=stoi(argv[3]);ifstream in(argv[1]);int id,c,m;while(in>>id>>c){Search s;for(int i=0;i<c;i++){U a,b;in>>a>>b;s.tris.push_back({a,b});}in>>m;for(int i=0;i<m;i++){U e;in>>e;s.edges.push_back(e);}if(id<start||id>=end)continue;s.limit=stoull(argv[4]);s.init();bool found=s.dfs((1u<<m)-1);cout<<id<<' '<<c<<' '<<(found?"witness":s.limited?"budget":"excluded")<<' '<<s.nodes<<' '<<s.leaves<<endl;if(found){ofstream f(string(argv[5])+"/thick-"+to_string(id)+".txt");for(auto l:s.witness)f<<l.n<<' '<<l.p<<'\n';}}
}
