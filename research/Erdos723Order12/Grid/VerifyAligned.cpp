// Reconstruct graph markings; test pairwise-compatible thick line choices and color missing pairs.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Mask=uint16_t;
const Mask U=4095;
int sizeOf(Mask z){return popcount(z);}
struct Block{Mask positive,negative;};
int hits(Block a,Block b){return sizeOf(a.positive&b.positive)+sizeOf(a.negative&b.negative);}
struct Verifier {
 vector<Block> triangles,candidates;vector<Mask> edges;vector<int> extra;
 vector<vector<int>> domain;vector<vector<uint8_t>> common;vector<int> picked,partner;
 unsigned long long dfsnodes=0,full=0,extendable=0;
 bool goodSingles(){
   vector<Block> family=triangles;for(int a:picked)family.push_back(candidates[a]);
   array<Mask,12> occupied{};bool used[12][12]{};
   for(auto b:family)for(int i=0;i<12;i++){
     if(b.negative>>i&1)occupied[i]|=b.positive;
     if(b.positive>>i&1)for(int j=i+1;j<12;j++)if(b.positive>>j&1)used[i][j]=true;
   }
   vector<Mask> missing;for(int i=0;i<12;i++)for(int j=i+1;j<12;j++)if(!used[i][j])missing.push_back((1<<i)|(1<<j));
   vector<int> countextra(triangles.size(),0);
   auto color=[&](auto&& recurse,size_t level)->bool{
     if(level==missing.size()){
       for(int i=0;i<12;i++)if((occupied[i]|(1<<i))!=U)return false;
       return all_of(countextra.begin(),countextra.end(),[](int i){return i==1;});
     }
     int best=100;size_t chosen=0;vector<pair<int,Mask>> usable;
     for(size_t q=level;q<missing.size();q++){
       Mask e=missing[q];vector<pair<int,Mask>> avail;
       for(int n=0;n<12;n++)if(!(e&(occupied[n]|(1<<n)))){
         Mask absent=0;bool ok=true;
         for(size_t j=0;j<triangles.size();j++)if(!hits({e,Mask(1<<n)},triangles[j])){
           if(extra[j]!=n||countextra[j])ok=false;absent|=1<<j;}
         if(ok)avail.emplace_back(n,absent);
       }
       if(avail.empty())return false;
       if(int(avail.size())<best){best=avail.size();chosen=q;usable=move(avail);}
     }
     swap(missing[level],missing[chosen]);auto e=missing[level];
     for(auto [n,absent]:usable){occupied[n]|=e;for(size_t j=0;j<triangles.size();j++)if(absent>>j&1)countextra[j]++;
       if(recurse(recurse,level+1))return true;
       for(size_t j=0;j<triangles.size();j++)if(absent>>j&1)countextra[j]--;occupied[n]^=e;
     }swap(missing[level],missing[chosen]);return false;
   };return color(color,0);
 }
 void clique(Mask unassigned){
   dfsnodes++;if(!unassigned){full++;if(goodSingles())extendable++;return;}
   vector<pair<int,int>> best;int k=-1;
   for(int a=0;a<int(domain.size());a++)if(unassigned>>a&1){
     vector<pair<int,int>> allowed;
     for(int b:domain[a]){int lone=-1;bool works=true;
       for(size_t s=0;s<picked.size();s++){auto t=common[b][picked[s]];
         if(t>=2 || (!t&&(lone!=-1||partner[s]!=-1))){works=false;break;}if(!t)lone=s;}
       if(works)allowed.emplace_back(b,lone);
     }
     if(allowed.empty())return;
     if(k==-1||allowed.size()<best.size()){k=a;best=move(allowed);}
   }
   for(auto [opt,previous]:best){if(previous!=-1)partner[previous]=picked.size();partner.push_back(previous);picked.push_back(opt);
     clique(unassigned^(1<<k));picked.pop_back();partner.pop_back();if(previous!=-1)partner[previous]=-1;}
 }
 void run(){
   for(Mask edge:edges){vector<int> eligible;
     for(int a=0;a<12;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++){
       Block opt{Mask((1<<a)|(1<<b)|(1<<c)),edge};if(opt.positive&edge)continue;
       if(!all_of(triangles.begin(),triangles.end(),[&](auto t){return hits(t,opt)==1;}))continue;
       eligible.push_back(candidates.size());candidates.push_back(opt);
     }domain.push_back(move(eligible));}
   common.resize(candidates.size());for(size_t a=0;a<candidates.size();a++)for(auto b:candidates)common[a].push_back(hits(b,candidates[a]));
   clique((1<<edges.size())-1);
 }
};
int main(int argc,char**argv){if(argc!=2)return 2;ifstream input(argv[1]);string code;int graphs=0;array<unsigned long long,5> cases{},nodes{},leaves{},found{};
 while(getline(input,code)){if(code.size()!=12||code[0]!='K')return 3;graphs++;bool adj[12][12]{};vector<Mask> graph,cliques;
   int bit=0;for(int b=1;b<12;b++)for(int a=0;a<b;a++,bit++)if((code[1+bit/6]-63)>>(5-bit%6)&1){adj[a][b]=adj[b][a]=true;graph.push_back((1<<a)|(1<<b));}
   for(int a=0;a<12;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++)if(adj[a][b]&&adj[b][c]&&adj[c][a])cliques.push_back((1<<a)|(1<<b)|(1<<c));
   vector<Mask> marked;
   auto mark=[&](auto&& self,size_t start,Mask occupied)->void{
     int count=marked.size();if(count>=2){vector<Mask> residue;vector<Mask> possible;bool valid=true;
       for(Mask e:graph)if(none_of(marked.begin(),marked.end(),[&](Mask t){return (e&t)==e;}))residue.push_back(e);
       for(Mask t:marked){Mask n=0;for(Mask e:residue)if(e&t)n|=e&~t;if(sizeOf(n)!=3){valid=false;break;}possible.push_back(n);}
       vector<Block> fixed;vector<int> extra;
       auto assign=[&](auto&& go,int i)->void{
         if(i==count){cases[count]++;Verifier v;v.triangles=fixed;v.extra=extra;v.edges=residue;reverse(v.edges.begin(),v.edges.end());v.run();nodes[count]+=v.dfsnodes;leaves[count]+=v.full;found[count]+=v.extendable;return;}
         for(int e=0;e<12;e++)if(!((marked[i]|possible[i])>>e&1)){Block cur{Mask(possible[i]|(1<<e)),marked[i]};
           if(!all_of(fixed.begin(),fixed.end(),[&](auto s){return hits(s,cur)==1;}))continue;
           fixed.push_back(cur);extra.push_back(e);go(go,i+1);extra.pop_back();fixed.pop_back();}
       };if(valid)assign(assign,0);
     }
     if(count==4)return;
     for(size_t j=start;j<cliques.size();j++)if(!(cliques[j]&occupied)){marked.push_back(cliques[j]);self(self,j+1,occupied|cliques[j]);marked.pop_back();}
   };mark(mark,0,0);
 }
 cout<<"cubic graphs "<<graphs<<'\n';for(int i=2;i<=4;i++)cout<<i<<' '<<cases[i]<<' '<<nodes[i]<<' '<<leaves[i]<<' '<<found[i]<<'\n';
 if(graphs!=94||cases[2]!=777||cases[3]!=182||cases[4]||found[2]||found[3])return 1;
}
