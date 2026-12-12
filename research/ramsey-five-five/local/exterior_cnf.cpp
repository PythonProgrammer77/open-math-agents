// Rebuild the one-exterior Ramsey CNFs for the published mixed-degree alignments.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using Mask=unsigned;
using Key=std::uint64_t;
struct Graph {int n;std::array<Mask,24> a{};
 explicit Graph(const std::string& l):n(l.at(0)-63){int k=0;for(int i=0;i<n;++i)for(int j=0;j<i;++j,++k)if((l.at(1+k/6)-63)&(1<<(5-k%6))){a[i]|=1u<<j;a[j]|=1u<<i;}}
 Key key(unsigned p)const{
   Mask m=a[p];std::array<unsigned char,24>d{};
   for(Mask v=m;v;v&=v-1){unsigned i=std::countr_zero(v);d[i]=std::popcount(a[i]&m);}
   Key s=0;
   for(Mask v=m;v;v&=v-1){unsigned i=std::countr_zero(v);unsigned f=1<<18;for(Mask w=m&a[i];w;w&=w-1)f+=1u<<(3*d[std::countr_zero(w)]);Key h=f;h=(h^(h>>30))*0xbf58476d1ce4e5b9ull;h=(h^(h>>27))*0x94d049bb133111ebull;s+=h^(h>>31);}
   return s;
 }
};
using Word=uint64_t;
struct Partial {
 int n{};
 std::array<Word,43> red{}, blue{};
 void put(int x,int y,bool r){auto& t=r?red:blue;t[x]|=Word(1)<<y;t[y]|=Word(1)<<x;}
 bool forbids(const std::array<Word,43>& a,int x,int y)const{
   if(std::popcount(a[x])>=24||std::popcount(a[y])>=24)return true;
   Word others=a[x]&a[y];if(std::popcount(others)>13)return true;
   while(others){int p=std::countr_zero(others);others&=others-1;Word u=others&a[p];while(u){int q=std::countr_zero(u);u&=u-1;if(u&a[q])return true;}}
   return false;
 }
 bool possible(int depth){
   int bestx=-1,besty=-1,score=-1;
   for(;;){bool changed=false;bestx=-1;score=-1;
     for(int x=0;x<n;++x){Word unknown=(~(red[x]|blue[x]))&((Word(1)<<n)-1)&~((Word(2)<<x)-1);
       while(unknown){int y=std::countr_zero(unknown);unknown&=unknown-1;bool fr=forbids(red,x,y),fb=forbids(blue,x,y);
         if(fr&&fb)return false;
         if(fr||fb){put(x,y,fb);changed=true;}else{int k=std::popcount(red[x]&red[y])+std::popcount(blue[x]&blue[y]);if(k>score){score=k;bestx=x;besty=y;}}
       }
     }
     if(!changed)break;
   }
   if(bestx<0||depth==0)return true;
   Partial other=*this;put(bestx,besty,true);other.put(bestx,besty,false);
   return possible(depth-1)||other.possible(depth-1);
 }
};
#include <filesystem>
#include <sstream>
struct Input {int t,p,id,r,k;std::array<int,13> im{};};
bool reduce(Partial& g){for(;;){bool changed=false;for(int i=0;i<g.n;++i)for(int j=0;j<i;++j)if(!((g.red[i]|g.blue[i])>>j&1)){bool red=g.forbids(g.red,i,j),blue=g.forbids(g.blue,i,j);if(red&&blue)return false;if(red||blue){g.put(i,j,blue);changed=true;}}if(!changed)return true;}}
struct Clauses {
 const Partial& g;std::array<std::array<int,43>,43> edge{};std::array<int,5> chosen{};std::vector<std::vector<int>> clauses;int variables=0;
 explicit Clauses(const Partial& p):g(p){for(int i=0;i<g.n;++i)for(int j=0;j<i;++j)if(!((g.red[i]|g.blue[i])>>j&1))edge[i][j]=edge[j][i]=++variables;}
 void list_fives(bool red,Word allowed,int k){if(k==5){std::vector<int> lits;for(int i=0;i<5;++i)for(int j=0;j<i;++j){int x=edge[chosen[i]][chosen[j]];if(x)lits.push_back(red?-x:x);}clauses.push_back(std::move(lits));return;}
  while(std::popcount(allowed)>=5-k){int p=std::countr_zero(allowed);allowed&=allowed-1;chosen[k]=p;list_fives(red,allowed&~(red?g.blue[p]:g.red[p]),k+1);}}
 void output(std::ofstream& f){Word universe=(Word(1)<<g.n)-1;list_fives(false,universe,0);list_fives(true,universe,0);f<<"p cnf "<<variables<<' '<<clauses.size()<<'\n';for(auto& c:clauses){for(int x:c)f<<x<<' ';f<<"0\n";}}
};
int main(int argc,char**argv){if(argc<6)return 2;std::ifstream a(argv[1]),b(argv[2]),table(argv[3]);int ext=std::stoi(argv[4]),limit=argc>6?std::stoi(argv[6]):1000000;std::filesystem::path dir=argv[5];std::filesystem::create_directories(dir);std::vector<Graph> left;std::string l;while(std::getline(a,l))left.emplace_back(l);std::vector<Input> jobs;std::unordered_map<int,Graph> right;std::unordered_map<int,bool> need;
 while(std::getline(table,l)&&int(jobs.size())<limit){std::istringstream f(l);Input x;if(!(f>>x.t>>x.p>>x.id>>x.r>>x.k))return 3;for(int i=0;i<x.k;++i)if(!(f>>x.im[i]))return 4;jobs.push_back(x);need[x.id]=true;}
 int idx=0;while(std::getline(b,l)){++idx;if(need.count(idx))right.emplace(idx,Graph(l));}int j=0;for(auto x:jobs){++j;auto& g=left.at(x.t-1);auto& h=right.at(x.id);Partial p;std::array<int,24> rr{};rr[x.r]=g.n;int k=0,n=g.n+1;for(Mask c=g.a[x.p];c;c&=c-1)rr[x.im[k++]]=std::countr_zero(c);for(int i=0;i<h.n;++i)if(i!=x.r&&!(h.a[x.r]>>i&1))rr[i]=n++;p.n=n+ext;
  for(int i=0;i<g.n;++i){p.put(i,g.n,true);for(int j=0;j<i;++j)p.put(i,j,g.a[i]>>j&1);}for(int i=0;i<h.n;i++){p.put(rr[i],x.p,true);for(int j=0;j<i;++j)p.put(rr[i],rr[j],h.a[i]>>j&1);}for(int i=n;i<p.n;++i){p.put(i,x.p,false);p.put(i,g.n,false);}
  auto path=dir/(std::to_string(j)+".cnf");std::ofstream f(path);if(!reduce(p)){f<<"p cnf 0 1\n0\n";continue;}Clauses c(p);c.output(f);
 }
}
