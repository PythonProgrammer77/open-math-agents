#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <tuple>
#include <vector>
using namespace std;
using I4=array<int,4>;using I6=array<int,6>;using Bits=array<uint64_t,13>;
const array<pair<int,int>,6> pairs={{{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}}};
constexpr long long den=5354228880LL;
struct Raw{int m;long long score;};
struct Item{int m;long long score;Bits cover{};};
struct Block{int id;vector<Item> rows;long long maxscore;};
map<tuple<int,int,int>,vector<Raw>> role_patterns;
struct Survey{
  vector<Block> blocks;int used;Bits all{};array<Bits,7> possible{};long long top[7]{};
  uint64_t visited=0,limit,admissible=0,scored=0;long long best=-100000000000LL;
  I6 chosen{},witness{};bool countall,capped=false;
  Survey(const I4& t,const I6& c,uint64_t bound,bool exact):limit(bound),countall(exact){
    vector<vector<int>> groups(4);int n=0;
    for(int i=0;i<4;i++)for(int j=1;j<t[i];j++)groups[i].push_back(n++);
    vector<int> sets;for(int k=0;k<(1<<n);k++)if(popcount(unsigned(k))==5)sets.push_back(k);
    used=(sets.size()+63)/64;
    for(int h=0;h<(int)sets.size();h++)all[h/64]|=1ULL<<(h%64);
    for(int p=0;p<6;p++){
      auto [i,j]=pairs[p];auto [k,l]=pairs[5-p];
      if(i==k||i==l||j==k||j==l)abort();
      vector<unsigned> requests;
      for(auto set:sets){unsigned mask=0;int index=0;
        for(int u:groups[i])for(int v:groups[j]){if((set&(1<<u))&&(set&(1<<v)))mask|=1<<index;index++;}
        requests.push_back(mask);
      }
      const auto& opts=role_patterns.at({c[5-p],t[i],t[j]});Block b{p,{},-100000000000LL};
      for(auto o:opts){
        Item x{o.m,o.score,{}};
        for(int h=0;h<(int)sets.size();h++)if(o.m&requests[h])x.cover[h/64]|=1ULL<<(h%64);
        b.maxscore=max(b.maxscore,o.score);b.rows.push_back(x);
      }
      sort(b.rows.begin(),b.rows.end(),[&](const Item& x,const Item& y){if(x.score!=y.score)return x.score>y.score;return popcount(unsigned(x.m))>popcount(unsigned(y.m));});
      blocks.push_back(move(b));
    }
    sort(blocks.begin(),blocks.end(),[](const auto& a,const auto& b){return a.rows.size()<b.rows.size();});
    for(int i=5;i>=0;i--){
      top[i]=top[i+1]+blocks[i].maxscore;
      possible[i]=possible[i+1];for(const auto& z:blocks[i].rows)for(int w=0;w<used;w++)possible[i][w]|=z.cover[w];
    }
  }
  void search(int i,const Bits& got,long long score){
    if(capped||(!countall&&scored))return;
    if(visited++>=limit){capped=true;return;}
    if(!countall&&(score+top[i])*2881LL<129LL*den)return;
    for(int j=0;j<used;j++)if((got[j]|possible[i][j])!=all[j])return;
    if(i==6){
      admissible++;if(score>best){best=score;witness=chosen;}
      if(score*2881LL>=129LL*den)scored++;return;
    }
    auto& block=blocks[i];
    for(const auto& candidate:block.rows){
      if(capped||(!countall&&scored))return;
      Bits next=got;for(int j=0;j<used;j++)next[j]|=candidate.cover[j];
      chosen[block.id]=candidate.m;search(i+1,next,score+candidate.score);
    }
  }
};
int main(int argc,char** argv){
  if(argc!=5)return 2;ifstream tab(argv[1]);int n,a,b,m,lo,hi;
  while(tab>>n>>a>>b>>m>>lo>>hi){
    int h=n>=10?lo:hi;if(den%h)abort();
    role_patterns[{n,a,b}].push_back({m,(2LL*n-19LL)*(den/h)});
  }
  ifstream records(argv[2]);string line;int id=0;
  while(getline(records,line)){if(line.empty()||!isdigit(line[0]))continue;
    istringstream s(line);int d;I4 t;I6 c;s>>d;for(int& x:t)s>>x;for(int& x:c)s>>x;
    Survey run(t,c,stoull(argv[3]),atoi(argv[4]));run.search(0,{},0);
    cout<<++id<<' '<<d<<' '<<(run.scored?"FEASIBLE":run.capped?"BUDGET":"EXCLUDED")<<' '<<run.visited<<' '<<run.admissible<<' '<<run.scored<<' '<<run.best;
    for(int x:run.witness)cout<<' '<<x; cout<<'\n';
  }
}
