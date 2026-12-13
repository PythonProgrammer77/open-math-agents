// Joint scan of shared triple-cell blocks, their private donor costs, and all
// visible regular-degree budgets of the secondary monochromatic four-cliques.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using I4=std::array<int,4>;using I6=std::array<int,6>;using Word=std::uint32_t;using Bits=std::array<std::uint64_t,13>;using Z=std::int64_t;
constexpr Z DEN=5354228880LL,TARGET=(3*DEN+66)/67;constexpr int PAIR[6][2]={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
struct Sig{int mask,costa,costb;Z score;};struct Item{Sig signature;Bits cover{};};struct Block{int p;std::vector<Item> choices;};using Table=std::map<std::array<int,3>,std::vector<Sig>>;
Table read(const char* path){std::map<std::array<int,3>,std::map<int,std::vector<Sig>>> source;std::ifstream f(path);int n,a,b,m,h,ca,cb;
 while(f>>n>>a>>b>>m>>h>>ca>>cb)source[{n,a,b}][m].push_back({m,ca,cb,(2*n-19)*(DEN/h)});
 Table res;for(const auto&[key,lists]:source)for(const auto&[m,data]:lists){for(int i=0;i<int(data.size());++i){auto& x=data[i];bool dominated=false;for(int j=0;j<int(data.size());++j)if(j!=i){auto& y=data[j];if(y.costa<=x.costa&&y.costb<=x.costb&&y.score>=x.score&&(y.costa!=x.costa||y.costb!=x.costb||y.score!=x.score||j<i)){dominated=true;break;}}if(!dominated)res[key].push_back(x);}}return res;}
struct Test{const int d;I4 t;I6 c,masks{};int n=4,words=0;std::array<std::vector<int>,4> groups;std::array<Block,6> blocks;std::array<Bits,7> cover_possible{};Bits required{};std::array<Z,7> score_best{};std::array<I4,7> mincost{};std::uint64_t limit,nodes=0,leaves=0;bool timeout=false;
 Test(int degree,I4 counts,I6 pairs,Table const&table,std::uint64_t maxnodes):d(degree),t(counts),c(pairs),limit(maxnodes){
  for(int i=0;i<4;++i)for(int j=1;j<t[i];++j)groups[i].push_back(n++);
  std::vector<int> fives;for(int mask=0;mask<(1<<(n-4));++mask)if(std::popcount(unsigned(mask))==5)fives.push_back(mask<<4);
  words=(fives.size()+63)/64;for(int h=0;h<int(fives.size());++h)required[h/64]|=std::uint64_t{1}<<(h%64);
  for(int p=0;p<6;++p){int i=PAIR[p][0],j=PAIR[p][1];auto& b=blocks[p];b.p=p;std::vector<int> cut;
   for(int f:fives){int pos=0,m=0;for(int u:groups[i])for(int v:groups[j]){if((f>>u&1)&&(f>>v&1))m|=1<<pos;++pos;}cut.push_back(m);}
   for(auto s:table.at({c[5-p],t[i],t[j]})){Item q{s,{}};for(int h=0;h<int(cut.size());++h)if(cut[h]&s.mask)q.cover[h/64]|=std::uint64_t{1}<<(h%64);b.choices.push_back(q);}
   std::sort(b.choices.begin(),b.choices.end(),[](auto& x,auto& y){return x.signature.score>y.signature.score;});
  }
  Z ceiling=0;for(auto& b:blocks)ceiling+=b.choices.front().signature.score;
  for(auto&b:blocks){auto best=b.choices.front().signature.score;std::erase_if(b.choices,[&](auto&v){return v.signature.score+ceiling-best<TARGET;});}
  std::sort(blocks.begin(),blocks.end(),[](auto&a,auto&b){return a.choices.size()<b.choices.size();});
  for(int k=5;k>=0;--k){auto& b=blocks[k];score_best[k]=score_best[k+1]+(b.choices.empty()?-DEN*100:b.choices.front().signature.score);cover_possible[k]=cover_possible[k+1];mincost[k]=mincost[k+1];int ca=100,cb=100;for(auto&v:b.choices){ca=std::min(ca,v.signature.costa);cb=std::min(cb,v.signature.costb);for(int h=0;h<words;++h)cover_possible[k][h]|=v.cover[h];}mincost[k][PAIR[b.p][0]]+=ca;mincost[k][PAIR[b.p][1]]+=cb;}
 }
 bool secondary() const{std::array<Word,16>a{},b{};auto put=[&](int i,int j){a[i]|=1u<<j;a[j]|=1u<<i;};
  for(int i=0;i<4;++i)for(int j=0;j<i;++j)put(i,j);for(int i=0;i<4;++i)for(int u:groups[i])for(int j=0;j<4;++j)if(i!=j)put(u,j);
  for(int p=0;p<6;++p){int k=0;for(int u:groups[PAIR[p][0]])for(int v:groups[PAIR[p][1]])if(masks[p]>>(k++)&1)put(u,v);}
  const Word full=(1u<<n)-1;for(int i=0;i<n;++i)b[i]=full^a[i]^(1u<<i);
  for(int q=0;q<2;++q){auto& col=q?b:a;auto& opp=q?a:b;int cap=4*(q?d:42-d)-66;
   for(int i=0;i<n;++i)for(Word js=col[i]&((1u<<i)-1);js;js&=js-1){int j=std::countr_zero(js);Word common=col[i]&col[j]&((1u<<j)-1);
    for(Word ks=common;ks;ks&=ks-1){int k=std::countr_zero(ks);for(Word ls=common&col[k]&((1u<<k)-1);ls;ls&=ls-1){int l=std::countr_zero(ls);Word quad=(1u<<i)|(1u<<j)|(1u<<k)|(1u<<l);int sum=0;for(Word v=full^quad;v;v&=v-1)sum+=std::max(0,std::popcount(opp[std::countr_zero(v)]&quad)-2);if(sum>cap)return false;}}}
  }return true;}
 bool search(int k,Bits const& covered,I4 const& used,Z score){if(score+score_best[k]<TARGET)return false;for(int i=0;i<4;++i)if(used[i]+mincost[k][i]>(t[i]==4?4*d-72:0))return false;for(int h=0;h<words;++h)if((covered[h]|cover_possible[k][h])!=required[h])return false;
  if(++nodes>limit){timeout=true;return false;}if(k==6){++leaves;return secondary();}
  auto&b=blocks[k];int i=PAIR[b.p][0],j=PAIR[b.p][1];for(auto&v:b.choices){if(v.signature.score+score+score_best[k+1]<TARGET)break;I4 next=used;next[i]+=v.signature.costa;next[j]+=v.signature.costb;Bits nc=covered;for(int h=0;h<words;++h)nc[h]|=v.cover[h];masks[b.p]=v.signature.mask;if(search(k+1,nc,next,score+v.signature.score))return true;if(timeout)return false;}return false;
 }
};
int main(int argc,char**argv){if(argc!=5)return 2;Table tab=read(argv[1]);std::ifstream f(argv[2]);std::string l;std::getline(f,l);int id=0;unsigned long lim=std::stoul(argv[3]);int only=std::stoi(argv[4]);while(std::getline(f,l)){++id;std::istringstream s(l);int d;I4 t;I6 c;s>>d;for(auto& v:t)s>>v;for(auto& v:c)s>>v;if(only&&d!=only)continue;Test test(d,t,c,tab,lim);bool good=test.search(0,Bits{},I4{},0);std::cout<<id<<' '<<d<<' '<<(good?"OPEN":test.timeout?"UNKNOWN":"EXCLUDED")<<' '<<test.nodes<<' '<<test.leaves;for(int m:test.masks)std::cout<<' '<<m;std::cout<<'\n';}return 0;}
