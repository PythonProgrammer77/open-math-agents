// Exhaustive catalog-backed secondary K4 degree test for the full regular census.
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
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using Mask=std::uint32_t;using Int=std::int64_t;using T4=std::array<int,4>;
constexpr Int DEN=5354228880LL, THRESH=(3*DEN+66)/67;
constexpr Int NO_MODEL=std::numeric_limits<Int>::min()/3;
constexpr int P[6][2]={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
struct Option{Int score;int x,y;};
using Source=std::map<std::array<int,3>,std::vector<Option>>;
int excess(const std::array<Mask,13>& a,Mask u,Mask v,Mask priv){if(std::popcount(u)!=3)return 0;int z=0;
 for(Mask q=v;q;q&=q-1)z+=std::max(0,std::popcount(a[std::countr_zero(q)]&u)-1);
 for(Mask q=priv;q;q&=q-1)z+=(a[std::countr_zero(q)]&u)==u;return z;}
Source read(const std::string& dir){std::map<std::array<int,3>,std::set<std::array<int,3>>> raw;const std::array<int,8> expected{32,71,179,290,313,105,12,1};
 for(int n=6;n<=13;++n){std::ifstream f(dir+"/r35_"+std::to_string(n)+".g6");if(!f)throw std::runtime_error("missing catalog");std::string w;int rows=0;
  while(std::getline(f,w)){if(w.at(0)-63!=n)throw std::runtime_error("invalid order");std::array<Mask,13>a{};int h=0;
   for(int j=0,k=0;j<n;++j)for(int i=0;i<j;++i,++k)if((w.at(1+k/6)-63)>>(5-k%6)&1){++h;a[i]|=1u<<j;a[j]|=1u<<i;}
   for(int i=0;i<n;++i)for(Mask b=a[i];b;b&=b-1){int j=std::countr_zero(b);Mask u=a[i]^(1u<<j),v=a[j]^(1u<<i);if(u&v)throw std::runtime_error("red triangle");Mask priv=((1u<<n)-1)&~(u|v|(1u<<i)|(1u<<j));raw[{n,std::popcount(u)+1,std::popcount(v)+1}].insert({h,excess(a,u,v,priv),excess(a,v,u,priv)});}
   ++rows;
  }if(rows!=expected[n-6])throw std::runtime_error("incomplete catalog");
 }
 Source result;for(auto const&[key,opts]:raw){std::vector<Option> pool;for(auto p:opts){if(DEN%p[0])throw std::runtime_error("bad denominator");pool.push_back({(2*key[0]-19)*(DEN/p[0]),p[1],p[2]});}
  auto& dest=result[key];for(auto x:pool){bool dominated=false;for(auto y:pool)if(y.score>=x.score&&y.x<=x.x&&y.y<=x.y&&(y.score>x.score||y.x<x.x||y.y<x.y)){dominated=true;break;}if(!dominated)dest.push_back(x);}std::sort(dest.begin(),dest.end(),[](Option x,Option y){return x.score>y.score;});}
 return result;}
struct Block{int i,j;const std::vector<Option>* opt;};
struct Test{std::array<Block,6> b;std::array<Int,7> top{};std::unordered_map<int,Int> memo[6];
 Int best(int step,T4 cap){if(step==6)return 0;int key=0;for(int t:cap)key=key*17+t;auto it=memo[step].find(key);if(it!=memo[step].end())return it->second;
  const auto& block=b[step];Int ret=NO_MODEL;
  for(const auto& v:*block.opt){if(v.score+top[step+1]<=ret)break;if(cap[block.i]<v.x||cap[block.j]<v.y)continue;T4 rem=cap;rem[block.i]-=v.x;rem[block.j]-=v.y;Int child=best(step+1,rem);if(child!=NO_MODEL)ret=std::max(ret,v.score+child);}
  memo[step][key]=ret;return ret;}
 Int test(Source const& source,const T4& t,const std::array<int,6>& c,int d){T4 cap{};for(int i=0;i<4;++i)if(t[i]==4)cap[i]=4*d-72;
  for(int p=0;p<6;++p){int i=P[p][0],j=P[p][1];b[p]={i,j,&source.at({c[5-p],t[i],t[j]})};}
  std::sort(b.begin(),b.end(),[](const auto& x,const auto& y){return x.opt->size()<y.opt->size();});for(int i=5;i>=0;--i)top[i]=top[i+1]+b[i].opt->front().score;return best(0,cap);}
};
int main(int argc,char**argv){if(argc!=3)return 2;auto source=read(argv[1]);std::ifstream in(argv[2]);std::string l;std::getline(in,l);int rank=0,excluded[2]{};std::cout<<"id\tdegree\tbest_numerator\tdenominator\tstatus\n";
 while(std::getline(in,l)){std::istringstream s(l);int d;T4 t;std::array<int,6> c;if(!(s>>d))return 3;for(auto& x:t)s>>x;for(auto& x:c)s>>x;Int best=Test{}.test(source,t,c,d);bool cut=best<THRESH;++rank;if(cut)++excluded[d==22];std::cout<<rank<<'\t'<<d<<'\t'<<(best==NO_MODEL?std::string("NONE"):std::to_string(best))<<'\t'<<DEN<<'\t'<<(cut?"EXCLUDED":"OPEN")<<'\n';}
 std::cerr<<rank<<" population rows; excluded degree 20: "<<excluded[0]<<", degree 22: "<<excluded[1]<<'\n';return rank==13867?0:4;}
