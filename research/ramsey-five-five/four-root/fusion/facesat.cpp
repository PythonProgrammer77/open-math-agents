// Local order-22 neighborhoods of a regular degree-22 order-43 coloring with a codegree-six edge.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <functional>
#include <fstream>
#include <iostream>
#include <vector>
#include <string>
#include <map>
extern "C" {
void* ccadical_init();void ccadical_add(void*,int);int ccadical_set_option(void*,const char*,int);
void ccadical_assume(void*,int);int ccadical_solve(void*);void ccadical_release(void*);
void ccadical_limit(void*,const char*,int);int ccadical_val(void*,int);void ccadical_freeze(void*,int);
}
struct Solver {
 void* s=ccadical_init();int vars=0;std::vector<std::vector<int>> clauses;
 Solver(){ccadical_set_option(s,"quiet",1);}
 ~Solver(){ccadical_release(s);}
 void add(std::vector<int> list){for(int l:list)ccadical_add(s,l);ccadical_add(s,0);clauses.push_back(std::move(list));}
 int fresh(){return ++vars;}
 int both(int a,int b){int x=fresh();add({-x,a});add({-x,b});add({x,-a,-b});return x;}
 std::vector<int> cardinal(const std::vector<int>& bits,int max){
  // Exactly track whether each nonzero threshold is met, up to max.
  std::vector<int> prev;
  for(int b:bits){std::vector<int> cur;
   for(int j=1;j<=std::min(max,int(prev.size()+1));j++){
    int x=fresh();cur.push_back(x);
    if(j<=int(prev.size()))add({-prev[j-1],x});
    if(j==1)add({-b,x});else add({-prev[j-2],-b,x});
    std::vector<int> c1{-x,b};if(j<=int(prev.size()))c1.push_back(prev[j-1]);add(c1);
    if(j>1){std::vector<int> c2{-x,prev[j-2]};if(j<=int(prev.size()))c2.push_back(prev[j-1]);add(c2);}
   }
   prev=std::move(cur);
  }
  return prev;
 }
 void fix(const std::vector<int>& wires,int lo,int hi){if(lo)add({wires.at(lo-1)});if(hi<int(wires.size()))add({-wires.at(hi)});}
 void emit(const std::string& path,const std::vector<int>& ass){std::ofstream out(path);out<<"p cnf "<<vars<<' '<<clauses.size()+ass.size()<<'\n';for(auto&c:clauses){for(int x:c)out<<x<<' ';out<<"0\n";}for(int l:ass)out<<l<<" 0\n";}
};
using A15=std::array<int,15>;
int pop(int n){return std::popcount(unsigned(n));}
struct Face{
 Solver S;int h,eF,nJ,nK,nBoth;A15 F;std::array<int,6>C{};
 std::array<std::array<int,15>,6>x;
 std::vector<int> volume;
 std::array<std::vector<int>,2> lhs;
 Face(A15 F_,int h_,int nJ_,int nK_,int nBoth_):h(h_),nJ(nJ_),nK(nK_),nBoth(nBoth_),F(F_){
  // In C, J=0 and K=1. J,2,3 form one independent part; K,4,5 form the other.
  int part[6]={0,1,0,0,1,1};
  for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(part[i]!=part[j]&&!(h==8&&((i==2&&j==4)||(i==4&&j==2))))C[i]|=1<<j;
  eF=0;for(auto a:F)eF+=pop(a);eF/=2;
  std::vector<int> all,overlap;
  for(int i=0;i<6;i++)for(int j=0;j<15;j++){x[i][j]=S.fresh();all.push_back(x[i][j]);}
  // The outer root l is red to all C and blue to all F. Checking N(i)=[l,C,F] for (4,5).
  auto value=[&](int a,int b)->int{
   if(a>b)std::swap(a,b);
   if(a==0)return b<=6?-1:-2;
   if(b<=6)return C[a-1]>>(b-1)&1?-1:-2;
   if(a>=7)return F[a-7]>>(b-7)&1?-1:-2;
   return x[a-1][b-7];
  };
  std::vector<int> chosen;
  for(int k:{4,5}){
   std::function<void(int)> select=[&](int start){
    if(int(chosen.size())==k){std::vector<int> lits;
     for(int i=0;i<k;i++)for(int j=0;j<i;j++){int v=value(chosen[i],chosen[j]);
      if((k==4&&v==-2)||(k==5&&v==-1))return;if(v>0)lits.push_back(k==4?-v:v);}
     S.add(lits);return;
    }
    for(int v=start;v<=22-(k-int(chosen.size()));v++){chosen.push_back(v);select(v+1);chosen.pop_back();}
   };select(0);
  }
  for(int i=0;i<6;i++){
   std::vector<int> row(x[i].begin(),x[i].end());
   int lo=i==0?nJ:i==1?nK:7-pop(C[i]);
   int hi=i==0?nJ:i==1?nK:8;
   S.fix(S.cardinal(row,hi+1),lo,hi);
  }
  for(int j=0;j<15;j++)overlap.push_back(S.both(x[0][j],x[1][j]));
  S.fix(S.cardinal(overlap,nBoth+1),nBoth,nBoth);
  volume=S.cardinal(all,49);
  S.fix(volume,101-6-h-eF,114-6-h-eF);
  for(int j=0;j<2;j++){
   // h_ij = 1 + (red degree of the opposite central tip in C, excluding j)
   //         + common Face neighbors of J,K + edges within Y_j and attachments to other C-neighbors of j.
   // In C=K3,3(-e) either marked tip has three red neighbors, one is the other marked tip.
   std::vector<int> terms;
   for(int p=0;p<15;p++)for(int q=0;q<p;q++)if(F[p]>>q&1)terms.push_back(S.both(x[j][p],x[j][q]));
   for(int k=2;k<6;k++)if(C[j]>>k&1)for(int p=0;p<15;p++)terms.push_back(S.both(x[j][p],x[k][p]));
   lhs[j]=S.cardinal(terms,23);
  }
  for(int b:volume)ccadical_freeze(S.s,b);for(auto& row:lhs)for(int k:row)ccadical_freeze(S.s,k);
 }
 int run(int volume_min,int hJ,int hK,int conflicts,const std::string& save){
  std::vector<int> assume;
  if(volume_min>0)assume.push_back(volume.at(volume_min-1));
  for(int j=0;j<2;j++){int mx=j?hK:hJ;if(mx>0){int constant=1+2+nBoth;
   assume.push_back(-lhs[j].at(mx-constant));
  }}
  if(!save.empty())S.emit(save,assume);
  ccadical_limit(S.s,"conflicts",conflicts);
  for(int l:assume)ccadical_assume(S.s,l);
  return ccadical_solve(S.s);
 }
};
int main(int argc,char** argv){
 if(argc!=12&&argc!=13)return 2;
 std::ifstream catalog(argv[1]);int lo=std::stoi(argv[2]),hi=std::stoi(argv[3]),h=std::stoi(argv[4]);
 int nJ=std::stoi(argv[5]),nK=std::stoi(argv[6]),nB=std::stoi(argv[7]);
 int vol=std::stoi(argv[8]),hJ=std::stoi(argv[9]),hK=std::stoi(argv[10]),conf=std::stoi(argv[11]);
 std::string str;int idx=0;while(catalog>>str){if(++idx<lo||idx>hi)continue;
  A15 g{};int bit=0;for(int j=0;j<15;j++)for(int i=0;i<j;i++,bit++)if((str[1+bit/6]-63)>>(5-bit%6)&1){g[i]|=1<<j;g[j]|=1<<i;}
  Face f(g,h,nJ,nK,nB);int ans=f.run(vol,hJ,hK,conf,argc==13?argv[12]:"");
  std::cout<<idx<<' '<<h<<' '<<nJ<<' '<<nK<<' '<<nB<<' '<<vol<<' '<<hJ<<' '<<hK<<' '<<ans;
  if(ans==10){for(auto& row:f.x){int m=0;for(int j=0;j<15;j++)if(ccadical_val(f.S.s,row[j])>0)m|=1<<j;std::cout<<' '<<m;}}
  std::cout<<'\n'<<std::flush;
 }
}
