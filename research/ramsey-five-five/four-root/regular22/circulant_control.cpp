#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using Mask=uint64_t;
constexpr unsigned N=43;
constexpr Mask all=(Mask(1)<<N)-1;
unsigned weight(Mask x){return __builtin_popcountll(x);}
unsigned pop(Mask& x){unsigned i=__builtin_ctzll(x);x&=x-1;return i;}
Mask shifted(Mask x,unsigned i){return ((x<<i)|(x>>(N-i)))&all;}
struct Count{unsigned tri=0,quad=0,pent=0,book=0,triple=0;};
Count inspect(const std::array<Mask,N>&g){
 Count c;Mask a=g[0];
 while(a){unsigned i=pop(a);c.book=std::max(c.book,weight(g[0]&g[i]));Mask b=a&g[i];
   while(b){unsigned j=pop(b);c.tri++;Mask common=g[0]&g[i]&g[j];c.triple=std::max(c.triple,weight(common));Mask w=b&common;
    while(w){unsigned k=pop(w);c.quad++;c.pent+=weight(w&g[k]);}
   }
 }
 return c;
}
int main(){
 std::array<long,6> stage{};std::array<unsigned,4> best;best.fill(1000000);std::array<int,4> choice{};best.fill(1000000000);std::map<unsigned,long> triple_hist;
 for(int m=0;m<1<<21;++m){
  if(__builtin_popcount(unsigned(m))!=11)continue;
  ++stage[0];Mask red=0;
  for(unsigned i=1;i<=21;++i)if(m>>(i-1)&1)red|=(Mask(1)<<i)|(Mask(1)<<(43-i));
  Mask blue=all^red^1;std::array<Mask,N> R{},B{};
  bool ok=true;
  for(unsigned i=0;i<N;++i){R[i]=shifted(red,i);B[i]=shifted(blue,i);}
  for(unsigned i=1;i<=21;++i)if((red>>i&1) && weight(red&R[i])>12){ok=false;break;}
  if(!ok)continue;
  ++stage[1];
  for(unsigned i=1;i<=21;++i)if((blue>>i&1) && weight(blue&B[i])>13){ok=false;break;}
  if(!ok)continue;
  ++stage[2];auto r=inspect(R),b=inspect(B);
  if(r.tri+b.tri != 201) return 1;
  if(r.tri<101 || r.tri>114)continue;
  ++stage[3];
  ++triple_hist[std::max(r.triple,b.triple)];
  if(r.triple<=4 && b.triple<=4)++stage[4];
  if(!r.pent||!b.pent)++stage[5];
  for(int idx=0;idx<4;idx++){unsigned score=idx==0?r.pent+b.pent:idx==1?100000*std::max(r.triple,b.triple)+r.pent+b.pent:idx==2?100000*r.pent+b.pent:100000*b.pent+r.pent;
   if(score<best[idx]){best[idx]=score;choice[idx]=m;}
  }
 }
 std::cout<<"stages";for(auto x:stage)std::cout<<" "<<x;std::cout<<"\n";
 for(auto [t,v]:triple_hist)std::cout<<"max triple book "<<t<<" count "<<v<<"\n";
 for(int idx=0;idx<4;idx++){
  int m=choice[idx];Mask red=0;std::cout<<"objective "<<idx<<" at";
  for(int i=1;i<=21;i++)if(m>>(i-1)&1){std::cout<<" "<<i;red|=(Mask(1)<<i)|(Mask(1)<<(43-i));}
  std::array<Mask,N> R{},B{};for(unsigned i=0;i<N;i++){R[i]=shifted(red,i);B[i]=shifted(all^red^1,i);}
  auto r=inspect(R),b=inspect(B);
  std::cout<<" red "<<r.tri<<" "<<r.quad<<" "<<r.pent<<" "<<r.book<<" "<<r.triple<<" blue "<<b.tri<<" "<<b.quad<<" "<<b.pent<<" "<<b.book<<" "<<b.triple<<"\n";
 }
}
