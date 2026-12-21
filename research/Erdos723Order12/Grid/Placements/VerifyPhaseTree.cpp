#include <array>
#include <algorithm>
#include <iostream>
#include <map>
#include <vector>
#include <tuple>
#include <cstdint>
struct Word {
 std::array<int,12> a{};
 int masks[3]={};
};
std::vector<Word> words;
std::vector<std::vector<uint64_t>> neighbors;
std::map<std::pair<int,int>,long long> hist;
int upto=5;
void tree(std::vector<uint64_t> pool,int level,int ties){
 int n=0;
 for(auto w:pool)n+=__builtin_popcountll(w);
 hist[{level,n}]++;
 if(level==upto)return;
 for(int b=0;b<int(pool.size());++b){
  auto w=pool[b];
  while(w){int q=__builtin_ctzll(w),i=64*b+q;w&=w-1;
   const auto& a=words[i].a;
   bool ok=true;int rest=ties;
   for(int j=1;j<11;++j)if(ties>>j&1){
    if(a[j]>a[j+1]){ok=false;break;}
    if(a[j]<a[j+1])rest^=1<<j;
   }
   if(!ok)continue;
   auto next=pool;for(int k=0;k<int(next.size());++k)next[k]&=neighbors[i][k];
   tree(next,level+1,rest);
  }
 }
}
int main(int argc,char**argv){
 if(argc==2)upto=std::stoi(argv[1]);
 std::array<int,12>a={0,0,0,0,1,1,1,1,2,2,2,2};
 do{
  Word w;w.a=a;for(int i=0;i<12;++i)w.masks[a[i]]|=1<<i;words.push_back(w);
 }while(std::next_permutation(a.begin()+1,a.end()));
 int n=words.size(),k=(n+63)/64;neighbors.assign(n,std::vector<uint64_t>(k));
 for(int i=0;i<n;++i)for(int j=0;j<i;++j){
  auto& x=words[i];auto& y=words[j];
  int equal=0,plus=0;
  for(int m=0;m<3;++m){equal|=x.masks[m]&y.masks[m];plus|=x.masks[(m+1)%3]&y.masks[m];}
  if(__builtin_popcount(equal)==4&&__builtin_popcount(plus)==4){
   neighbors[i][j/64]|=1ULL<<(j%64);neighbors[j][i/64]|=1ULL<<(i%64);
  }
 }
 int ties=0;for(int j=1;j<11;++j)if(words[0].a[j]==words[0].a[j+1])ties|=1<<j;
 tree(neighbors[0],2,ties);
 std::map<int,long long> sums;
 for(auto [k,v]:hist)sums[k.first]+=v;
 for(auto [k,v]:sums)std::cout<<"ordered canonical profiles "<<k<<" "<<v<<"\n";
 for(auto [key,v]:hist)if(key.first==upto)std::cout<<key.second<<":"<<v<<" ";
 std::cout<<"\n";
}
