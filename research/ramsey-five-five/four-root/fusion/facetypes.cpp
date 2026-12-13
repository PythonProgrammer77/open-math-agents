// Enumerate all ten block counts on a specified directed 15-vertex face.
#define main earlier_face_driver
#include "face15.cpp"
#undef main
int main(int argc,char**argv){
 if(argc!=5)return 1;int a=std::stoi(argv[2]),b=std::stoi(argv[3]),c=std::stoi(argv[4]);
 std::ifstream input(argv[1]);int gid=0;std::string word;
 std::map<std::array<int,10>,std::array<int,4>> result;
 long long counted=0;
 while(input>>word){
  gid++;constexpr int n=15;std::array<int,n>A{};int offset=0;
  for(int j=0;j<n;j++)for(int i=0;i<j;i++,offset++)if(((word[1+offset/6]-63)>>(5-offset%6))&1){A[i]|=1<<j;A[j]|=1<<i;}
  std::array<int,1<<n> clique{},edges{};
  std::vector<int> left,right;
  for(int s=1;s<1<<n;s++){
   int i=std::countr_zero(unsigned(s)),u=s&(s-1);
   clique[s]=std::max(clique[u],1+clique[u&A[i]]);edges[s]=edges[u]+pc(u&A[i]);
   if(clique[s]<=2){if(pc(s)==a)left.push_back(s);if(pc(s)==b)right.push_back(s);}
  }
  for(int s:left)for(int t:right){
   if(pc(s&t)!=c||clique[s&t]>1)continue;
   std::array<int,4> masks{32767^(s|t),s&~t,t&~s,s&t};
   std::array<int,10> counts;int j=0;
   for(int u=0;u<4;u++)for(int v=u;v<4;v++)counts[j++]=u==v?edges[masks[u]]:edges[masks[u]|masks[v]]-edges[masks[u]]-edges[masks[v]];
   auto [it,ins]=result.emplace(counts,std::array<int,4>{gid,s,t,0});it->second[3]++;counted++;
  }
 }
 assert(gid==640);
 for(const auto&[counts,m]:result){for(int v:counts)std::cout<<v<<' ';for(unsigned i=0;i<4;i++)std::cout<<m[i]<<(i==3?'\n':' ');}
 std::cerr<<"types "<<result.size()<<" from "<<counted<<" labelled subsets\n";
}
