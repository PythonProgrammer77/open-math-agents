#include <algorithm>
#include <cassert>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
int main(int argc,char**argv) {
  constexpr int side=601;
  vector<int> data(side*side);
  ifstream src(argv[1],ios::binary);
  src.read(reinterpret_cast<char*>(data.data()),data.size()*sizeof(int));
  assert(src.gcount()==data.size()*sizeof(int));
  auto p=[&](int a,int b){return data[a*side+b];};
  for(int K:{16,32,64,100,128,256,400,600}) {
    vector<int> holes;
    for(int i=1;i<=K;++i) {
      bool seen=false;
      for(int j=1;j<=K;++j)seen|=p(i,j)==1;
      if(!seen)holes.push_back(i);
    }
    if(holes.empty()) {cout<<K<<" all matched\n";continue;}
    int size=holes.size(), maxval=*max_element(data.begin(),data.end());
    vector<vector<int>> inverse(K+1,vector<int>(maxval+2,-1));
    for(int i=1;i<=K;++i)for(int b=0;b<size;++b)inverse[i][p(i,holes[b])]=b;
    vector<int> ways(size*size),cheapest(size*size,maxval+1);
    int used=0,most=0;
    long long total=0;
    for(int i=1;i<K;++i)for(int j=1;j<K;++j) {
      int hits=0;
      for(int a=0;a<size;++a) {
        if(holes[a]<=i)continue;
        int wanted=1+p(i,j)-p(holes[a],j);
        if(wanted<2)continue;
        int b=inverse[i][wanted];
        if(b<0 || holes[b]<=j)continue;
        int edge=a*size+b;
        ++ways[edge];
        cheapest[edge]=min(cheapest[edge],p(i,j));
        ++hits;
      }
      used+=(hits>0); total+=hits;most=max(most,hits);
    }
    assert(*min_element(ways.begin(),ways.end())>0);
    int hard=*max_element(cheapest.begin(),cheapest.end());
    int pos=find(cheapest.begin(),cheapest.end(),hard)-cheapest.begin();
    cout<<"K "<<K<<" holes "<<size<<" first "<<holes[0]<<" ordered_pairs "<<size*size
     <<" witnesses "<<total<<" unique_witness_pairs "<<count(ways.begin(),ways.end(),1)
     <<" donating_cells "<<used<<" maximum_cell_coverage "<<most
     <<" necessary_height "<<hard<<" hard_pair "<<holes[pos/size]<<","<<holes[pos%size]
     <<" first_row_necessary_height "<<*max_element(cheapest.begin(),cheapest.begin()+size)<<"\n";
  }
}
