#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
struct Gaps {
  vector<int> next;
  int direction;
  Gaps(int size,int direction): next(size),direction(direction) {iota(next.begin(),next.end(),0);}
  int find(int x){
    int root=x;
    while(next[root]!=root)root=next[root];
    while(x!=root){int y=next[x];next[x]=root;x=y;}
    return root;
  }
  void erase(int x){next[x]=find(x+direction);}
};
int main(int argc,char** argv){
  if(argc!=4)return 1;
  int a=stoi(argv[1]),d=stoi(argv[2]),n=stoi(argv[3]);
  int B=max(a,2*n+5)+5;Gaps above(B,1),below(B,-1),positive(B,1),negative(B,1);
  above.erase(a);if(a)below.erase(a);
  if(d>0&&d<B-1)positive.erase(d);
  if(d<0&&-d<B-1)negative.erase(-d);
  unsigned long long S=0,Q=0,U=0;int x=a,R=a,records=0,last=0,maxDefect=0;
  for(int i=2;i<=n;i++){
    int h=negative.find(1);while(h<x){
      int v=below.find(x-h);
      if(v<1){h=x;break;}
      int k=negative.find(x-v);
      if(k==x-v){h=k;break;}
      h=k;
    }
    int y;
    if(h<x){y=x-h;negative.erase(h);}
    else {
      h=positive.find(1);
      for(;;){
        int v=above.find(x+h);int k=positive.find(v-x);
        if(k==v-x){h=k;break;}
        h=k;
      }
      y=x+h;positive.erase(h);++U;S+=x;Q+=h;
      if(x==R){++records;last=i;cout<<"record_ascent "<<i<<" "<<x<<" "<<h<<'\n';}
      maxDefect=max(maxDefect,int(2*U)-i+1);
    }
    assert(above.find(y)==y && below.find(y)==y && y>0 && y<B-1);
    above.erase(y);below.erase(y);R=max(R,y);x=y;
    if(i==n||i==100000||i%1000000==0)cout<<"terms "<<i<<" ascents "<<U<<" source_sum "<<S<<" upward_sum "<<Q
      <<" x "<<x<<" mex_position "<<above.find(1)<<" mex_positive "<<positive.find(1)<<" maximum "<<R
      <<" count_record_ascents "<<records<<" last "<<last<<" largest_count_surplus "<<maxDefect<<endl;
  }
}
