#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using W=uint64_t;
int main(int argc,char **argv){
 if(argc!=3)return 2;
 const int limit=stoi(argv[1]),stride=(limit+96)/64;
 ifstream expected(argv[2],ios::binary);
 vector<W> old((size_t)(limit+3)*stride),next(old.size()),axis(stride);
 old[0]=1;
 for(int t=0;t<=limit;t++){
  int length=t/64+1;
  if(!expected.read((char*)axis.data(),length*8))return 2;
  for(int k=0;k<length;k++){
   W v=old[k]^(t%2?~W(0):0);
   if(k==t/64 && t%64<63)v&=(W(1)<<(t%64+1))-1;
   if(v!=axis[k]){cout<<"first recurrence disagreement at t "<<t<<" x "<<64*k+__builtin_ctzll(v^axis[k])<<endl;return 1;}
  }
  if(t%2048==0)cout<<"through "<<t<<endl;
  if(t==limit)break;
  // Only the current light cone and its one-step enlargement can be nonzero.
  for(int y=0;y<=t+1;y++){
   W *c=&old[(size_t)y*stride],*dst=&next[(size_t)y*stride];
   const W *v=c+stride,*u=y==0?v:c-stride;
   int last=(t+1-y)/64;
   for(int k=0;k<=last;k++){
    W mid=c[k], w=(mid<<1)|(k?c[k-1]>>63:(mid>>1)&1);
    W e=(mid>>1)|(c[k+1]<<63),north=u[k],south=v[k];
    W parity=w^e^north^south;
    dst[k]=t%2?((~mid&parity)|(mid&w&e&north&south)):((mid|w|e|north|south)^(mid&parity));
   }
  }
  swap(old,next);
 }
 cout<<"all official recurrence values agree through "<<limit<<endl;
}
