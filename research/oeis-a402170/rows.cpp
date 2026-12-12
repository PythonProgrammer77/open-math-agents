#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using W=uint64_t;
// Differences recorded through the current prefix are signed. Each bit shift
// maps b-a to a forbidden candidate by adding the earlier row's current value.
int main(int argc,char**argv){
 if(argc<4)return 1;int N=atoi(argv[1]),K=atoi(argv[2]);ofstream out(argv[3],ios::binary);
 int span=std::min(2*N*(K+2)+128,256*K+128),origin=span/2;origin=64*(origin/64);int words=(span+63)/64;
 vector<vector<int>> row(N+1,vector<int>(K));
 for(int n=1;n<=N;n++){
   vector<vector<W>> diff(n,vector<W>(words));int mx=0;
   for(int k=0;k<K;k++){
     int v=0;
     if(k>0){
       for(int start=0;;start+=64){
         W blocked=0;
         for(int i=0;i<n;i++){
           int off=origin+start-row[i][k];assert(off>=0);
           int w=off/64,s=off%64;assert(w+1<words);
           W mask=diff[i][w]>>s;if(s)mask|=diff[i][w+1]<<(64-s);
           blocked|=mask;
           if(blocked==~W(0))break;
         }
         if(blocked!=~W(0)){v=start+__builtin_ctzll(~blocked);break;}
       }
     }
     row[n][k]=v;mx=max(mx,v);
     for(int i=0;i<n;i++){int b=v-row[i][k]+origin;assert(0<=b&&b<span);diff[i][b/64]|=W(1)<<(b%64);}
     if(k<=N&&k<n)assert(v==row[k][n]);
   }
   cerr<<"row "<<n<<" max "<<mx<<'\n';
 }
 for(auto&r:row)out.write(reinterpret_cast<const char*>(r.data()),sizeof(int)*K);
}
