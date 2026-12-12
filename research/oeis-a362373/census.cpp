#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
struct Hit {int first=-1, count=0; std::int64_t sum=0;};
int main(int argc,char** argv){
 using I=std::int64_t;
 int N=std::atoi(argv[1]); int K=std::atoi(argv[2]); int limit=4*N+1;
 std::vector<Hit> dense(limit); std::unordered_map<I,Hit> sparse;
 auto record=[&](I x)->Hit&{return x<limit?dense[x]:sparse[x];};
 std::vector<I>a(N+1);std::vector<char>kind(N+1,'0');
 std::vector<int> beforeDue(N+1);
 std::int64_t responses=0, checkedSquares=0, massFromResponses=0, massOfSources=0;
 std::vector<int> firstDiag(K+1,-1),firstBlocked(K+1,-1),diag(K+1),block(K+1);
 std::array<int,5>type{}; std::array<I,3> maxH{}; I maxval=0;
 auto add=[&](int n,I x){auto& z=record(x);if(z.first==-1)z.first=n;++z.count;z.sum+=n;};
 add(0,0);
 for(int n=1;n<=N;n++){
  Hit h=dense[n];I k=a[n-1]-n;
  if(k>=0&&k<=K){if(h.count){if(firstBlocked[k]<0)firstBlocked[k]=n;++block[k];}
                 else{if(firstDiag[k]<0)firstDiag[k]=n;++diag[k];}}
  if(h.count){
   a[n]=h.sum;kind[n]='r';
   beforeDue[n]=h.count; ++responses; massFromResponses+=a[n];
   if(3*a[n]>I(n)*n)return 4; ++checkedSquares;
  }else if(k>=0 && record(k).first==-1){a[n]=k;kind[n]='s';}
  else{a[n]=a[n-1]+n;kind[n]='a';}
  if(n<a[n] && a[n]<=N)massOfSources+=n;
  add(n,a[n]);maxval=std::max(maxval,a[n]);
 }
 std::ofstream out(argv[3]);out<<"k first f(k) type preimages-before-f(k) first-free-diag first-used-diag count-free count-used\n";
 int missing=0,down=0,up=0,single=0,recs=0,blockedOnly=0,untested=0,last=0;std::array<int,128>before{},older{};int direct=0,middle=0;
 for(int k=1;k<=K;k++){
  auto& entry=dense[k];int count=0;
  if(k<a[k]&&a[k]<=N){if(a[a[k]]==k)++single;count=beforeDue[a[k]];}
  if(entry.first==-1){++missing;if(a[k]<k)++down;else ++up;if(block[k])++blockedOnly;else ++untested;}
  if(entry.first>k && kind[entry.first]=='s'){int f=entry.first;if(f>1)before[kind[f-1]]++;if(f>2)older[kind[f-2]]++;if(f>last){last=f;recs++;}}
  out<<k<<" "<<entry.first<<" "<<a[k]<<" "<<kind[k]<<" "<<count<<" "<<firstDiag[k]<<" "<<firstBlocked[k]<<" "<<diag[k]<<" "<<block[k]<<"\n";
 }
 std::cout<<"steps "<<N<<" K "<<K<<" largest "<<maxval<<" missing "<<missing<<" down "<<down<<" up "<<up<<" sawBlockedDiagonal "<<blockedOnly<<" noDiagonal "<<untested<<" immediateTwoCycles "<<single<<" recordDelayedHits "<<recs<<"\nsecondToLastKinds";for(char c:std::string("asr"))std::cout<<" "<<c<<":"<<before[c];std::cout<<" previous";for(char c:std::string("asr"))std::cout<<" "<<c<<":"<<older[c];std::cout<<"\n";
 if(massOfSources!=massFromResponses)return 5;
 std::cout<<checkedSquares<<" response inequalities checked; both total masses "<<massOfSources<<"\n";
 std::ifstream ref(argv[4]);int n;I v;int checked=0;while(ref>>n>>v){if(n>N)break;if(a[n]!=v)return 3;checked++;}std::cout<<checked<<" published terms matched\n";
}
