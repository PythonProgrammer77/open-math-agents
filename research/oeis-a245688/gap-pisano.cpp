#include <algorithm>
#include <cmath>
#include <fstream>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>
using namespace std;
struct Modulus { int p; vector<int> fib; vector<unsigned char> sq; };
pair<int,int> modfib(int n,int p){
  if(!n)return {0,1};
  auto [a,b]=modfib(n/2,p);int c=(a*(2*b-a+2*p))%p,d=(a*a+b*b)%p;
  return n%2?make_pair(d,(c+d)%p):make_pair(c,d);
}
bool prime(int p){if(p<2)return false;for(int d=2;d*d<=p;d++)if(p%d==0)return false;return true;}
int main(int argc,char**argv){
  if(argc!=5)return 1;
  int L=stoi(argv[1]),B=stoi(argv[2]),pmax=stoi(argv[3]);ofstream out(argv[4]);
  vector<Modulus> mods;
  for(int p=3;p<=pmax;p++){
    if(!prime(p)&&p!=4&&p!=8&&p!=9&&p!=16&&p!=25&&p!=27&&p!=32&&p!=49&&p!=64&&p!=81&&p!=121&&p!=125&&p!=128&&p!=169&&p!=243&&p!=256)continue;
    if(modfib(L,p)!=make_pair(0,1))continue;
    Modulus m{p,vector<int>(L),vector<unsigned char>(p)};
    for(int x=0;x<p;x++)m.sq[x*x%p]=1;
    m.fib[1]=1;
    for(int k=2;k<L;k++)m.fib[k]=(m.fib[k-1]+m.fib[k-2])%p;
    mods.push_back(move(m));
  }
  stable_sort(mods.begin(),mods.end(),[](auto& x,auto& y){return count(x.sq.begin(),x.sq.end(),1)*y.p<count(y.sq.begin(),y.sq.end(),1)*x.p;});
  cout<<"L "<<L<<" eligible moduli "<<mods.size()<<" index_bound "<<B<<endl;
  int excluded=0,remain=0,nontrivial=0;long long total=0;
  for(int i=3;i<B;i++)for(int j=1;j<=B;j++){
    if(i==5 && j==2)continue;
    vector<int> classes;
    for(auto& m:mods){
      int p=m.p,w=m.fib[i%L];
      auto ok=[&](int k){return m.sq[((w*m.fib[k]%p)*m.fib[(k+j)%L]+p-1)%p];};
      if(&m==&mods[0]){for(int k=0;k<L;k++)if(ok(k))classes.push_back(k);}
      else classes.erase(remove_if(classes.begin(),classes.end(),[&](int k){return !ok(k);}),classes.end());
      if(classes.empty())break;
    }
    if(classes.empty()){excluded++;continue;}
    remain++;total+=classes.size();
    if(i%4)nontrivial++;
    out<<i<<" "<<j<<" "<<classes.size();for(int k:classes)out<<" "<<k;out<<"\n";
  }
  cout<<"pairs "<<(B-3)*B-1<<" excluded "<<excluded<<" remaining "<<remain
    <<" remaining_after_basic_eligibility "<<nontrivial<<" surviving_residue_count "<<total<<endl;
}
