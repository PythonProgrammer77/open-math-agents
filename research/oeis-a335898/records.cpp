#include <vector>
#include <algorithm>
#include <iostream>
#include <cstdlib>
using namespace std;
int main(int argc,char**argv){
 int N=atoi(argv[1]);vector<unsigned short>a(N+1);a[1]=a[2]=1;
 int M=1;unsigned l=1,r=1;
 for(int i=3;i<=N;i++){
  a[i]=l+r;l=r;r=a[i/a[i]];
  if(a[i]>M){cout<<i<<" "<<M<<" "<<a[i]<<" last "<<a[i-1]<<" nextChild "<<r<<"\n";M=a[i];}
 }
}
