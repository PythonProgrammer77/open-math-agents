// Choose one joint Pareto load at each red edge and enforce the clique-size
// caps at its two opposite tips. The table weights are population S4 orbits.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
const int paircap[]={0,17,8,3,0},totalcap[]={0,24,13,4,0};
const array<pair<int,int>,6> ps={{{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}}};
using Two=array<int,2>;
vector<Two> flags[14][5][5];
struct Block{int i,j;const vector<Two>*options;};
bool possible(array<int,4> t,array<int,6> c){
    array<Block,6> blocks;
    for(int x=0;x<6;++x){auto [a,b]=ps[5-x];blocks[x]={a,b,&flags[c[x]][t[a]][t[b]]};}
    stable_sort(blocks.begin(),blocks.end(),[](auto&a,auto&b){return a.options->size()<b.options->size();});
    array<int,4> sum{},top{};
    auto add=[&](int i,int n){return sum[i]+n<=totalcap[t[i]] && top[i]+n<=paircap[t[i]];};
    auto search=[&](auto&& self,int x)->bool{
        if(x==6)return true;
        auto [i,j,opts]=blocks[x];
        for(auto [a,b]:*opts){
            if(!add(i,a)||!add(j,b))continue;
            int A=top[i],B=top[j];sum[i]+=a;sum[j]+=b;top[i]=max(A,a);top[j]=max(B,b);
            if(self(self,x+1))return true;
            sum[i]-=a;sum[j]-=b;top[i]=A;top[j]=B;
        }
        return false;
    };return search(search,0);
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    ifstream flagsfile(argv[1]),frames(argv[2]);ofstream neg(argv[3]);string line;
    int c,a,b,x,y;
    while(flagsfile>>c>>a>>b>>x>>y)flags[c][a][b].push_back({x,y});
    getline(frames,line);neg<<line<<'\n';array<array<long long,4>,2> count{};
    int branch;while(frames>>branch){
        array<int,4> ts;array<int,6> cs;for(int&v:ts)frames>>v;for(int&v:cs)frames>>v;
        int all,h24;frames>>all>>h24;++count[branch][0];count[branch][1]+=h24;
        if(possible(ts,cs))continue;++count[branch][2];count[branch][3]+=h24;
        neg<<branch<<' ';for(auto v:ts)neg<<v<<' ';for(auto v:cs)neg<<v<<' ';neg<<all<<' '<<h24<<'\n';
    }
    cout<<"adjacent initial_frames initial_tables excluded_frames excluded_tables\n";
    for(int i=0;i<2;++i){cout<<i;for(auto v:count[i])cout<<' '<<v;cout<<'\n';}
}
