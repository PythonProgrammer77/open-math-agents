// Count four-clique population tables up to S4. An uncolored marked clique
// may always be made red; this convention does not choose the sparser color.
// Input from link_roles.py. All comparisons of rational weights are exact.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <tuple>
#include <vector>

using I4=std::array<int,4>;
using I6=std::array<int,6>;
using Count=std::int64_t;
constexpr std::array<std::array<int,2>,6> edges={{{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}}};
std::vector<I4> permutations;
std::vector<I6> edge_maps;
std::vector<int> options[5][5];
std::set<int> sizes[14][5][5];
Count common_den=1;
Count best[14][5][5];
bool matching_mode=false;
int marked_mask=0;
int edge_id(int i,int j) {
    if(i>j) std::swap(i,j);
    for(int k=0;k<6;++k) if(edges[k][0]==i && edges[k][1]==j) return k;
    std::abort();
}

struct Degrees {
    int cap=0;
    std::vector<std::pair<int,int>> cycles;
    bool operator<(const Degrees& v)const {return std::tie(cap,cycles)<std::tie(v.cap,v.cycles);}
};
std::map<Degrees,std::array<Count,2>> cache;
std::array<Count,2> fixed_degrees(const I4& permutation,const I4& floor,int cap){
    Degrees key; key.cap=std::min(96,cap);
    I4 used{};
    for(int i=0;i<4;++i) if(!used[i]){
        int len=0, low=18;
        for(int j=i;!used[j];j=permutation[j]){
            ++len;used[j]=1;low=std::max(low,floor[j]);
        }
        key.cycles.emplace_back(len,low);
    }
    std::sort(key.cycles.begin(),key.cycles.end());
    if(auto it=cache.find(key);it!=cache.end())return it->second;
    std::array<Count,2> ans{};
    auto fill=[&](auto&& self,int k,int total,int full)->void {
        if(total>key.cap)return;
        if(k==(int)key.cycles.size()){++ans[0];if(full<=1)++ans[1];return;}
        auto [length,lo]=key.cycles[k];
        for(int d=lo;d<=24;++d)self(self,k+1,total+length*d,full+(d==24?length:0));
    };
    fill(fill,0,0,0);cache.emplace(key,ans);return ans;
}

struct Summary { Count frames=0,all=0,endpoint=0,regular20=0,regular22=0; };
std::map<I4,Summary> table;
long long explored=0;
std::ofstream regular,examples,frames;
I6 cs{};
void record(const I4& t,const std::vector<int>& group,Count score){
    // Q <= T. With T=(5719+S)/2 >=2860, some clique has score >=6-17157/T.
    if(matching_mode){if(*std::max_element(cs.begin(),cs.end())<12)return;}
    else if(score*2860<3*common_den)return;
    std::vector<int> stabilizer;
    for(int p:group){
        I6 permuted{};
        for(int i=0;i<6;++i)permuted[i]=cs[edge_maps[p][i]];
        if(permuted<cs)return;
        if(permuted==cs)stabilizer.push_back(p);
    }
    I4 floor{}; int sumc=0,sumt=std::accumulate(t.begin(),t.end(),0);
    for(int i=0;i<4;++i){
        int around=0;
        for(int j=0;j<4;++j)if(i!=j)around+=cs[edge_id(i,j)];
        floor[i]=std::max(18,around-sumt+t[i]);
        if(floor[i]>24)return;
    }
    for(int k=0;k<6;++k){
        int other=0;
        for(int i=0;i<4;++i)if(i!=edges[k][0] && i!=edges[k][1]) other+=t[i];
        if(cs[k]<other)return;
        sumc+=cs[k];
    }
    const int cap=43+sumc-sumt;
    if(std::accumulate(floor.begin(),floor.end(),0)>cap)return;
    Summary& line=table[t];++line.frames;
    for(int v:t)frames<<v<<" ";
    for(int v:cs)frames<<v<<" ";
    frames<<"\n";
    Count a=0,b=0;
    for(int p:stabilizer){
        auto f=fixed_degrees(permutations[p],floor,cap);
        a+=f[0];b+=f[1];
    }
    assert(a%stabilizer.size()==0 && b%stabilizer.size()==0);
    line.all+=a/stabilizer.size();line.endpoint+=b/stabilizer.size();
    // In a regular host, both possible red degrees have S=43 and T=2881.
    if(!matching_mode && score*2881<129*common_den)return;
    for(int d:{20,22}){
        if(4*d>cap || *std::max_element(floor.begin(),floor.end())>d)continue;
        auto& counter=d==20?line.regular20:line.regular22;
        ++counter;
        regular<<d;
        for(auto x:t)regular<<'\t'<<x;
        for(auto x:cs)regular<<'\t'<<x;
        regular<<'\n';
        if(counter==1) {
            examples<<d;for(auto x:t)examples<<" "<<x;for(auto x:cs)examples<<" "<<x;
            examples<<'\n';
        }
    }
}
void enumerate(const I4& t,const std::vector<int>& group,int k,Count score){
    if(k==6){++explored;record(t,group,score);return;}
    auto [u,v]=edges[k]; int a=-1,b=-1;
    for(int i=0;i<4;++i)if(i!=u && i!=v){if(a<0)a=t[i];else b=t[i];}
    for(int c:options[a][b]){
        if(matching_mode && (bool(marked_mask>>k&1)!=(c>=10)))continue;
        cs[k]=c;
        enumerate(t,group,k+1,score+best[c][a][b]);
    }
}

int main(int argc,char** argv){
    if(argc!=5 && argc!=6){std::cerr<<"usage: populations link-roles.tsv regular.tsv example-rows.txt frames.tsv\n";return 1;}
    matching_mode=argc==6 && std::string(argv[5])=="matching";
    regular.open(argv[2]);examples.open(argv[3]);frames.open(argv[4]);
    regular<<"degree\tt0\tt1\tt2\tt3\tc01\tc02\tc03\tc12\tc13\tc23\n";
    std::ifstream file(argv[1]);std::string header;std::getline(file,header);
    int c,a,b,h;
    while(file>>c>>a>>b>>h){
        sizes[c][a][b].insert(h);sizes[c][b][a].insert(h);
        common_den=std::lcm(common_den,(Count)h);
    }
    for(int x=1;x<=4;++x)for(int y=1;y<=4;++y)for(int z=(matching_mode?2:6);z<=13;++z){
        if(sizes[z][x][y].empty())continue;
        options[x][y].push_back(z);
        int denom=(z>=10?*sizes[z][x][y].begin():*sizes[z][x][y].rbegin());
        best[z][x][y]=(2*z-19)*(common_den/denom);
    }
    I4 p={0,1,2,3};
    do{
        permutations.push_back(p);I6 em{};
        for(int k=0;k<6;++k)em[k]=edge_id(p[edges[k][0]],p[edges[k][1]]);
        edge_maps.push_back(em);
    }while(std::next_permutation(p.begin(),p.end()));
    for(int i=1;i<=4;++i)for(int j=i;j<=4;++j)for(int k=j;k<=4;++k)for(int l=k;l<=4;++l){
        I4 t={i,j,k,l};
        std::vector<int> group;
        for(int s=0;s<24;++s){
            bool fixed=true;for(int x=0;x<4;++x)fixed &= t[x]==t[permutations[s][x]];
            if(fixed)group.push_back(s);
        }
        if(matching_mode){for(int m:{33,18,12}){marked_mask=m;enumerate(t,group,0,0);}}
        else enumerate(t,group,0,0);
    }
    Summary total;
    std::cout<<"t0 t1 t2 t3 frames populations conditional regular20 regular22\n";
    for(auto [t,m]:table){
        total.frames+=m.frames;total.all+=m.all;total.endpoint+=m.endpoint;
        total.regular20+=m.regular20;total.regular22+=m.regular22;
        for(int x:t)std::cout<<x<<' ';
        std::cout<<m.frames<<' '<<m.all<<' '<<m.endpoint<<' '<<m.regular20<<' '<<m.regular22<<'\n';
    }
    std::cout<<"TOTAL "<<total.frames<<' '<<total.all<<' '<<total.endpoint<<' '<<total.regular20<<' '<<total.regular22<<'\n';
    std::cerr<<"examined labeled role tuples for sorted t: "<<explored<<", score denominator "<<common_den<<'\n';
}
