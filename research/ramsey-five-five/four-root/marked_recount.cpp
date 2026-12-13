// Independent count: direct nonnegative cell populations, full stabilizer
// canonicalization of (t,c,d) and explicit iteration over each degree.
// Uses the marked-edge profile of each actual H24 triangle when a root is full.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using A=std::array<int,4>;
using B=std::array<int,6>;
using Count=long long;
const B masks={3,5,9,6,10,12};
std::array<std::array<std::set<int>,16>,14> roles;
std::set<std::array<int,3>> full_roles;
std::vector<A> perms;
std::vector<B> maps;
Count denominator=1;
struct Totals {Count frames=0,n=0,cond=0,h24=0,squared=0,end_squared=0,regular20=0,regular22=0;};
std::array<Totals,4> totals;
std::array<Count,8> regr{};
int paircode(int a,int b){if(a>b)std::swap(a,b);return 4*(a-1)+b-1;}
int shape(B c){
    bool adjacent=false,opposite=false;
    for(int i=0;i<6;++i)if(c[i]>=10)for(int j=0;j<i;++j)if(c[j]>=10){
        if(masks[i]&masks[j])adjacent=true;else opposite=true;
    }
    assert(adjacent||opposite);return int(adjacent)+2*int(opposite);
}
void solve(const A&t,const std::vector<int>& gs){
    std::array<std::vector<std::pair<int,Count>>,6> opt;
    for(int i=0;i<6;++i){
        std::vector<int> ds;
        for(int j=0;j<4;++j)if(!(masks[i]>>j&1))ds.push_back(t[j]);
        for(int c=2;c<=13;++c){
            const auto& hs=roles[c][paircode(ds[0],ds[1])];
            if(hs.empty())continue;
            Count w=-(1LL<<60);
            for(int h:hs)w=std::max(w,(2*c-19)*(denominator/h));
            opt[i].emplace_back(c,w);
        }
    }
    B c{};
    auto choose=[&](auto&& self,int edge,Count weight)->void{
        if(edge<6){for(auto [v,w]:opt[edge]){c[edge]=v;self(self,edge+1,weight+w);}return;}
        int mask=0;
        for(int j=0;j<6;++j)if(c[j]>=10)mask|=1<<j;
        if(__builtin_popcount(unsigned(mask))<2)return;
        bool oppositeOnly=mask==33 || mask==18 || mask==12;
        if(oppositeOnly && *std::max_element(c.begin(),c.end())<12)return;
        std::vector<int> stab;
        for(int p:gs){
            B obj;
            for(int i=0;i<6;++i)obj[i]=c[maps[p][i]];
            if(obj>c)return; // reversed lexicographic orientation from populations.cpp
            if(obj==c)stab.push_back(p);
        }
        std::array<int,16> base{};
        for(int k=0;k<4;++k)base[15^(1<<k)]=t[k]-1;
        for(int i=0;i<6;++i){
            int z=masks[i],n=c[i]-2;
            for(int j=0;j<4;++j)if(!(z>>j&1))n-=base[15^(1<<j)];
            if(n<0)return;
            base[z]=n;
        }
        A seen{},lo{},hi{};hi.fill(oppositeOnly?23:24);
        std::array<bool,4> full{};
        for(int i=0;i<4;++i){
            for(int z=0;z<15;++z)if(z>>i&1)seen[i]+=base[z];
            lo[i]=std::max(oppositeOnly?19:18,3+seen[i]);
            if(lo[i]>24)return;
            std::array<int,3> key{};int k=0;
            for(int j=0;j<4;++j)if(j!=i){
                int index=std::find(masks.begin(),masks.end(),(1<<i)|(1<<j))-masks.begin();
                key[k++]=4*c[index]+t[j]-1;
                hi[i]=std::min(hi[i],18+c[index]);
            }
            std::sort(key.begin(),key.end());full[i]=full_roles.count(key);
        }
        int remaining=39-std::accumulate(base.begin(),base.end(),0);
        bool seen_frame=false;auto& tally=totals[shape(c)];
        A d{};
        auto assign=[&](auto&& recur,int i,int rem)->void{
            if(i<4){
                for(d[i]=lo[i];d[i]<=hi[i] && d[i]-3-seen[i]<=rem;++d[i])
                    recur(recur,i+1,rem-(d[i]-3-seen[i]));
                return;
            }
            for(int p:stab){
                A u;for(int j=0;j<4;++j)u[j]=d[perms[p][j]];
                if(u>d)return;
            }
            seen_frame=true;++tally.n;
            bool conditional=std::count(d.begin(),d.end(),24)<=1;
            if(conditional)++tally.cond;
            for(int j=0;j<4;++j)if(d[j]==24 && !full[j])return;
            ++tally.h24;
            if(d==A{20,20,20,20})++tally.regular20;
            if(d==A{22,22,22,22})++tally.regular22;
        };
        assign(assign,0,remaining);
        if(seen_frame)++tally.frames;
    };
    choose(choose,0,0);
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    std::ifstream a(argv[1]),b(argv[2]);std::string line;std::getline(a,line);std::getline(b,line);
    int c,i,j,h;while(a>>c>>i>>j>>h){
        roles[c][paircode(i,j)].insert(h);denominator=std::lcm(denominator,(Count)h);
    }
    int x,y,z,w;Count freq;while(b>>i>>j>>x>>y>>z>>w>>freq){
        std::array<int,3> k={4*i+j,4*x+y,4*z+w};std::sort(k.begin(),k.end());full_roles.insert(k);
    }
    assert(full_roles.size()==761);
    A perm={0,1,2,3};do{
        perms.push_back(perm);B em{};
        for(int k=0;k<6;++k){
            int image=0;for(int i=0;i<4;++i)if(masks[k]>>i&1)image|=1<<perm[i];
            em[k]=std::find(masks.begin(),masks.end(),image)-masks.begin();
        }
        maps.push_back(em);
    }while(std::next_permutation(perm.begin(),perm.end()));
    for(int w=1;w<=4;++w)for(int x=1;x<=w;++x)for(int y=1;y<=x;++y)for(int z=1;z<=y;++z){
        A t={w,x,y,z};std::vector<int> gs;
        for(int p=0;p<24;++p)if(t==A{t[perms[p][0]],t[perms[p][1]],t[perms[p][2]],t[perms[p][3]]})gs.push_back(p);
        solve(t,gs);
    }
    std::cout<<"shape frames populations endpoint_filter H24 regular20 regular22\n";
    for(int k=1;k<=3;++k){
        auto l=totals[k];
        std::cout<<k<<" "<<l.frames<<" "<<l.n<<" "<<l.cond<<" "<<l.h24<<" "<<l.regular20<<" "<<l.regular22<<"\n";
    }
}
