// Decide the projected four blue parts once per distinct sextuple of
// bipartite catalog domains; keep a concrete member or a search status.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
using Four=array<int,4>;using Six=array<int,6>;using Bits=array<unsigned long long,13>;
const array<pair<int,int>,6> edges={{{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}}};
struct Domain{int a,b;vector<pair<int,int>> mask;};
vector<Domain> domain;
struct Shape{Four t;Six c;array<long long,4> weight{};};
struct Choice{int m;bool canonical;Bits hit;};
struct Block{int id;vector<Choice> choices;Bits all{};};
struct Search{
    array<Block,6> block{};array<Bits,7> rem{};Bits wanted{};int words=0,visits=0,state=0;Six witness{};
    Search(const Four&t,const Six&ids){
        Four offset{};int n=0;for(int i=0;i<4;++i){offset[i]=n;n+=t[i]-1;}
        vector<int> sets;for(int z=0;z<(1<<n);++z)if(popcount(unsigned(z))==5)sets.push_back(z);
        words=(sets.size()+63)/64;for(int z=0;z<int(sets.size());++z)wanted[z/64]|=1ULL<<(z%64);
        for(int e=0;e<6;++e){
            auto [i,j]=edges[e];auto&b=block[e];b.id=e;
            auto&d=domain[ids[e]];assert(d.a==t[i] && d.b==t[j]);
            vector<int> req;
            for(int s:sets){int r=0;
                for(int k=0;k<t[i]-1;++k)if(s>>(offset[i]+k)&1)
                    for(int l=0;l<t[j]-1;++l)if(s>>(offset[j]+l)&1)r|=1<<(k*(t[j]-1)+l);
                req.push_back(r);
            }
            for(auto [m,canon]:d.mask){
                Choice v{m,m==canon,{}};
                for(int k=0;k<int(req.size());++k)if(req[k]&m)v.hit[k/64]|=1ULL<<(k%64);
                b.choices.push_back(v);for(int k=0;k<words;++k)b.all[k]|=v.hit[k];
            }
            sort(b.choices.begin(),b.choices.end(),[](const auto&a,const auto&b){return popcount(unsigned(a.m))>popcount(unsigned(b.m));});
        }
        // Every embedding can relabel the two endpoints of this first domain.
        // Maximize the symmetry saved, then process the smallest remaining domains.
        auto ratio=[](const Block& b){int n=0;for(auto&x:b.choices)n+=x.canonical;return double(b.choices.size())/n;};
        auto first=max_element(block.begin(),block.end(),[&](auto&a,auto&b){return ratio(a)<ratio(b);});iter_swap(block.begin(),first);
        sort(block.begin()+1,block.end(),[](auto&a,auto&b){return a.choices.size()<b.choices.size();});
        for(int i=5;i>=0;--i)for(int k=0;k<words;++k)rem[i][k]=rem[i+1][k]|block[i].all[k];
    }
    void visit(int i,const Bits&seen,int limit){
        if(state)return;
        if(++visits>limit){state=2;return;}
        for(int k=0;k<words;++k)if((seen[k]|rem[i][k])!=wanted[k])return;
        if(i==6){state=1;return;}
        auto&b=block[i];
        for(auto&c:b.choices){
            if(i==0 && !c.canonical)continue;
            Bits v=seen;for(int k=0;k<words;++k)v[k]|=c.hit[k];witness[b.id]=c.m;visit(i+1,v,limit);if(state)return;
        }
    }
};
int main(int argc,char**argv){
    if(argc!=5)return 2;
    ifstream mat(argv[1]),f(argv[2]);ofstream out(argv[3]);int limit=stoi(argv[4]),a,b,c,m,k;
    map<tuple<int,int,int>,vector<pair<int,int>>> opts;
    while(mat>>c>>a>>b>>m>>k)opts[{a,b,c}].push_back({m,k});
    map<tuple<int,int,vector<pair<int,int>>>,int> index;map<tuple<int,int,int>,int> ids;
    for(auto&[role,vec]:opts){
        auto [a,b,c]=role;auto key=make_tuple(a,b,vec);
        int id;if(!index.count(key)){id=domain.size();index[key]=id;domain.push_back({a,b,vec});}else id=index[key];ids[role]=id;
    }
    string header;getline(f,header);map<Six,Shape> shapes;
    int branch,pre,post;while(f>>branch){
        Shape s{};for(int&v:s.t)f>>v;for(int&v:s.c)f>>v;f>>pre>>post;
        Six D{};for(int i=0;i<6;++i){auto [a,b]=edges[i];D[i]=ids.at({s.t[a],s.t[b],s.c[5-i]});}
        auto [it,_]=shapes.try_emplace(D,s);++it->second.weight[2*branch];it->second.weight[2*branch+1]+=post;
    }
    out<<"t0 t1 t2 t3 c01 c02 c03 c12 c13 c23 opposite_frames opposite_tables adjacent_frames adjacent_tables status visited m01 m02 m03 m12 m13 m23\n";
    array<array<long long,5>,3> stats{};
    for(auto&[D,s]:shapes){
        Search probe(s.t,D);probe.visit(0,{},limit);int status=probe.state;++stats[status][0];
        for(int j=0;j<4;++j)stats[status][j+1]+=s.weight[j];
        for(int v:s.t)out<<v<<' ';for(int v:s.c)out<<v<<' ';for(auto v:s.weight)out<<v<<' ';
        out<<status<<' '<<probe.visits;for(int v:probe.witness)out<<' '<<v;out<<'\n';
    }
    cout<<"status geometry_keys opposite_frames opposite_tables adjacent_frames adjacent_tables\n";
    for(int j=0;j<3;++j){cout<<j;for(auto v:stats[j])cout<<' '<<v;cout<<'\n';}
}
