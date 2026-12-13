// Threshold search with a direct five-set crossing mask. An option is
// discarded only if another contains it in red and has at least its score.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <vector>
using namespace std;
using L=long long;using Four=array<int,4>;using Six=array<int,6>;using Bits=array<unsigned long long,13>;
constexpr L den=5354228880LL;const array<pair<int,int>,6> eids={{{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}}};
using Domain=vector<pair<int,L>>;Domain roles[14][5][5];
struct Option{int mask;L score;Bits five{};};
struct Box{int id;vector<Option> opts;Bits all{};};
struct Test{
 array<Box,6> boxes{};array<Bits,7> can{};array<L,7> maximum{};Bits goal{};Six masks{};int used=0;
 Test(const Four&t,const Six&c){
    Four off{};int n=0;for(int i=0;i<4;++i){off[i]=n;n+=t[i]-1;}
    vector<int> subsets;for(int s=0;s<(1<<n);++s)if(popcount(unsigned(s))==5)subsets.push_back(s);
    used=(subsets.size()+63)/64;for(int k=0;k<int(subsets.size());++k)goal[k/64]|=1ULL<<(k%64);
    for(int p=0;p<6;++p){
        auto [a,b]=eids[p];auto&box=boxes[p];box.id=p;
        const auto&rs=roles[c[5-p]][t[a]][t[b]];assert(!rs.empty());
        vector<int> need;for(int s:subsets){int edges=0;
            for(int i=0;i<t[a]-1;++i)if(s>>(off[a]+i)&1)
                for(int j=0;j<t[b]-1;++j)if(s>>(off[b]+j)&1)edges|=1<<(i*(t[b]-1)+j);
            need.push_back(edges);
        }
        for(auto [m,w]:rs){
            bool dominated=false;for(auto [x,v]:rs)if(x!=m && (m&x)==m && v>=w){dominated=true;break;}
            if(dominated)continue;Option op{m,w,{}};
            for(int k=0;k<int(need.size());++k)if(m&need[k])op.five[k/64]|=1ULL<<(k%64);
            box.opts.push_back(op);
            for(int i=0;i<used;++i)box.all[i]|=op.five[i];
        }
        sort(box.opts.begin(),box.opts.end(),[](const auto&x,const auto&y){
            return x.score!=y.score?x.score>y.score:popcount(unsigned(x.mask))>popcount(unsigned(y.mask));});
    }
    sort(boxes.begin(),boxes.end(),[](auto&a,auto&b){return a.opts.size()<b.opts.size();});
    for(int i=5;i>=0;--i){maximum[i]=maximum[i+1]+boxes[i].opts[0].score;
        for(int w=0;w<used;++w)can[i][w]=can[i+1][w]|boxes[i].all[w];}
 }
 int find(L target,int limit){
    long long nodes=0;int outcome=0;
    auto explore=[&](auto&&self,int i,L score,const Bits&seen)->void{
        if(score+maximum[i]<target)return;
        if(++nodes>limit){outcome=-1;return;}
        for(int j=0;j<used;++j)if((seen[j]|can[i][j])!=goal[j])return;
        if(i==6){outcome=1;return;}
        auto&b=boxes[i];for(auto&o:b.opts){
            if(score+o.score+maximum[i+1]<target)break;
            Bits yes=seen;for(int k=0;k<used;++k)yes[k]|=o.five[k];
            masks[b.id]=o.mask;self(self,i+1,score+o.score,yes);if(outcome)return;
        }
    };explore(explore,0,0,{});return outcome;
 }
};
struct Instance{Four t;Six c;map<int,int> count;};
int main(int argc,char**argv){
    if(argc!=5 && argc!=6)return 2;
    ifstream source(argv[1]),pending(argv[2]);ofstream out(argv[3]);int c,a,b,m,h1,h2,limit=stoi(argv[4]);
    while(source>>c>>a>>b>>m>>h1>>h2){int h=c>=10?h1:h2;assert(den%h==0);roles[c][a][b].emplace_back(m,(2*c-19)*(den/h));}
    if(argc==6){
        assert(string(argv[5])=="strictly-better");string head,line;getline(pending,head);
        array<int,3> totals{};out<<"t0 t1 t2 t3 c01 c02 c03 c12 c13 c23 raw label_bound status m01 m02 m03 m12 m13 m23\n";
        while(getline(pending,line)){
            istringstream s(line);Four t;Six c;L raw,lb;
            for(int&v:t)s>>v;for(int&v:c)s>>v;s>>raw>>lb;assert(s && raw>lb);
            Test test(t,c);
            int answer=test.find(lb+1,limit);++totals[answer+1];
            for(int v:t)out<<v<<' ';for(int v:c)out<<v<<' ';out<<raw<<' '<<lb<<' '<<answer;
            for(int v:test.masks)out<<' '<<(answer==1?v:-1);out<<'\n';
        }
        cout<<"budget, no improvement, strict improvements: "<<totals[0]<<' '<<totals[1]<<' '<<totals[2]<<'\n';return 0;
    }
    map<int,Instance> tests;string header;getline(pending,header);
    int id,s,n;L hi,lo;while(pending>>id){
        auto&v=tests[id];for(int&x:v.t)pending>>x;for(int&x:v.c)pending>>x;
        pending>>s>>n>>hi>>lo;v.count[s]=n;
    }
    array<int,3> nstates{},ntables{};
    out<<"frame minS populations state m01 m02 m03 m12 m13 m23\n";
    for(auto&[id,v]:tests){
        Test test(v.t,v.c);bool excluded=false;
        for(auto [s,n]:v.count){
            int state=0;if(!excluded){
                L target=(6*s*den+5718+s)/(5719+s);
                state=test.find(target,limit);if(state==0)excluded=true;
            }
            ++nstates[state+1];ntables[state+1]+=n;
            out<<id<<' '<<s<<' '<<n<<' '<<state;for(int m:test.masks)out<<' '<<(state==1?m:-1);out<<'\n';
        }
    }
    cout<<"state frames_by_minS population_tables\n";
    for(int j=-1;j<=1;++j)cout<<j<<' '<<nstates[j+1]<<' '<<ntables[j+1]<<'\n';
}
