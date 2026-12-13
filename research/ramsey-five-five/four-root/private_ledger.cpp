// Count the full S4-quotient populations with a private Paley obstruction.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using Four=std::array<int,4>;using Six=std::array<int,6>;using Wide=long long;
constexpr Six masks={3,5,9,6,10,12};
int ij(int i,int j){return std::find(masks.begin(),masks.end(),(1<<i)|(1<<j))-masks.begin();}
struct Sym{Four p;Six e;};
int main(int argc,char**argv){
    if(argc!=7 && argc!=8)return 2;
    bool marked_links=argc==8 && std::string(argv[7])=="marked-links";
    std::ifstream root(argv[1]),marks(argv[2]),h24(argv[3]),scores(argv[4]),losses(argv[5]);std::ofstream ledger(argv[6]);
    std::set<std::array<int,3>> extreme;
    std::string line;std::getline(h24,line);int a,b,c,d,e,f;Wide m;
    while(h24>>a>>b>>c>>d>>e>>f>>m){std::array<int,3> x={4*a+b,4*c+d,4*e+f};std::sort(x.begin(),x.end());extreme.insert(x);}
    constexpr Wide scale=5354228880LL;Wide weights[14][5][5]{};
    for(auto& g:weights)for(auto& x:g)std::fill(x,x+5,-100*scale);
    std::getline(scores,line);while(scores>>a>>b>>c>>d){auto w=(2*a-19)*(scale/d);weights[a][b][c]=weights[a][c][b]=std::max(weights[a][b][c],w);}
    std::map<std::pair<Four,Six>,Wide> opt;std::getline(losses,line);
    while(std::getline(losses,line)){std::istringstream in(line);Four t;Six c;Wide hi,lo;for(int& v:t)in>>v;for(int& v:c)in>>v;in>>hi>>lo;assert(in);opt[{t,c}]=lo;}
    std::set<std::pair<Four,Six>> reciprocal;Four t;Six cs;
    while(root>>t[0]>>t[1]>>t[2]>>t[3]){for(int& w:cs)root>>w;reciprocal.insert({t,cs});}
    assert(reciprocal.size()==34926 && extreme.size()==761);
    std::vector<Sym> actions;Four p={0,1,2,3};do{Six ep{};for(int i=0;i<4;++i)for(int j=i+1;j<4;++j)ep[ij(i,j)]=ij(p[i],p[j]);actions.push_back({p,ep});}while(std::next_permutation(p.begin(),p.end()));
    Wide all[3]{}, removed[3]{}, by_private_order[3][18]{}, double13[3]{}, triangle13[3]{};int nr=0;
    auto count=[&](const Four&t,const Six&c,int group){
        std::vector<Four> sym;for(const auto& op:actions){bool fix=true;for(int i=0;i<4;++i)fix&=t[i]==t[op.p[i]];for(int e=0;e<6;++e)fix&=c[e]==c[op.e[e]];if(fix)sym.push_back(op.p);}
        Four minimum{},maximum{};int cap=43;for(int x:t)cap-=x;for(int x:c)cap+=x;
        std::array<unsigned,4> forbidden{};Wide score=0;
        for(int j=0;j<4;++j){
            std::array<int,3> flag{};int k=0,sum=0,top=(group==2?23:24);
            for(int i=0;i<4;++i)if(i!=j){int code=c[ij(i,j)];sum+=code-t[i];flag[k++]=4*code+t[i]-1;top=std::min(top,18+code);
                int other[2],x=0;for(int h=0;h<4;++h)if(h!=i && h!=j)other[x++]=h;
                int u=c[ij(j,other[0])]-1-t[other[1]],v=c[ij(j,other[1])]-1-t[other[0]];
                bool paley=(t[i]==2) || (marked_links && t[i]==3 && t[other[0]]==3 && t[other[1]]==3);
                if(paley && u==8 && v==8)forbidden[j]|=1u<<(18+code);
            }
            std::sort(flag.begin(),flag.end());if(top==24 && !extreme.count(flag))--top;
            minimum[j]=std::max(group==2?19:18,sum);maximum[j]=top;
        }
        if(group==0){for(int edge=0;edge<6;++edge){int left[2],n=0;for(int i=0;i<4;++i)if(!(masks[edge]>>i&1))left[n++]=t[i];score+=weights[c[edge]][left[0]][left[1]];}
            if(auto x=opt.find({t,c});x!=opt.end())score=x->second;}
        Four degree{},min_code{};min_code.fill(14);
        for(int i=0;i<4;++i)for(int j=0;j<4;++j)if(i!=j)min_code[i]=std::min(min_code[i],c[ij(i,j)]);
        int pair_centers=0,triangles=0;
        for(int j=0;j<4;++j){int others=0;for(int i=0;i<4;++i)if(i!=j && c[ij(i,j)]==13)others|=1<<i;
            if(std::popcount(unsigned(others))>=2)pair_centers|=1<<j;
            for(int i=0;i<4;++i)for(int k=i+1;k<4;++k)if((others>>i&1) && (others>>k&1) && c[ij(i,k)]==13)triangles|=1<<(15^(1<<j)^(1<<i)^(1<<k));}
        Wide total=0,bad=0;
        auto scan=[&](auto&& self,int i,int sum,int squares,int full,bool fail)->void{
            if(i<4){for(degree[i]=minimum[i];degree[i]<=maximum[i] && sum+degree[i]<=cap;++degree[i]){
                int v=degree[i];if(full && v==24)continue;self(self,i+1,sum+v,squares+(v-21)*(v-21),full+(v==24),fail||((forbidden[i]>>v)&1u));}return;}
            if(group==0){int s=squares+(squares%2==0);if(score*(5719+s)<6*s*scale)return;}
            for(const auto& op:sym)if(Four{degree[op[0]],degree[op[1]],degree[op[2]],degree[op[3]]}<degree)return;
            ++total;bad+=fail;
            if(!fail){int eq=0;for(int j=0;j<4;++j)if(degree[j]==22)eq|=1<<j;
                double13[group]+=(pair_centers&eq)!=0;bool tri=false;for(int omitted=0;omitted<4;++omitted)if(triangles>>(1<<omitted)&1)tri|=(eq|(1<<omitted))==15;triangle13[group]+=tri;
                int largest=0;for(int j=0;j<4;++j)largest=std::max(largest,degree[j]-1-min_code[j]);++by_private_order[group][largest];}
        };scan(scan,0,0,0,0,false);all[group]+=total;removed[group]+=bad;
        if(bad){ledger<<group;for(int x:t)ledger<<' '<<x;for(int x:c)ledger<<' '<<x;ledger<<' '<<total<<' '<<bad<<'\n';}
    };
    for(auto [t,c]:reciprocal)count(t,c,0);
    std::getline(marks,line);int adj,pre,post;while(marks>>adj){for(int&v:t)marks>>v;for(int&v:cs)marks>>v;marks>>pre>>post;count(t,cs,adj?1:2);++nr;}
    assert(nr==468378 && all[0]==7734903 && all[1]==108644727 && all[2]==1735546);
    for(int i=0;i<3;++i)std::cout<<i<<" input "<<all[i]<<" excluded "<<removed[i]<<" remaining "<<all[i]-removed[i]<<'\n';
    for(int g=0;g<3;++g){std::cout<<"passing tables grouped by largest private class "<<g;for(int k=0;k<=17;++k)if(by_private_order[g][k])std::cout<<' '<<k<<'='<<by_private_order[g][k];std::cout<<'\n';}

    for(int g=0;g<3;++g)std::cout<<"branch "<<g<<" marked degree22 center with adjacent 13s "<<double13[g]<<" including all-three-degree22 saturated triangle "<<triangle13[g]<<'\n';

}
