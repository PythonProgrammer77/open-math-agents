// A direct S4 census. The opposite-only branch excludes adjacent heavy edges
// anywhere in the host. The adjacent branch uses the full degree interval.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using Four=std::array<int,4>; using Six=std::array<int,6>; using Long=long long;
const Six masks={3,5,9,6,10,12};
struct Sym {Four p;Six e;};
std::vector<Sym> perms;
std::set<int> roles[5][5];
struct Cycle {int n,lo,hi;auto operator<=>(const Cycle&)const=default;};
using Cycles=std::vector<Cycle>;
std::map<std::pair<Cycles,int>,Long> saved;
Long fixed(const Four&lo,const Four&hi,int sum,const Four&p){
    Four seen{};Cycles cycles;
    for(int k=0;k<4;++k)if(!seen[k]){
        Cycle v{0,0,24};for(int i=k;!seen[i];i=p[i]){
            seen[i]=1;++v.n;v.lo=std::max(v.lo,lo[i]);v.hi=std::min(v.hi,hi[i]);
        }cycles.push_back(v);
    }
    std::sort(cycles.begin(),cycles.end());auto key=std::make_pair(cycles,std::min(sum,96));
    if(auto it=saved.find(key);it!=saved.end())return it->second;
    auto ways=[&](auto&&self,int i,int rem)->Long{
        if(i==int(cycles.size()))return 1;
        auto [len,l,h]=cycles[i];Long z=0;
        for(int d=l;d<=h && len*d<=rem;++d)z+=self(self,i+1,rem-len*d);
        return z;
    };return saved[key]=ways(ways,0,sum);
}
struct Stats {Long frames=0,all=0,r20=0,r22=0;};
Stats result[2];std::ofstream cert,frame_file;
std::set<std::array<int,3>> full_degree_triangles;
void record(const Four&t,const Six&c,const std::vector<Sym>&g,bool adjacent){
    std::vector<Four> stab;
    for(const auto&perm:g){Six arr{};for(int i=0;i<6;++i)arr[i]=c[perm.e[i]];
        if(arr<c)return;
        if(arr==c)stab.push_back(perm.p);
    }
    int sumt=std::accumulate(t.begin(),t.end(),0);int sumc=std::accumulate(c.begin(),c.end(),0);
    int cap=43-sumt+sumc;
    Four lo{},hi{};lo.fill(adjacent?18:19);hi.fill(adjacent?24:23);
    for(int i=0;i<4;++i){int around=0;
        for(int j=0;j<6;++j)if(masks[j]&(1<<i)){
            around+=c[j];hi[i]=std::min(hi[i],18+c[j]);
        }
        lo[i]=std::max(lo[i],around+t[i]-sumt);
        if(lo[i]>hi[i])return;
    }
    if(std::accumulate(lo.begin(),lo.end(),0)>cap)return;
    auto& out=result[int(adjacent)];++out.frames;
    Long n=0;for(auto&p:stab)n+=fixed(lo,hi,cap,p);
    assert(n%stab.size()==0);out.all+=n/stab.size();
    if(frame_file.is_open()){
        Four bounded=hi;
        for(int i=0;i<4;++i)if(bounded[i]==24){
            std::array<int,3> flag{};int index=0;
            for(int j=0;j<4;++j)if(i!=j){
                int edge=std::find(masks.begin(),masks.end(),(1<<i)|(1<<j))-masks.begin();
                flag[index++]=4*c[edge]+t[j]-1;
            }
            std::sort(flag.begin(),flag.end());
            if(!full_degree_triangles.count(flag))bounded[i]=23;
        }
        Long n24=0;for(auto&p:stab)n24+=fixed(lo,bounded,cap,p);
        assert(n24%stab.size()==0);
        frame_file<<int(adjacent)<<' ';
        for(int v:t)frame_file<<v<<' ';for(int v:c)frame_file<<v<<' ';
        frame_file<<n/stab.size()<<' '<<n24/stab.size()<<'\n';
    }
    for(int d:{20,22})if(4*d<=cap && *std::max_element(lo.begin(),lo.end())<=d && *std::min_element(hi.begin(),hi.end())>=d){
        if(d==20)++out.r20;else ++out.r22;
        if(!adjacent){cert<<d;for(int v:t)cert<<' '<<v;for(int v:c)cert<<' '<<v;cert<<'\n';}
    }
}
void cases(const Four&t){
    std::vector<Sym> g;for(auto&op:perms){bool same=true;
        for(int j=0;j<4;++j)same&=t[j]==t[op.p[j]];
        if(same)g.push_back(op);
    }
    std::array<std::vector<int>,6> allowed;
    for(int i=0;i<6;++i){int a=0,b=0;
        for(int j=0;j<4;++j)if(!(masks[i]&(1<<j))){if(a==0)a=t[j];else b=t[j];}
        for(int c:roles[a][b])if(c>=a+b)allowed[i].push_back(c);
    }
    Six c{};auto generate=[&](auto&&self,int i,int marked,int order)->void{
        if(i<6){for(int n:allowed[i]){c[i]=n;self(self,i+1,marked|((n>=10)<<i),std::max(n,order));}return;}
        if(std::popcount(static_cast<unsigned>(marked))<2)return;
        bool opposite=marked==33 || marked==18 || marked==12;
        if(!opposite || order>=12)record(t,c,g,!opposite);
    };generate(generate,0,0,0);
}
int main(int argc,char**argv){
    if(argc!=3 && argc!=5)return 2;
    if(argc==5){
        std::ifstream input(argv[3]);std::string header;std::getline(input,header);
        int a,b,c,d,e,f;Long frequency;
        while(input>>a>>b>>c>>d>>e>>f>>frequency){
            std::array<int,3> key={4*a+b,4*c+d,4*e+f};std::sort(key.begin(),key.end());full_degree_triangles.insert(key);
        }
        assert(full_degree_triangles.size()==761);
        frame_file.open(argv[4]);frame_file<<"adjacent t0 t1 t2 t3 c01 c02 c03 c12 c13 c23 all H24\n";
    }
    std::ifstream f(argv[1]);cert.open(argv[2]);std::string line;std::getline(f,line);
    int c,a,b,h;while(f>>c>>a>>b>>h){roles[a][b].insert(c);roles[b][a].insert(c);}
    assert(roles[1][1].count(2));Four p={0,1,2,3};
    do{Six q{};for(int i=0;i<6;++i){int M=0;for(int j=0;j<4;++j)if(masks[i]&(1<<j))M|=1<<p[j];
        q[i]=std::find(masks.begin(),masks.end(),M)-masks.begin();}perms.push_back({p,q});
    }while(std::next_permutation(p.begin(),p.end()));
    for(int a=1;a<=4;++a)for(int b=a;b<=4;++b)for(int d=b;d<=4;++d)for(int e=d;e<=4;++e)cases({a,b,d,e});
    std::cout<<"branch frames population_tables local_regular20 local_regular22\n";
    for(int i=0;i<2;++i){auto s=result[i];std::cout<<(i?"adjacent":"opposite_no_adjacent_anywhere")<<' '<<s.frames<<' '<<s.all<<' '<<s.r20<<' '<<s.r22<<'\n';}
}
