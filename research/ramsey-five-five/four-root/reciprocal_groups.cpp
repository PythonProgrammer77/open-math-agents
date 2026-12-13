// Join the exact reciprocal score of each marked quartet to all its population
// orbits by the minimum odd squared degree variation allowed at four roots.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using A=std::array<int,4>;using B=std::array<int,6>;using L=long long;
const B masks={3,5,9,6,10,12};constexpr L den=5354228880LL;
int code(int a,int b){int m=1<<a|1<<b;return std::find(masks.begin(),masks.end(),m)-masks.begin();}
struct Sym{A q;B edges;};
int main(int argc,char**argv){
    if(argc!=6 && argc!=7)return 2;
    bool full_independent=argc==7 && std::string(argv[6])=="edgeless24";
    std::ifstream frames(argv[1]),links(argv[2]),known(argv[3]),lower(argv[4]);
    std::ofstream output(argv[5]);std::string line;std::getline(links,line);std::getline(known,line);std::getline(lower,line);
    std::set<std::array<int,3>> full;int a,b,c,d,e,f,n,z;L freq;
    while(known>>a>>b>>c>>d>>e>>f>>freq){
        std::array<int,3> k={4*a+b,4*c+d,4*e+f};std::sort(k.begin(),k.end());full.insert(k);
    }
    assert(full.size()==761);
    L maxWeight[14][5][5];for(auto& row:maxWeight)for(auto& arr:row)std::fill(arr,arr+5,-100*den);
    while(links>>n>>a>>b>>z){
        assert(den%z==0);L w=(2*n-19)*(den/z);
        maxWeight[n][a][b]=maxWeight[n][b][a]=std::max(maxWeight[n][a][b],w);
    }
    std::map<std::pair<A,B>,std::pair<L,L>> frontier;
    while(std::getline(lower,line)){std::istringstream s(line);A t;B c;L hi,lo;
        for(int&v:t)s>>v;for(int&v:c)s>>v;s>>hi>>lo;
        assert(s && hi>lo);frontier[{t,c}]={hi,lo};
    }
    std::vector<Sym> group;A perm={0,1,2,3};
    do{B q{};for(int k=0;k<6;++k){
        int m=0;for(int i=0;i<4;++i)if(masks[k]>>i&1)m+=1<<perm[i];
        q[k]=std::find(masks.begin(),masks.end(),m)-masks.begin();
    }group.push_back({perm,q});}while(std::next_permutation(perm.begin(),perm.end()));
    int id=0,pending=0;L all=0,loPassing=0;A t;B cs;
    output<<"frame_id t0 t1 t2 t3 c01 c02 c03 c12 c13 c23 minS population_orbits unrestricted_score transversal_score\n";
    while(frames>>t[0]>>t[1]>>t[2]>>t[3]){
        ++id;for(int&v:cs)frames>>v;
        L upper=0;for(int k=0;k<6;++k){std::vector<int> tip;
            for(int i=0;i<4;++i)if(!(masks[k]>>i&1))tip.push_back(t[i]);
            upper+=maxWeight[cs[k]][tip[0]][tip[1]];
        }
        L low=upper;auto it=frontier.find({t,cs});if(it!=frontier.end()){assert(upper==it->second.first);low=it->second.second;}
        std::vector<A> stab;for(const auto&op:group){
            bool same=true;for(int j=0;j<4;++j)same&=t[j]==t[op.q[j]];
            for(int j=0;j<6;++j)same&=cs[j]==cs[op.edges[j]];
            if(same)stab.push_back(op.q);
        }
        A bottom{},top{};top.fill(24);int cap=43;
        for(int v:cs)cap+=v;for(int v:t)cap-=v;
        for(int i=0;i<4;++i){
            std::array<int,3> tip{};int j0=0,sum=0;
            for(int j=0;j<4;++j)if(j!=i){int v=cs[code(i,j)];tip[j0++]=4*v+t[j]-1;sum+=v-t[j];}
            std::sort(tip.begin(),tip.end());if(!full.count(tip))top[i]=23;
            bottom[i]=std::max(18,sum);
        }
        A deg{};std::array<int,38> bucket{};
        auto scan=[&](auto&&self,int i,int sum,int squares)->void{
            if(i<4){
                for(deg[i]=bottom[i];deg[i]<=top[i] && sum+deg[i]<=cap;++deg[i])
                    self(self,i+1,sum+deg[i],squares+(deg[i]-21)*(deg[i]-21));
                return;
            }
            for(const auto&op:stab)if(A{deg[op[0]],deg[op[1]],deg[op[2]],deg[op[3]]}<deg)return;
            if(full_independent && std::count(deg.begin(),deg.end(),24)>1)return;
            int s=squares+(squares%2==0);
            if(upper*(5719+s)>=6*s*den)++bucket[s];
        };scan(scan,0,0,0);
        bool any=false;
        for(int s=1;s<=37;s+=2)if(bucket[s]){
            all+=bucket[s];if(low*(5719+s)>=6*s*den){loPassing+=bucket[s];continue;}
            any=true;output<<id;for(int v:t)output<<' '<<v;for(int v:cs)output<<' '<<v;
            output<<' '<<s<<' '<<bucket[s]<<' '<<upper<<' '<<low<<'\n';
        }
        pending+=any;
    }
    assert(id==34926 && all==(full_independent?7778445:8511630));
    std::cout<<all<<" population tables; "<<loPassing<<" have a four-label witness at their threshold; "
             <<all-loPassing<<" tables in "<<pending<<" frames need score checks\n";
}
