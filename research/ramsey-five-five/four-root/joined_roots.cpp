// Filter an opposite marked four-clique against both orientations of every
// surviving degree histogram. All comparisons and all orbit tests are integral.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <set>
#include <string>
#include <vector>
using A=std::array<int,4>;
using Six=std::array<int,6>;
using H=std::array<int,5>;
const Six edges={3,5,9,6,10,12};
const H ceiling={90,96,100,105,110};
std::set<std::array<int,3>> maxima19,maxima21;
bool useCertificates=false;
int choose2(int n){return n*(n-1)/2;}
using Cells=std::array<int,16>;
struct Histogram {H n;int m,slack;std::vector<int> red;};
struct RootHost {
    H ext;int m,slack,redMaximum;std::array<int,13> best{};
    bool exceptional;
};
std::vector<Histogram> hosts;
std::array<std::vector<RootHost>,625> cache;
int key(const A&d){int k=0;for(int v:d)k=5*k+v-19;return k;}
int edgeIndex(int i,int j){int q=(1<<i)|(1<<j);return std::find(edges.begin(),edges.end(),q)-edges.begin();}
struct Sym {A p;Six e;};
std::vector<Sym> group;
void hostLists(){
    for(int k=0;k<625;++k){A d{};int t=k;for(int i=3;i>=0;--i){d[i]=19+t%5;t/=5;}
        for(const auto&h:hosts){
            H ext=h.n;for(int n:d)--ext[n-19];
            if(*std::min_element(ext.begin(),ext.end())<0)continue;
            RootHost s{ext,h.m,h.slack,h.red.back(),{},h.n[2]==42};
            int index=0;
            for(int j=4;j>=0;--j)for(int v=0;v<ext[j] && index<12;++v){
                s.best[index+1]=s.best[index]+j+19;++index;
            }
            cache[k].push_back(s);
        }
        // Try high-budget histograms first while testing existence of support.
        std::stable_sort(cache[k].begin(),cache[k].end(),[](auto&a,auto&b){return a.slack>b.slack;});
    }
}
Cells invert(const A&t,const Six&c,const A&d){
    Cells x{};x[0]=39;for(int i=0;i<4;++i){x[1<<i]=d[i]-3;x[15^(1<<i)]=t[i]-1;}
    for(int k=0;k<6;++k)x[edges[k]]=c[k]-2;
    for(int b=1;b<=8;b*=2)for(int m=0;m<16;++m)if(!(m&b))x[m]-=x[m|b];
    return x;
}
struct RootShape {int mate;int high;int low1;int low2;bool possible19,possible21;};
A redBounds(const A&d,const std::array<RootShape,4>&r){
    A caps{};for(int i=0;i<4;++i){
        // Remaining neighbors can include at most three more vertices of degree
        // above nine, each with degree at most thirteen in the red link.
        int sum=9*(d[i]-3)+r[i].high+r[i].low1+r[i].low2+12;
        caps[i]=std::min(ceiling[d[i]-19],sum/2);
        if(useCertificates && ((d[i]==19 && !r[i].possible19) || (d[i]==21 && !r[i].possible21)))
            caps[i]=std::min(caps[i],ceiling[d[i]-19]-1);
    }return caps;
}
int deviationBound(const H&ext,const H&w,bool upper){
    int left=0,total=0;
    int i=0,k=upper?0:4,ni=ext[i],nk=w[k];
    while(left<39){
        while(!ni)ni=ext[++i];
        while(!nk){k+=upper?1:-1;nk=w[k];}
        int take=std::min(ni,nk);total+=take*(i-2)*k;left+=take;ni-=take;nk-=take;
    }return total;
}
bool singletonBudget(const A&d,const A&caps,const Cells&x,const RootHost&h){
    const int ex=h.m==451?20:22;
    auto possible=[&](int eroot,int mask){
        for(int i=0;i<4;++i){
            if(i==eroot){if(caps[i]<(ex==20?95:105))return false;continue;}
            bool touches=eroot!=-1 || (mask>>i&1);
            bool near=ex==20?touches:!touches;
            if(caps[i]<(near?99:100))return false;
        }return true;
    };
    for(int i=0;i<4;++i)if(d[i]==ex)return possible(i,0);
    for(int p=0;p<15;++p)if(x[p] && possible(-1,p))return true;
    return false;
}
struct Terms {std::array<H,16> weight{};std::array<int,16> base{},eligible{},mateSum{},size{};};
Terms build(const A&d,const Cells&x,const std::array<RootShape,4>&r){
    Terms u;int ds=std::accumulate(d.begin(),d.end(),0);
    for(int s=1;s<16;++s){
        u.size[s]=std::popcount((unsigned)s);
        for(int p=0;p<15;++p){
            u.weight[s][std::popcount(unsigned(s&p))]+=x[p];
            for(int i=0;i<4;++i)if(s>>i&1 && (p>>i&1) && !(p>>r[i].mate&1)){
                u.eligible[s]+=x[p];break;
            }
        }
        for(int i=0;i<4;++i)if(s>>i&1){
            u.base[s]+=ceiling[d[i]-19]+ceiling[23-d[i]]-choose2(42-d[i])-(ds-d[i])-21*(d[i]-3);
            u.mateSum[s]+=d[r[i].mate];
        }
    }return u;
}
struct Budget {A min{};std::array<int,16> sum{};int lowMask=0;};
Budget localBudget(const A&d,const A&caps){
    Budget b;
    for(int i=0;i<4;++i){b.min[i]=ceiling[d[i]-19]-caps[i];if(d[i]<=20 && !b.min[i])b.lowMask|=1<<i;}
    for(int s=1;s<16;++s)for(int i=0;i<4;++i)if(s>>i&1)b.sum[s]+=b.min[i];
    return b;
}
int minimumRequired(const Terms&u,const Budget&b,const RootHost&h){
    int feasibleMax=0;
    for(int s=b.lowMask;s;s=(s-1)&b.lowMask){
        if(u.size[s]<=feasibleMax)continue;
        bool ok=true;
        for(int v=s;v;v=(v-1)&s){
            int n=u.size[v];
            if(u.eligible[v]<3*n || h.best[3*n]+u.mateSum[v]<86*n){ok=false;break;}
        }
        if(ok)feasibleMax=u.size[s];
    }
    return b.sum[15]+u.size[b.lowMask]-feasibleMax;
}
bool supported(const RootHost&h,const A&d,const A&caps,const Budget&b,const Terms&u,const Cells&x){
    if(h.redMaximum<b.sum[15])return false;
    if(h.exceptional && !singletonBudget(d,caps,x,h))return false;
    int need=minimumRequired(u,b,h);
    if(need>h.redMaximum)return false;
    // For every nonempty subset of root vertices, their actual triangle
    // deficits are affine in ONE exterior degree assignment.
    // Rearrangement bounds that assignment on each signed incidence sum.
    for(int s: {15,1,2,4,8,3,5,6,9,10,12,7,11,13,14}){
        int k=u.base[s]+u.size[s]*h.m;
        if(k-deviationBound(h.ext,u.weight[s],true)>h.slack-b.sum[15^s])return false;
        if(k-deviationBound(h.ext,u.weight[s],false)<b.sum[s])return false;
    }
    return true;
}
int main(int argc,char**argv){
    if(argc!=4 && argc!=5 && argc!=6)return 2;
    std::ofstream members;if(argc==6)members.open(argv[5]);
    if(argc>=5){
        std::ifstream input(argv[4]);int d;std::array<int,3> q;
        while(input>>d>>q[0]>>q[1]>>q[2]){
            assert(d==19 || d==21);(d==19?maxima19:maxima21).insert(q);
        }
        assert(!maxima19.empty() && !maxima21.empty());useCertificates=true;
    }
    std::ifstream ledger(argv[2]);std::string line;std::getline(ledger,line);
    while(std::getline(ledger,line)){
        std::istringstream in(line);Histogram h{};for(int&v:h.n)in>>v;std::string rs;in>>h.m>>h.slack>>rs;
        std::replace(rs.begin(),rs.end(),',',' ');std::istringstream r(rs);int x;while(r>>x)h.red.push_back(x);
        assert(h.red.size());hosts.push_back(h);
        std::reverse(h.n.begin(),h.n.end());h.m=903-h.m;
        for(int&val:h.red)val=h.slack-val;
        std::reverse(h.red.begin(),h.red.end());hosts.push_back(h);
    }
    hostLists();A p={0,1,2,3};do{Six q{};for(int k=0;k<6;++k){int m=0;
        for(int i=0;i<4;++i)if(edges[k]>>i&1)m|=1<<p[i];
        q[k]=std::find(edges.begin(),edges.end(),m)-edges.begin();}
        group.push_back({p,q});
    }while(std::next_permutation(p.begin(),p.end()));
    std::ifstream frames(argv[1]);std::ofstream out(argv[3]);
    out<<"t0 t1 t2 t3 c01 c02 c03 c12 c13 c23 tables degree_supported joint_supported S1_sparse S1_dense\n";
    A t{};Six c{};std::array<long long,5> total{};int nf=0;
    while(frames>>t[0]>>t[1]>>t[2]>>t[3]){
        for(int&v:c)frames>>v;
        std::vector<A> stab;
        for(const auto&op:group){
            bool ok=true;for(int i=0;i<4;++i)ok&=t[op.p[i]]==t[i];
            for(int i=0;i<6;++i)ok&=c[op.e[i]]==c[i];
            if(ok)stab.push_back(op.p);
        }
        std::array<RootShape,4> rs{};A high{};high.fill(23);
        for(int i=0;i<4;++i){std::vector<int> light;std::array<int,3> mark{},deg{};int count=0;
            for(int j=0;j<4;++j)if(i!=j){int v=c[edgeIndex(i,j)];
                mark[count]=4*(v-1)+t[j]-1;deg[count++]=v;
                if(v>=10){rs[i].mate=j;rs[i].high=v;}else light.push_back(v);
                high[i]=std::min(high[i],18+v);
            }
            assert(light.size()==2);rs[i].low1=light[0];rs[i].low2=light[1];
            std::sort(mark.begin(),mark.end());std::sort(deg.begin(),deg.end());
            rs[i].possible19=maxima19.count(mark);rs[i].possible21=maxima21.count(deg);
        }
        std::array<int,5> row{};
        for(int k=0;k<625;++k){
            A d{};int kd=k;for(int i=3;i>=0;--i){d[i]=19+kd%5;kd/=5;}
            bool ok=true;for(int i=0;i<4;++i)ok&=d[i]<=high[i];
            if(!ok)continue;
            for(const auto&op:stab){A other={d[op[0]],d[op[1]],d[op[2]],d[op[3]]};if(other<d){ok=false;break;}}
            if(!ok)continue;
            auto x=invert(t,c,d);if(*std::min_element(x.begin(),x.end())<0)continue;
            ++row[0];if(cache[k].empty())continue;++row[1];
            auto caps=redBounds(d,rs);auto budget=localBudget(d,caps);auto u=build(d,x,rs);
            bool any=false,sparse=false,dense=false;
            for(const auto&h:cache[k]){
                if(any && !h.exceptional)continue;
                if(supported(h,d,caps,budget,u,x)){
                    any=true;if(h.exceptional){if(h.m==451)sparse=true;else dense=true;}
                }
            }
            row[2]+=any;row[3]+=sparse;row[4]+=dense;
            if(any && members.is_open()){for(auto n:t)members<<n<<' ';for(auto n:c)members<<n<<' ';members<<k<<'\n';}
        }
        if(!row[0])continue;
        ++nf;for(int i=0;i<5;++i)total[i]+=row[i];
        for(int v:t)out<<v<<' ';for(int v:c)out<<v<<' ';for(int v:row)out<<v<<' ';out<<'\n';
    }
    assert(total[0]==1735546);std::cout<<nf<<" frames, "<<hosts.size()<<" oriented histograms\n";
    for(auto v:total)std::cout<<v<<' ';std::cout<<'\n';
}
