// Integer interval propagation with exact disjunctive link blocks. Tests a
// necessary system. An unresolved row does not assert graph existence.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using A4=std::array<int,4>;
using A6=std::array<int,6>;
using Profile=std::array<int,5>; // h, PP, PX, PY, XY
const A6 em={3,5,9,6,10,12};
using CellProfile=std::array<int,20>;
std::map<int,std::vector<CellProfile>> cells_by_size;
long long denom=1;
std::map<std::array<int,3>,std::vector<Profile>> profiles;
int binom2(int n){return n*(n-1)/2;}
int size(int x){return std::popcount(static_cast<unsigned>(x));}
int R(int a,int b){
    static const int tab[6][6]={{},{0,1,1,1,1,1},{0,1,2,3,4,5},{0,1,3,6,9,14},
                              {0,1,4,9,18,25},{0,1,5,14,25,46}};
    return std::min(a,b)<=1?1:tab[a][b];
}
int turan(int n,int r){
    if(r<=1)return 0;
    int e=binom2(n);for(int j=0;j<r-1;++j)e-=binom2((n+j)/(r-1));return e;
}
int pack(int n,int k,int other){
    int threshold=R(k,other);return n<threshold?0:1+(n-threshold)/k;
}
struct Bound {int low=0,high=0;};
struct Term {int var,coef;};
struct Row {std::vector<Term> terms;int low,high;};
struct Link {int c;std::array<int,4> vars;std::vector<Profile> domain;};

struct System{
    int d;
    std::array<int,16> n{};
    std::array<std::array<int,15>,15> id{};
    std::vector<std::pair<int,int>> pairs;
    std::vector<Bound> bounds;
    std::vector<Row> equations;
    std::vector<Link> links;
    std::array<std::vector<CellProfile>,15> cell_domains;
    int deduced=0;
    System(int degree,A4 t,A6 c):d(degree){
        n[0]=39;
        for(int i=0;i<4;++i){n[1<<i]=d-3;n[15^(1<<i)]=t[i]-1;}
        for(int i=0;i<6;++i)n[em[i]]=c[i]-2;
        for(int i=0;i<4;++i)for(int p=0;p<16;++p)if(!(p>>i&1))n[p]-=n[p|1<<i];
        assert(*std::min_element(n.begin(),n.end())>=0);
        for(int p=0;p<15;++p)for(int q=p;q<15;++q){
            int k=bounds.size();id[p][q]=id[q][p]=k;pairs.emplace_back(p,q);
            const int possible=(p==q?binom2(n[p]):n[p]*n[q]);
            int lo=0,hi=possible;
            if(p==q){
                lo=possible-turan(n[p],4);hi=turan(n[p],5-size(p));
            }else{
                // Every product of disjoint red cliques needs a blue crossing,
                // and conversely. All classes have an opposite shared blue root internally.
                for(int a=1;a<=4;++a)for(int b=1;b<=4;++b){
                    if(a+b+size(p&q)>=5)
                        hi=std::min(hi,possible-pack(n[p],a,4)*pack(n[q],b,4));
                    if(a+b+int((p|q)!=15)>=5)
                        lo=std::max(lo,pack(n[p],a,5-size(p))*pack(n[q],b,5-size(q)));
                }
            }
            bounds.push_back({lo,hi});
        }
        for(int p=0;p<15;++p)if(n[p] && n[p]<=9 && !cells_by_size.empty())
            for(const CellProfile& cp:cells_by_size.at(n[p]))
                if(cp[1]+size(p)<=4)cell_domains[p].push_back(cp);
        for(int i=0;i<6;++i){
            const int mask=em[i];std::vector<int> others;
            for(int j=0;j<4;++j)if(!(mask>>j&1))others.push_back(j);
            int x=15^(1<<others[1]),y=15^(1<<others[0]);
            links.push_back({c[i],{id[mask][mask],id[mask][x],id[mask][y],id[x][y]},
                profiles.at({c[i],t[others[1]],t[others[0]]})});
        }
        auto induced=[&](int subset,int lo,int hi){
            Row r{{},lo,hi};
            for(unsigned k=0;k<pairs.size();++k){
                auto [p,q]=pairs[k];
                if(bounds[k].high && (subset>>p&1) && (subset>>q&1))r.terms.push_back({(int)k,1});
            }
            equations.push_back(r);
        };
        auto star=[&](int p,int subset,int lo,int hi){
            Row r{{},lo,hi};
            for(int q=0;q<15;++q)if((subset>>q&1) && bounds[id[p][q]].high)
                r.terms.push_back({id[p][q],1+(q==p)});
            equations.push_back(r);
        };
        const int emin[7]={50,57,68,77,88,101,116},emax[7]={85,92,100,107,114,122,132};
        for(int i=0;i<4;++i){
            int red=0,blue=0,constant=3;
            for(int p=0;p<15;++p){
                if(p>>i&1){red|=1<<p;constant+=(size(p)-1)*n[p];}
                else blue|=1<<p;
            }
            induced(red,emin[d-18]-constant,emax[d-18]-constant);
            induced(blue,binom2(42-d)-emax[24-d],binom2(42-d)-emin[24-d]);
        }
        for(int p=0;p<15;++p)if(n[p]){
            int total=n[p]*(d-size(p));star(p,32767,total,total);
            for(int q=p+1;q<15;++q)if(n[q]){
                int s=n[p]+n[q],ar=5-size(p&q),bb=5-int((p|q)!=15);
                induced((1<<p)|(1<<q),binom2(s)-turan(s,bb),turan(s,ar));
            }
        }
        for(int I=0;I<16;++I)for(int J=0;J<16;++J)if(!(I&J)){
            int U=0,s=0;for(int q=0;q<15;++q)if((q&I)==I && !(q&J)){U|=1<<q;s+=n[q];}
            int rs=5-size(I),bs=5-int(bool(J));
            induced(U,binom2(s)-turan(s,bs),turan(s,rs));
            for(int p=0;p<15;++p)if(n[p]){
                int a=std::max(size(I),1+size(I&p));
                int red=R(5-a,bs)-1;
                int blue=R(rs,4-int(bool(J&~p)))-1;
                if(!J){red-=size(p&~I);blue-=size(15&~(I|p));}
                int avail=s-((U>>p)&1);
                int lo=std::max(0,avail-blue),hi=std::min(avail,red);
                if(lo || hi<avail)star(p,U,n[p]*lo,n[p]*hi);
            }
        }
    }
    long long score(const Link& L,const Profile& b){return (2*L.c-19)*(denom/b[0]);}
    int verify(){
        int iter=0;
        for(;;){
            ++iter;bool changed=false;
            for(const auto& b:bounds)if(b.low>b.high)return -1;
            for(int p=0;p<15;++p)if(n[p]>0 && n[p]<=9 && !cells_by_size.empty()){
                auto& dom=cell_domains[p];auto old=dom.size();
                std::erase_if(dom,[&](const CellProfile& h){
                    auto b=bounds[id[p][p]];if(h[3]<b.low||h[3]>b.high)return true;
                    for(int q=0;q<15;++q)if(q!=p && n[q]){
                        int j=4+4*size(p&q)+2*((p|q)!=15);
                        auto v=bounds[id[p][q]];
                        if(h[j]*n[q]>v.high || h[j+1]*n[q]<v.low)return true;
                    }
                    return false;
                });
                if(dom.empty())return -5;
                changed|=old!=dom.size();
                for(int q=0;q<15;++q)if(n[q]){
                    int mn=1000,mx=-1;
                    for(const CellProfile& h:dom){
                        int j=4+4*size(p&q)+2*((p|q)!=15);
                        mn=std::min(mn,p==q?h[3]:n[q]*h[j]);
                        mx=std::max(mx,p==q?h[3]:n[q]*h[j+1]);
                    }
                    auto& v=bounds[id[p][q]];changed|=mn>v.low||mx<v.high;
                    v.low=std::max(v.low,mn);v.high=std::min(v.high,mx);
                }
            }
            std::array<long long,6> maxscore{};
            for(auto& L:links){
                auto old=L.domain.size();
                std::erase_if(L.domain,[&](const Profile& v){
                    for(int j=0;j<4;++j){auto b=bounds[L.vars[j]];if(v[j+1]<b.low||v[j+1]>b.high)return true;}return false;
                });
                if(L.domain.empty())return -2;
                changed|=old!=L.domain.size();
                auto& best=maxscore[&L-links.data()];best=-(1LL<<60);
                for(auto& v:L.domain)best=std::max(best,score(L,v));
            }
            auto sum=std::accumulate(maxscore.begin(),maxscore.end(),0LL);
            if(sum*2881<129*denom)return -3;
            for(auto& L:links){
                long long other=sum-maxscore[&L-links.data()];
                auto old=L.domain.size();
                std::erase_if(L.domain,[&](const Profile& v){return (other+score(L,v))*2881<129*denom;});
                changed|=old!=L.domain.size();
                for(int i=0;i<4;++i){
                    int lo=1000,hi=-1;for(auto& v:L.domain){lo=std::min(lo,v[i+1]);hi=std::max(hi,v[i+1]);}
                    auto& b=bounds[L.vars[i]];changed|=lo>b.low||hi<b.high;
                    b.low=std::max(b.low,lo);b.high=std::min(b.high,hi);
                }
            }
            for(auto& r:equations){
                int low=0,high=0;
                for(auto [k,z]:r.terms){low+=z*bounds[k].low;high+=z*bounds[k].high;}
                if(low>r.high || high<r.low)return -4;
                for(auto [k,z]:r.terms){
                    auto& b=bounds[k];
                    int needlow=r.low-(high-z*b.high),canhigh=r.high-(low-z*b.low);
                    int lo=needlow<=0?0:(needlow+z-1)/z,hi=canhigh/z;
                    changed|=lo>b.low||hi<b.high;b.low=std::max(b.low,lo);b.high=std::min(b.high,hi);
                }
            }
            if(!changed){deduced=iter;return 0;}
        }
    }
};
int main(int argc,char**argv){
    if(argc!=3 && argc!=4)return 1;
    if(argc==4){std::ifstream input(argv[3]);std::string head;std::getline(input,head);
        CellProfile cp;while(input>>cp[0]){for(int j=1;j<20;++j)input>>cp[j];cells_by_size[cp[0]].push_back(cp);}}
    std::ifstream links(argv[1]),cases(argv[2]);
    std::string s;std::getline(links,s);std::getline(cases,s);
    int c,a,b,h,pp,px,py,xy;
    while(links>>c>>a>>b>>h>>pp>>px>>py>>xy){
        profiles[{c,a,b}].push_back({h,pp,px,py,xy});denom=std::lcm(denom,(long long)h);
    }
    int n=0,d;std::map<std::pair<int,int>,int> counts;
    std::cout<<"degree t0 t1 t2 t3 c01 c02 c03 c12 c13 c23 status\n";
    while(cases>>d){
        A4 t;A6 c;for(auto& x:t)cases>>x;for(auto& x:c)cases>>x;
        System system(d,t,c);int status=system.verify();++counts[{d,status}];++n;
        std::cout<<d;for(int x:t)std::cout<<' '<<x;for(int x:c)std::cout<<' '<<x;
        std::cout<<' '<<(status?status:system.deduced)<<'\n';
    }
    for(auto [k,v]:counts)std::cerr<<k.first<<' '<<k.second<<' '<<v<<'\n';
    std::cerr<<"total "<<n<<'\n';
}
