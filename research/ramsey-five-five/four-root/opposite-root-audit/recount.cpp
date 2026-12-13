// Independent reconstruction using exact exterior cells, complete subset orbits,
// and prefix sums of ambient degrees at the three threshold levels of each weight.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using Four=array<int,4>; using Five=array<int,5>; using Cell=array<int,16>;
using Three=array<int,3>; using Counts=array<long long,5>;
constexpr Five M={90,96,100,105,110};
constexpr array<int,6> pairs={3,5,9,6,10,12};
const int pc[16]={0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4};
int choose2(int n){return n*(n-1)/2;}
int degreecode(Four x){int n=0;for(int d:x)n=5*n+d-19;return n;}
Four degrees(int n){Four result;for(int j=3;j>=0;--j){result[j]=19+n%5;n/=5;}return result;}
struct InputHist {Five counts;int m,loss,allowed;};
struct Exterior {
    int m,loss,allowed,unique;
    array<int,40> small{},big{};
};
vector<Exterior> exterior[625];
set<Three> flags[2];
long long singletonBoth=0;

void read_hosts(const char*path){
    ifstream in(path);string line;getline(in,line);vector<InputHist> all;
    while(getline(in,line)) {
        stringstream row(line);InputHist h;
        for(auto&v:h.counts)row>>v;
        string residues;row>>h.m>>h.loss>>residues;replace(residues.begin(),residues.end(),',',' ');
        stringstream rs(residues);vector<int> values;int v;while(rs>>v)values.push_back(v);
        assert(!values.empty()&&is_sorted(values.begin(),values.end()));
        int ds=0;for(int k=0;k<5;++k)ds+=(19+k)*h.counts[k];
        assert(ds==2*h.m&&accumulate(h.counts.begin(),h.counts.end(),0)==43);
        h.allowed=values.back();all.push_back(h);
        reverse(h.counts.begin(),h.counts.end());h.m=903-h.m;h.allowed=h.loss-values.front();all.push_back(h);
    }
    for(int code=0;code<625;++code){
        Four ds=degrees(code);for(auto h:all){
            int unique=h.counts[2]==42?(h.counts[1]?20:22):0;
            for(int d:ds)--h.counts[d-19];
            if(*min_element(h.counts.begin(),h.counts.end())<0)continue;
            Exterior e{h.m,h.loss,h.allowed,unique};vector<int> list;
            for(int i=0;i<5;++i)list.insert(list.end(),h.counts[i],19+i);
            assert(list.size()==39);
            for(int n=1;n<=39;++n){e.small[n]=e.small[n-1]+list[n-1];e.big[n]=e.big[n-1]+list[39-n];}
            exterior[code].push_back(e);
        }
        stable_sort(exterior[code].begin(),exterior[code].end(),[](auto&a,auto&b){return a.loss>b.loss;});
    }
    cerr<<"oriented histograms "<<all.size()<<"\n";
}
struct Frame {
    // exact populations for size 2 and 3, intersections for the inputs
    Cell fixed{},intersection{},threshold2{},threshold3{},firstAdjust{},eligibleFixed{};
    Four mate{},around{},maxd{},flags19{},flags21{},baseSingle{};
    vector<array<int,16>> symmetries;
    Frame(Four triples,array<int,6> codegree){
        for(int i=0;i<4;++i)intersection[15^(1<<i)]=triples[i]-1;
        for(int k=0;k<6;++k)intersection[pairs[k]]=codegree[k]-2;
        for(int s=1;s<15;++s){
            if(pc[s]==3)fixed[s]=intersection[s];
            if(pc[s]==2){fixed[s]=intersection[s];for(int i=0;i<4;++i)if(!(s&(1<<i)))fixed[s]-=intersection[s|(1<<i)];}
        }
        for(int i=0;i<4;++i){
            maxd[i]=23;Three deg{},label{};int index=0,heavycount=0;
            for(int j=0;j<4;++j)if(i!=j){
                int c=intersection[(1<<i)|(1<<j)]+2;
                if(c>=10){mate[i]=j;++heavycount;}
                around[i]+=c;maxd[i]=min(maxd[i],c+18);
                deg[index]=c;label[index]=4*(c-1)+triples[j]-1;++index;
            }
            assert(heavycount==1);
            sort(deg.begin(),deg.end());sort(label.begin(),label.end());
            flags19[i]=flags[0].empty()||flags[0].contains(label);
            flags21[i]=flags[1].empty()||flags[1].contains(deg);
            for(int p=0;p<15;++p)if(p&(1<<i))baseSingle[i]+=fixed[p];
        }
        for(int S=1;S<16;++S){
            int pairMoment=0,tripleMoment=0;
            for(int p=0;p<15;++p){
                if((p&S)==p){
                    if(pc[p]==2)pairMoment+=intersection[p];
                    if(pc[p]==3)tripleMoment+=intersection[p];
                }
                for(int i=0;i<4;++i)if((S&p&(1<<i))&&!(p&(1<<mate[i]))){eligibleFixed[S]+=fixed[p];break;}
            }
            // Count exterior vertices with multiplicity at least one, two, or three.
            // Any multiplicity four would complete the red five-clique.
            firstAdjust[S]=tripleMoment-pairMoment;
            threshold2[S]=pairMoment-2*tripleMoment;threshold3[S]=tripleMoment;
        }
        Four perm{0,1,2,3};
        do{
            Cell image{};bool preserve=true;
            for(int p=1;p<16;++p){
                for(int j=0;j<4;++j)if(p&(1<<j))image[p]|=1<<perm[j];
                if(intersection[p]!=intersection[image[p]])preserve=false;
            }
            if(preserve)symmetries.push_back(image);
        }while(next_permutation(perm.begin(),perm.end()));
    }
};
int singleton(const Exterior&h,const Four&d,const Four&cap,const Cell&x){
    int inside=-1;
    for(int i=0;i<4;++i)if(d[i]==h.unique)inside=i;
    for(int contacts=0;contacts<15;++contacts){
        if(inside<0&&!x[contacts])continue;
        if(inside>=0&&contacts!=(15^(1<<inside)))continue;
        bool all=true;
        for(int i=0;i<4;++i){
            int sum=21*d[i]+((contacts&(1<<i))?h.unique-21:0);
            int total=choose2(42-d[i])-h.m+sum;
            int blue=(i==inside&&h.unique==22)?95:M[23-d[i]];
            if(cap[i]+blue<total){all=false;break;}
        }
        if(all)return 1;
    }
    return 0;
}
struct Test {
    Cell first{},universal{},eligible{},requirements{},fixedMates{};Four cap{};
    int selectable=0;
    Test(const Frame&f,const Four&d,const Cell&x){
        for(int i=0;i<4;++i){
            int lim=(9*(d[i]-3)+12+f.around[i])/2;
            cap[i]=min(lim,M[d[i]-19]);
            if(d[i]==19&&!f.flags19[i])cap[i]=min(cap[i],89);
            if(d[i]==21&&!f.flags21[i])cap[i]=min(cap[i],99);
            if(d[i]<=20&&cap[i]==M[d[i]-19])selectable|=1<<i;
        }
        int totalDegree=accumulate(d.begin(),d.end(),0);
        for(int S=1;S<16;++S){
            first[S]=f.firstAdjust[S];eligible[S]=f.eligibleFixed[S];
            for(int i=0;i<4;++i)if(S&(1<<i)){
                first[S]+=d[i]-3;eligible[S]+=x[1<<i];
                fixedMates[S]+=d[f.mate[i]];
                universal[S]+=M[d[i]-19]+M[23-d[i]]-choose2(42-d[i])-(totalDegree-d[i]);
                requirements[S]+=M[d[i]-19]-cap[i];
            }
            assert(0<=f.threshold3[S]&&f.threshold3[S]<=f.threshold2[S]
                   &&f.threshold2[S]<=first[S]&&first[S]<=39);
        }
    }
    bool accepts(const Frame&f,const Exterior&h,const Four&d,const Cell&x)const{
        int room=h.allowed-requirements[15];if(room<0)return false;
        if(h.unique && !singleton(h,d,cap,x))return false;
        // Test the most possible maxima: a pool failing any of its subsets
        // cannot supply three disjoint externally located high neighbors per root.
        if(room<pc[selectable]){
            bool sufficient=false;bitset<16> bad;
            for(int s=selectable;s;s=(s-1)&selectable){
                int k=3*pc[s];bad[s]=eligible[s]<k||h.big[k]+fixedMates[s]<86*pc[s];
            }
            for(int choice=selectable;choice;choice=(choice-1)&selectable){
                if(pc[selectable^choice]>room)continue;
                bool good=true;
                for(int t=choice;t;t=(t-1)&choice)if(bad[t]){good=false;break;}
                if(good){sufficient=true;break;}
            }
            if(!sufficient)return false;
        }
        for(int s=15;s;--s){
            int a=first[s],b=f.threshold2[s],c=f.threshold3[s];
            int affine=universal[s]+pc[s]*h.m;
            int lower=affine-h.big[a]-h.big[b]-h.big[c];
            int upper=affine-h.small[a]-h.small[b]-h.small[c];
            if(lower>h.loss-requirements[15^s]||upper<requirements[s])return false;
        }
        return true;
    }
};
Counts solve(const Frame&f){
    Counts counts{};bitset<625> done;
    for(int k=0;k<625;++k){
        if(done[k])continue;Four d=degrees(k);
        for(const auto&image:f.symmetries){
            Four rest;for(int i=0;i<4;++i)rest[countr_zero((unsigned)image[1<<i])]=d[i];
            done.set(degreecode(rest));
        }
        Cell x=f.fixed;int n=39;
        for(int i=0;i<4;++i)x[1<<i]=d[i]-3-f.baseSingle[i];
        for(int s=1;s<15;++s)n-=x[s];x[0]=n;
        bool ok=*min_element(x.begin(),x.end())>=0;
        for(int i=0;i<4;++i)ok&=d[i]<=f.maxd[i];if(!ok)continue;
        ++counts[0];if(exterior[k].empty())continue;++counts[1];
        Test test(f,d,x);bool any=false,sparse=false,dense=false;
        for(auto&h:exterior[k]){
            if(!h.unique&&any)continue;
            if(test.accepts(f,h,d,x)){any=true;if(h.unique==20)sparse=true;if(h.unique==22)dense=true;}
        }
        counts[2]+=any;counts[3]+=sparse;counts[4]+=dense;singletonBoth+=sparse&&dense;
    }
    assert(done.count()==625);return counts;
}
int main(int argc,char**argv){
    assert(argc==4||argc==5);read_hosts(argv[2]);
    if(argc==5){ifstream input(argv[4]);int d;Three q;while(input>>d>>q[0]>>q[1]>>q[2])flags[d==21].insert(q);}
    ifstream src(argv[1]);ofstream out(argv[3]);Four t;array<int,6>c;Counts all{};int printed=0,read=0;
    out<<"t0 t1 t2 t3 c01 c02 c03 c12 c13 c23 tables degree_supported joint_supported S1_sparse S1_dense\n";
    while(src>>t[0]>>t[1]>>t[2]>>t[3]){
        ++read;for(auto&v:c)src>>v;Frame f(t,c);auto counts=solve(f);
        if(counts[0]){++printed;for(auto v:t)out<<v<<' ';for(auto v:c)out<<v<<' ';
            for(int n=0;n<5;++n){all[n]+=counts[n];out<<counts[n]<<' ';}out<<"\n";}
    }
    cout<<"read frames "<<read<<"; supported population frames "<<printed<<"\n";
    for(auto n:all)cout<<n<<' ';cout<<"\n";
    cout<<"S1 supported in both orientations "<<singletonBoth<<"; in at least one "<<all[3]+all[4]-singletonBoth<<"\n";
}
