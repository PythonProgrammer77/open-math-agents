// Exact reciprocal-quartet census, independent of the Python high-edge census.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using Mask=std::uint64_t;
using Table=std::array<std::array<int,42>,42>;
using Root=std::array<int,4>;
constexpr int N=42;
struct Counts {
    int edges=0,triangles=0,quartets=0,half_weighted=0,positive=0,positive_adjacent=0,
        positive_opposite=0,positive_three=0,highest=0,positive_t1=0,
        positive_tm2=0,positive_all_three=0;
    long long total_scaled=0;
};
Counts count(const std::array<Mask,N>& neighbors,long long denominator) {
    Counts out;
    Table c{},h{};
    std::vector<Root> roots;
    for(int u=0;u<N;++u) for(int v=u+1;v<N;++v) if(neighbors[u]>>v&1u) {
        ++out.edges;
        c[u][v]=std::popcount(neighbors[u]&neighbors[v]); out.triangles+=c[u][v];
        out.highest=std::max(out.highest,c[u][v]);
        for(auto bits=neighbors[u]&neighbors[v]&(~Mask(0)<<(v+1));bits;bits&=bits-1) {
            int x=std::countr_zero(bits);
            for(auto rem=neighbors[u]&neighbors[v]&neighbors[x]&(~Mask(0)<<(x+1));rem;rem&=rem-1) {
                int y=std::countr_zero(rem); Root r{u,v,x,y};
                for(int i=0;i<4;++i)for(int j=i+1;j<4;++j)++h[r[i]][r[j]];
                roots.push_back(r);
            }
        }
    }
    if(out.triangles%3)throw std::runtime_error("triangle divisibility");out.triangles/=3;
    out.quartets=roots.size();
    for(auto r:roots) {
        long long score=0, endpoint_score=0;
        int heavy=0,half=0;std::array<int,4>degree{};
        for(int i=0;i<4;++i)for(int j=i+1;j<4;++j) {
            int a=r[i],b=r[j];
            if(h[a][b]<=0 || denominator%h[a][b])throw std::runtime_error("bad multiplicity");
            score+=(2*c[a][b]-19)*(denominator/h[a][b]);
            int endpoint=std::popcount(neighbors[a])+std::popcount(neighbors[b])-42;
            endpoint_score+=endpoint*(denominator/h[a][b]);
            if(c[a][b]>=10){++heavy;++degree[i];++degree[j];}
            half+=(c[a][b]>=10)+(c[a][b]>=11);
        }
        out.half_weighted+=half>=3;
        bool t1=score-endpoint_score>0,tm2=score+2*endpoint_score>0;
        out.positive_t1+=t1;out.positive_tm2+=tm2;out.positive_all_three+=score>0&&t1&&tm2;
        out.total_scaled+=score;
        if(score>0){
            ++out.positive;
            if(*std::max_element(degree.begin(),degree.end())>=2)++out.positive_adjacent;
            else ++out.positive_opposite;
            out.positive_three+=heavy>=3;
            if(half<3)throw std::logic_error("positive quartet breaks coarse rule");
        }
    }
    long long independently=0;
    for(int a=0;a<N;++a)for(int b=a+1;b<N;++b)if(h[a][b])independently+=2*c[a][b]-19;
    if(independently*denominator!=out.total_scaled)throw std::logic_error("incidence mismatch");
    return out;
}
int main(int argc,char** argv) {
    if(argc!=2)return 2;
    std::ifstream input(argv[1]);std::string line;int row=0;
    long long scale=1;for(long long h=2;h<=26;++h)scale=std::lcm(scale,h);
    std::cout<<"id\tred_edges\ttriangles\tquartets\tcoarse\tred_positive\tblue_positive\tpositive\tpositive_adjacent\tpositive_opposite\tpositive_three_or_more\tcovered_signed_sum\tpositive_t1\tpositive_tminus2\tpositive_all_three\n";
    while(std::getline(input,line)){
        if(line.size()!=145||line[0]-63!=N)throw std::invalid_argument("graph6");
        std::array<Mask,N> red{},blue{};
        for(int v=1,bit=0;v<N;++v)for(int u=0;u<v;++u,++bit){
            auto& graph=(((line[1+bit/6]-63)>>(5-bit%6))&1)?red:blue;
            graph[u]|=Mask(1)<<v;graph[v]|=Mask(1)<<u;
        }
        auto a=count(red,scale),b=count(blue,scale);
        std::cout<<++row<<'\t'<<a.edges<<'\t'<<a.triangles+b.triangles<<'\t'<<a.quartets+b.quartets
                 <<'\t'<<a.half_weighted+b.half_weighted<<'\t'<<a.positive<<'\t'<<b.positive
                 <<'\t'<<a.positive+b.positive<<'\t'<<a.positive_adjacent+b.positive_adjacent
                 <<'\t'<<a.positive_opposite+b.positive_opposite<<'\t'<<a.positive_three+b.positive_three
                 <<'\t'<<(a.total_scaled+b.total_scaled)/scale<<'\t'<<a.positive_t1+b.positive_t1
                 <<'\t'<<a.positive_tm2+b.positive_tm2<<'\t'<<a.positive_all_three+b.positive_all_three<<'\n';
    }
    if(row!=328)throw std::runtime_error("incomplete controls");
}
