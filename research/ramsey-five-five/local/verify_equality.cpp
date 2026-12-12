// Independently enumerate compatible pointed (23,24) Ramsey neighborhoods.
// Compile with C++20 and OpenMP. Uses exact integer operations and a full search.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Mask = std::uint64_t;
using Rows = std::array<Mask, 48>;
unsigned first(Mask bits) { return std::countr_zero(bits); }
Mask singleton(unsigned i) { return Mask{1} << i; }
void require(bool valid, const char* message) {
    if (!valid) throw std::runtime_error(message);
}
struct Graph {
    unsigned n, edges = 0;
    Rows neighbor{};
    Graph(const std::string& line, unsigned expected_n) : n(expected_n) {
        unsigned pairs = n * (n - 1) / 2;
        require(line.size() == 1 + (pairs + 5)/6 && static_cast<unsigned char>(line[0]) == 63+n, "graph6 size");
        unsigned position = 0;
        for (unsigned v = 0; v < n; ++v) for (unsigned u = 0; u < v; ++u) {
            unsigned digit = static_cast<unsigned char>(line[1+position/6])-63;
            require(digit<64,"graph6 character");
            if ((digit >> (5-position%6)) & 1) {
                neighbor[u] |= singleton(v); neighbor[v] |= singleton(u); ++edges;
            }
            ++position;
        }
        unsigned unused=(6-position%6)%6;
        require(((static_cast<unsigned char>(line.back())-63) & ((1u<<unused)-1))==0,"graph6 padding");
    }
    // An isomorphism preserves the multiset of degrees of a vertex's neighbors
    // inside the common link. Hash collisions only cause extra isomorphism tests.
    Mask signature(unsigned point) const {
        const Mask k = neighbor[point];
        std::array<unsigned,24> d{};
        for (Mask x=k; x; x&=x-1) d[first(x)]=std::popcount(neighbor[first(x)] & k);
        Mask sum=0;
        for (Mask x=k; x; x&=x-1) {
            unsigned v=first(x); Mask label=singleton(18);
            for (Mask y=neighbor[v]&k; y; y&=y-1) {
                require(d[first(y)]<=4,"invalid triangle-free Ramsey link");
                label+=singleton(3*d[first(y)]);
            }
            label=(label^(label>>30))*0xbf58476d1ce4e5b9ULL;
            label=(label^(label>>27))*0x94d049bb133111ebULL;
            sum+=label^(label>>31);
        }
        return sum;
    }
};
struct Partial {
    unsigned n; Rows red{}, blue{};
    void set(unsigned u,unsigned v,bool edge) {
        require(u!=v,"loop in gluing");
        auto& present=edge?red:blue; const auto& opposite=edge?blue:red;
        require(!(opposite[u]&singleton(v)),"inconsistent overlap");
        present[u]|=singleton(v); present[v]|=singleton(u);
    }
    static bool triangle(const Rows& color,Mask set) {
        for (Mask x=set;x;x&=x-1) {
            const Mask later=(x&(x-1))&color[first(x)];
            for (Mask y=later;y;y&=y-1) if (color[first(y)]&(y&(y-1))) return true;
        }
        return false;
    }
    bool contradictory() const {
        for (const Rows* color : {&red,&blue}) for (unsigned u=0;u<n;++u) {
            if (std::popcount((*color)[u])>24) return true;
            for (Mask x=(*color)[u]&~(singleton(u+1)-1);x;x&=x-1) {
                Mask common=(*color)[u]&(*color)[first(x)];
                if (std::popcount(common)>13 || triangle(*color,common)) return true;
            }
        }
        return false;
    }
    // Returns the propagation round that contradicted the alignment, or zero
    // if the current propagation test left it open. All assignments belonging
    // to one round are computed from the same earlier partial graph.
    unsigned refute() {
        unsigned round=0;
        while (true) {
            ++round;
            std::array<Mask,48> reds{},blues{}; unsigned changes=0;
            for (unsigned u=0;u<n;++u) {
                Mask unknown=((singleton(n)-1)^(singleton(u+1)-1))&~(red[u]|blue[u]);
                for (;unknown;unknown&=unknown-1) {
                    unsigned v=first(unknown);
                    auto forbidden=[&](const Rows& color) {
                        const Mask common=color[u]&color[v];
                        return std::popcount(color[u])>=24 || std::popcount(color[v])>=24 ||
                               std::popcount(common)>13 || triangle(color,common);
                    };
                    bool forbid_red=forbidden(red),forbid_blue=forbidden(blue);
                    if (forbid_red && forbid_blue) return round;
                    if (forbid_red || forbid_blue) { (forbid_red?blues:reds)[u]|=singleton(v); ++changes; }
                }
            }
            if (changes==0) {
                int best=-1; unsigned first_vertex=0,second_vertex=0;
                for(unsigned u=0;u<n;++u) {
                    Mask unknown=((singleton(n)-1)^(singleton(u+1)-1))&~(red[u]|blue[u]);
                    for(;unknown;unknown&=unknown-1) {
                        unsigned v=first(unknown);
                        int score=std::popcount(red[u]&red[v])+std::popcount(blue[u]&blue[v]);
                        if(score>best){best=score;first_vertex=u;second_vertex=v;}
                    }
                }
                if(best<0)return 0;
                for(bool edge:{false,true}) {
                    Partial child=*this;child.set(first_vertex,second_vertex,edge);
                    if(!child.contradictory() && child.refute()==0)return 0;
                }
                return 63;
            }
            for (unsigned u=0;u<n;++u) {
                for (Mask m=reds[u];m;m&=m-1) set(u,first(m),true);
                for (Mask m=blues[u];m;m&=m-1) set(u,first(m),false);
            }
            if (contradictory()) return round;
        }
    }
};
#include <omp.h>
#include <filesystem>
#include <numeric>
#include <tuple>

using LocalMask = std::uint32_t;
using Labels = std::array<unsigned char,13>;
struct Core {
    unsigned size=0;
    Labels original{};
    std::array<LocalMask,13> red{};
    explicit Core(const Graph& graph,unsigned root) {
        for(Mask x=graph.neighbor[root];x;x&=x-1) {
            require(size<original.size(),"marked root exceeds the edge codegree limit");
            original[size++]=first(x);
        }
        for(unsigned i=0;i<size;++i) for(unsigned j=0;j<size;++j)
            if(graph.neighbor[original[i]]&singleton(original[j])) red[i]|=LocalMask{1}<<j;
    }
};
struct Domains {
    const Core& source;
    const Core& target;
    Labels image{};
    using Possible=std::array<LocalMask,13>;
    template<class Visit>
    bool search(LocalMask rest, Possible possible, Visit& visit) {
        if(!rest)return visit(image);
        unsigned i=first(rest);int shortest=std::popcount(possible[i]);
        for(LocalMask x=rest;x;x&=x-1){unsigned j=first(x);int count=std::popcount(possible[j]);if(count<shortest){shortest=count;i=j;}}
        if(!shortest)return false;
        LocalMask after=rest^(LocalMask{1}<<i);
        for(LocalMask x=possible[i];x;x&=x-1){
            unsigned j=first(x);LocalMask bit=LocalMask{1}<<j;Possible next=possible;
            for(LocalMask y=after;y;y&=y-1){
                unsigned h=first(y); LocalMask compatible=(source.red[i]>>h&1)?target.red[j]:~target.red[j];
                next[h]&=compatible&~bit;
            }
            image[i]=j;
            if(search(after,next,visit))return true;
        }
        return false;
    }
    template<class Visit> bool all(Visit& visit) {
        if(source.size!=target.size)return false;
        Possible possible{};
        for(unsigned i=0;i<source.size;++i)for(unsigned j=0;j<target.size;++j)
            if(std::popcount(source.red[i])==std::popcount(target.red[j]))possible[i]|=LocalMask{1}<<j;
        return search((LocalMask{1}<<source.size)-1,possible,visit);
    }
};
struct LeftPoint {
    unsigned index{},point{},size{};
    Labels iso{};
    Labels overlap{};
    std::array<unsigned char,18> vertices{};
    std::array<LocalMask,18> type{};
    std::vector<std::pair<unsigned char,unsigned char>> edges;
    std::vector<std::array<unsigned char,3>> triangles;
};
struct Family {
    Core model;
    std::vector<LocalMask> independent_triples;
    std::vector<std::vector<unsigned char>> missed;
    std::vector<LeftPoint> points;
    explicit Family(const Core& core):model(core),missed(LocalMask{1}<<core.size) {
        for(unsigned i=0;i<core.size;++i)for(unsigned j=0;j<i;++j)for(unsigned h=0;h<j;++h)
            if(!(core.red[i]&(singleton(j)|singleton(h))) && !(core.red[j]&singleton(h)))
                independent_triples.push_back(singleton(i)|singleton(j)|singleton(h));
        require(independent_triples.size()<256,"independent-triple count exceeds storage");
        for(unsigned m=0;m<missed.size();++m)for(unsigned i=0;i<independent_triples.size();++i)
            if(!(m&independent_triples[i]))missed[m].push_back(i);
    }
};
class Inventory {
public:
    std::vector<Graph> graphs;
    std::unordered_map<Mask,std::vector<Family>> families;
    Inventory(const char* file,unsigned edges) {
        std::ifstream in(file);require(bool(in),"open order-23 catalogue");std::string line;
        while(std::getline(in,line)){graphs.emplace_back(line,23);require(graphs.back().edges==edges,"order-23 edge count");}
        require((edges==101&&graphs.size()==1)||(edges==102&&graphs.size()==76)||(edges==103&&graphs.size()==4424),"order-23 layer length");
        for(unsigned index=0;index<graphs.size();++index)for(unsigned root=0;root<23;++root)add(index,root);
    }
private:
    void add(unsigned index,unsigned root) {
        const Graph& graph=graphs[index];Core core(graph,root);
        auto& bucket=families[graph.signature(root)];Labels iso{};Family* selected=nullptr;
        auto keep=[&](Labels& map){iso=map;return true;};
        for(auto& f:bucket)if(Domains{core,f.model}.all(keep)){selected=&f;break;}
        if(!selected){bucket.emplace_back(core);selected=&bucket.back();for(unsigned i=0;i<core.size;++i)iso[i]=i;}
        LeftPoint p;p.index=index;p.point=root;p.iso=iso;p.overlap=core.original;
        for(unsigned i=0;i<23;++i)if(i!=root && !(graph.neighbor[root]&singleton(i)))p.vertices[p.size++]=i;
        for(unsigned i=0;i<p.size;++i){
            for(unsigned k=0;k<core.size;++k)if(graph.neighbor[p.vertices[i]]&singleton(core.original[k]))p.type[i]|=LocalMask{1}<<iso[k];
            for(unsigned j=0;j<i;++j){
                if(!(graph.neighbor[p.vertices[i]]&singleton(p.vertices[j])))continue;
                p.edges.emplace_back(i,j);
                for(unsigned h=0;h<j;++h)if(graph.neighbor[p.vertices[h]]&singleton(p.vertices[i]))
                    if(graph.neighbor[p.vertices[h]]&singleton(p.vertices[j]))p.triangles.push_back({(unsigned char)i,(unsigned char)j,(unsigned char)h});
            }
        }
        // Earlier tested edges have more independent triples available to force red crossings.
        auto strength=[&](auto edge){return selected->missed[p.type[edge.first]].size()+selected->missed[p.type[edge.second]].size();};
        std::stable_sort(p.edges.begin(),p.edges.end(),[&](auto e,auto f){return strength(e)>strength(f);});
        selected->points.push_back(std::move(p));
    }
};
struct Tally {std::uint64_t alignments=0,full_tests=0,accepted=0;};
struct RightSide {
    const Graph& right;
    unsigned point,index;
    const Core& core;
    const Family& family;
    const Inventory& left_catalog;
    Labels right_to_reference,reference_to_right{};
    std::array<unsigned char,24> packed_to_original{};
    std::array<LocalMask,24> red{};
    std::vector<LocalMask> triple_rows;
    std::array<LocalMask,8192> red_row{};
    static constexpr LocalMask uncomputed=~LocalMask{0};
    RightSide(const Graph& graph,unsigned point_id,unsigned record,const Core& c,const Family& f,const Inventory& left,const Labels& iso)
        :right(graph),point(point_id),index(record),core(c),family(f),left_catalog(left),right_to_reference(iso),triple_rows(f.independent_triples.size()) {
        unsigned n=core.size;
        for(unsigned i=0;i<core.size;++i){reference_to_right[iso[i]]=core.original[i];packed_to_original[iso[i]]=core.original[i];}
        for(unsigned i=0;i<right.n;++i)if(i!=point&&!(right.neighbor[point]&singleton(i)))packed_to_original[n++]=i;
        require(n==23,"right side packing");
        for(unsigned i=0;i<n;++i)for(unsigned j=0;j<n;++j)
            if(right.neighbor[packed_to_original[i]]&singleton(packed_to_original[j]))red[i]|=LocalMask{1}<<j;
        for(unsigned j=0;j<triple_rows.size();++j)for(unsigned i=core.size;i<n;++i)
            if(!(red[i]&family.independent_triples[j]))triple_rows[j]|=LocalMask{1}<<i;
        std::fill_n(red_row.begin(),LocalMask{1}<<core.size,uncomputed);
    }
    // A private left vertex has its known red neighbors in the common link.
    // Every private right vertex blue to a missed independent triple is also
    // forced red, since the two vertices plus that triple otherwise form a blue five.
    LocalMask forced(LocalMask type) {
        LocalMask& value=red_row[type];if(value!=uncomputed)return value;
        value=type;for(unsigned t:family.missed[type])value|=triple_rows[t];return value;
    }
    bool triangle(LocalMask set) const {
        for(LocalMask x=set;x;x&=x-1)for(LocalMask y=(x&(x-1))&red[first(x)];y;y&=y-1)
            if((y&(y-1))&red[first(y)])return true;
        return false;
    }
    bool edge(LocalMask set) const {for(LocalMask x=set;x;x&=x-1)if((x&(x-1))&red[first(x)])return true;return false;}
    bool immediately_impossible(const LeftPoint& p) {
        for(auto [a,b]:p.edges)if(triangle(forced(p.type[a])&forced(p.type[b])))return true;
        for(auto t:p.triangles)if(edge(forced(p.type[t[0]])&forced(p.type[t[1]])&forced(p.type[t[2]])))return true;
        return false;
    }
    void test(const LeftPoint& p,Tally& tally,std::ostream& out) {
        ++tally.alignments;if(immediately_impossible(p))return;++tally.full_tests;
        const Graph& left=left_catalog.graphs[p.index];unsigned n=left.n+1;
        std::array<unsigned,24> right_label{};right_label[point]=left.n;
        for(unsigned i=0;i<core.size;++i)right_label[reference_to_right[p.iso[i]]]=p.overlap[i];
        for(unsigned i=0;i<right.n;++i)if(i!=point&&!(right.neighbor[point]&singleton(i)))right_label[i]=n++;
        Partial merged{n};
        for(unsigned i=0;i<left.n;++i){merged.set(i,left.n,true);for(unsigned j=0;j<i;++j)merged.set(i,j,left.neighbor[i]&singleton(j));}
        for(unsigned i=0;i<right.n;++i){merged.set(right_label[i],p.point,true);for(unsigned j=0;j<i;++j)merged.set(right_label[i],right_label[j],right.neighbor[i]&singleton(j));}
        if(merged.refute())return;
        ++tally.accepted;out<<p.index+1<<' '<<p.point<<' '<<index<<' '<<point<<' '<<core.size;
        for(unsigned i=0;i<core.size;++i)out<<' '<<unsigned(reference_to_right[p.iso[i]]);
        out<<'\n';
    }
};
int main(int argc,char** argv) {
    require(argc==6,"verify_equality r4523.E.g6 r45_24.g6 E threads output_prefix");
    unsigned edges=std::stoul(argv[3]),threads=std::stoul(argv[4]);require(threads>0&&threads<257,"invalid thread count");
    const Inventory targets(argv[1],edges);std::ifstream input(argv[2]);require(bool(input),"open order-24 catalogue");
    std::vector<std::string> lines;std::string line;while(std::getline(input,line))lines.push_back(line);require(lines.size()==352366,"order-24 catalogue count");
    std::vector<Tally> tally(threads);omp_set_num_threads(threads);std::string prefix=argv[5];
    #pragma omp parallel
    {
        unsigned thread=omp_get_thread_num();std::ofstream out(prefix+"-"+std::to_string(thread)+".tsv");require(bool(out),"open alignment output");
        #pragma omp for schedule(dynamic,16)
        for(unsigned index=0;index<lines.size();++index){
            Graph right(lines[index],24);
            for(unsigned point=0;point<right.n;++point){
                auto it=targets.families.find(right.signature(point));if(it==targets.families.end())continue;Core core(right,point);
                for(const Family& family:it->second){
                    auto visit=[&](Labels& map){RightSide side(right,point,index+1,core,family,targets,map);for(const LeftPoint& p:family.points)side.test(p,tally[thread],out);return false;};
                    Domains{core,family.model}.all(visit);
                }
            }
        }
    }
    Tally sum;for(auto t:tally){sum.alignments+=t.alignments;sum.full_tests+=t.full_tests;sum.accepted+=t.accepted;}
    std::cout<<"order-23 graphs "<<targets.graphs.size()<<", order-24 graphs "<<lines.size()<<", exact alignments "<<sum.alignments<<", full searches "<<sum.full_tests<<", satisfiable "<<sum.accepted<<'\n';
}
