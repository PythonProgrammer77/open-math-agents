// Exhaustively check whether an edge can join a marked order-23 neighborhood
// to any member of the order-24 catalogue. No SAT solver or graph library.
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
struct Count { std::uint64_t aligned=0,open=0; std::array<std::uint64_t,64> rounds{}; };
struct Test {
    const Graph& left; unsigned a; const Graph& right; unsigned b;
    Count& count; std::array<unsigned,24> image{}; Mask common_left,common_right;
    Test(const Graph& g,unsigned p,const Graph& h,unsigned q,Count& result)
        :left(g),a(p),right(h),b(q),count(result),common_left(g.neighbor[p]),common_right(h.neighbor[q]) {}
    void check() {
        // Retain all left labels. The root with neighborhood 'left' gets label
        // left.n; a is the other root and has neighborhood 'right'.
        std::array<unsigned,24> right_label{}; right_label[b]=left.n;
        for (Mask y=common_right;y;y&=y-1) right_label[first(y)]=image[first(y)];
        unsigned order=left.n+1;
        for (unsigned y=0;y<right.n;++y) if (y!=b && !(common_right&singleton(y))) right_label[y]=order++;
        Partial union_graph{order};
        for (unsigned i=0;i<left.n;++i) {
            union_graph.set(i,left.n,true);
            for (unsigned j=0;j<i;++j) union_graph.set(i,j,left.neighbor[i]&singleton(j));
        }
        for (unsigned i=0;i<right.n;++i) {
            union_graph.set(right_label[i],a,true);
            for (unsigned j=0;j<i;++j) union_graph.set(right_label[i],right_label[j],right.neighbor[i]&singleton(j));
        }
        ++count.aligned;
        unsigned rounds=union_graph.refute(); require(rounds<count.rounds.size(),"round limit");
        ++count.rounds[rounds]; if (!rounds) ++count.open;
    }
    void enumerate(Mask right_todo,Mask left_free) {
        if (!right_todo) { check();return; }
        unsigned y=first(right_todo);
        unsigned degree=std::popcount(right.neighbor[y]&common_right);
        for (Mask possible=left_free;possible;possible&=possible-1) {
            unsigned x=first(possible);
            if (std::popcount(left.neighbor[x]&common_left)!=static_cast<int>(degree)) continue;
            bool matches=true;
            for (Mask fixed=common_right^right_todo;fixed;fixed&=fixed-1) {
                unsigned yy=first(fixed);
                if (bool(right.neighbor[y]&singleton(yy))!=bool(left.neighbor[x]&singleton(image[yy]))) {matches=false;break;}
            }
            if (matches) { image[y]=x;enumerate(right_todo^singleton(y),left_free^singleton(x)); }
        }
    }
};
int main(int argc,char** argv) {
    require(argc==4 || argc==6,"verify_mixed r4523.E.g6 r45_24.g6 E [shards shard]");
    unsigned e=std::stoul(argv[3]),shards=argc==6?std::stoul(argv[4]):1,shard=argc==6?std::stoul(argv[5]):0;
    require(shards && shard<shards,"bad shard parameters");
    std::ifstream lf(argv[1]),rf(argv[2]);require(bool(lf)&&bool(rf),"open catalogs");
    std::vector<Graph> targets;std::string line;
    while(std::getline(lf,line)) {targets.emplace_back(line,23); require(targets.back().edges==e,"wrong target edge count");}
    require(!targets.empty(),"empty target catalogue");
    if(e==101)require(targets.size()==1,"wrong size of order-23 minimum layer");
    if(e==102)require(targets.size()==76,"wrong size of second layer");
    struct Point {unsigned graph,vertex;};std::unordered_map<Mask,std::vector<Point>> index;
    for(unsigned t=0;t<targets.size();++t) if(t%shards==shard) for(unsigned a=0;a<23;++a) index[targets[t].signature(a)].push_back({t,a});
    Count total;std::uint64_t right_count=0, candidates=0;
    while(std::getline(rf,line)) {
        ++right_count;Graph right(line,24);
        for(unsigned b=0;b<24;++b) {
            auto it=index.find(right.signature(b));if(it==index.end())continue;
            for(Point p:it->second) {
                const Graph& left=targets[p.graph];++candidates;
                Test test(left,p.vertex,right,b,total);
                if(std::popcount(test.common_right)==std::popcount(test.common_left)) test.enumerate(test.common_right,test.common_left);
            }
        }
    }
    require(right_count==352366,"incomplete order-24 catalogue");
    std::cout<<"order-23 graphs "<<targets.size()<<", shard "<<shard+1<<'/'<<shards<<", order-24 graphs "<<right_count<<", fingerprint matches "<<candidates<<", isomorphisms "<<total.aligned<<", open "<<total.open<<'\n';
    for(unsigned i=1;i<63;++i)if(total.rounds[i])std::cout<<"round "<<i<<' '<<total.rounds[i]<<'\n';
    if(total.rounds[63]) std::cout<<"branching "<<total.rounds[63]<<'\n';
    return total.open?1:0;
}
