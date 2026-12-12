#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

using Mask = std::uint64_t;
using Adjacency = std::array<Mask, 44>;

static Mask bit(int i) { return Mask{1} << i; }
static Mask first(int n) { return bit(n) - 1; }
static int index(Mask nonzero) { return std::countr_zero(nonzero); }
static int size(Mask set) { return std::popcount(set); }

struct Graph {
    int n{};
    Adjacency edge{};
};

static Graph graph6(const std::string& word) {
    Graph graph;
    graph.n = word.at(0) - 63;
    const int pairs = graph.n * (graph.n - 1) / 2;
    if (graph.n <= 0 || graph.n > 43 || word.size() != std::size_t(1 + (pairs + 5) / 6)) std::abort();
    int position = 0;
    for (int j = 0; j < graph.n; ++j) {
        for (int i = 0; i < j; ++i, ++position) {
            const int digit = word.at(1 + position / 6) - 63;
            if (digit < 0 || digit > 63) std::abort();
            if ((digit >> (5 - position % 6)) & 1) {
                graph.edge[i] |= bit(j);
                graph.edge[j] |= bit(i);
            }
        }
    }
    return graph;
}

struct Partial {
    int n{};
    Adjacency red{}, blue{};
    void set(int i, int j, bool color) {
        if (i == j || ((color ? blue : red)[i] & bit(j))) std::abort();
        auto& rows = color ? red : blue;
        rows[i] |= bit(j);
        rows[j] |= bit(i);
    }

    // A monochromatic vertex, edge, triangle, or four-clique has at most
    // 24, 13, 4, or 0 common neighbours in its colour.
    static bool forbidden(const Adjacency& a, int i, int j) {
        const Mask common = a[i] & a[j];
        if (size(a[i]) >= 24 || size(a[j]) >= 24 || size(common) > 13) return true;
        for (Mask zs = common; zs; zs &= zs - 1) {
            const int z = index(zs);
            const Mask near = common & a[z];
            if (size(near) > 4 || size(a[i] & a[z]) >= 13 || size(a[j] & a[z]) >= 13) return true;
            for (Mask ts = near; ts; ts &= ts - 1) {
                const int t = index(ts);
                if (near & a[t]) return true;
                if (size(a[i] & a[z] & a[t]) >= 4 || size(a[j] & a[z] & a[t]) >= 4) return true;
            }
        }
        return false;
    }

    bool propagate() {
        for (;;) {
            bool changed = false;
            for (int i = 0; i < n; ++i) {
                const Mask unset = first(n) & ~(first(i+1) | red[i] | blue[i]);
                for (Mask js = unset; js; js &= js - 1) {
                    const int j = index(js);
                    const bool prohibit_r = forbidden(red, i, j);
                    const bool prohibit_b = forbidden(blue, i, j);
                    if (prohibit_r && prohibit_b) return false;
                    if (prohibit_r || prohibit_b) {
                        set(i, j, prohibit_b);
                        changed = true;
                    }
                }
            }
            if (!changed) return true;
        }
    }
};

struct Alignment { int left_id, p, right_id, q, common; std::vector<int> image; };

static Partial assemble(const Graph& l, const Graph& h, const Alignment& a) {
    if (l.n != 23 || h.n != 24 || a.image.size() != std::size_t(a.common)) std::abort();
    const int u = l.n, v = a.p;
    std::vector<int> to_union(h.n, -1);
    to_union[a.q] = u;
    int pos = 0, n = l.n + 1;
    for (Mask m = l.edge[v]; m; m &= m-1) {
        const int j = a.image.at(pos++);
        if (!(h.edge[a.q] & bit(j)) || to_union[j] != -1) std::abort();
        to_union[j] = index(m);
    }
    if (pos != a.common || size(h.edge[a.q]) != pos) std::abort();
    for (int& x : to_union) if (x < 0) x = n++;

    Partial result;
    result.n = n;
    for (int i = 0; i < l.n; ++i) {
        result.set(u, i, true);
        for (int j = 0; j < i; ++j) result.set(i, j, l.edge[i] & bit(j));
    }
    for (int i = 0; i < h.n; ++i) {
        result.set(v, to_union[i], true);
        for (int j = 0; j < i; ++j) result.set(to_union[i], to_union[j], h.edge[i] & bit(j));
    }
    int twice_edges = 0;
    for (int i = 0; i < l.n; ++i) twice_edges += size(l.edge[i]);
    if (twice_edges != 206 || size(result.red[u]) != 23 || size(result.red[v]) != 24 ||
        (result.red[u] | result.red[v]) != first(n)) std::abort();
    return result;
}

static void cliques(const Adjacency& graph, Mask pool, int k, Mask chosen, std::vector<Mask>& out) {
    if (!k) { out.push_back(chosen); return; }
    while (size(pool) >= k) {
        const int i = index(pool);
        pool &= pool-1;
        cliques(graph, pool & graph[i], k-1, chosen | bit(i), out);
    }
}

struct Attachment {
    const Partial& graph;
    const int n;
    std::vector<Mask> red4, blue4;
    Attachment(const Partial& g, int union_order) : graph(g), n(union_order) {
        cliques(graph.red, first(n), 4, 0, red4);
        cliques(graph.blue, first(n), 4, 0, blue4);
    }
    static bool units(const std::vector<Mask>& clauses, Mask satisfied, Mask free, Mask& force) {
        for (Mask clause : clauses) {
            if (clause & satisfied) continue;
            const Mask open = clause & free;
            if (!open) return false;
            if ((open & (open-1)) == 0) force |= open;
        }
        return true;
    }
    bool possible(Mask yes, Mask no) const {
        for (;;) {
            const Mask free = first(n) & ~(yes | no);
            Mask force_yes = 0, force_no = 0;
            if (!units(red4, no, free, force_no) || !units(blue4, yes, free, force_yes) || (force_yes & force_no)) return false;
            if (force_yes || force_no) {
                yes |= force_yes;
                no |= force_no;
                continue;
            }
            if (!free) {
                if (size(yes) > 24 || size(no) > 24) return false;
                for (Mask m = yes; m; m &= m-1) if (size(yes & graph.red[index(m)]) > 13) return false;
                for (Mask m = no; m; m &= m-1) if (size(no & graph.blue[index(m)]) > 13) return false;
                return true;
            }
            std::array<unsigned,44> priority{};
            auto accumulate = [&](const std::vector<Mask>& clauses, Mask sat) {
                for (Mask c : clauses) if (!(c & sat)) {
                    Mask m = c & free;
                    unsigned w = 1U << (4 * (4-size(m)));
                    while (m) { priority[index(m)] += w; m &= m-1; }
                }
            };
            accumulate(red4, no); accumulate(blue4, yes);
            int branch = index(free);
            for (Mask m = free; m; m &= m-1) if (priority[index(m)] > priority[branch]) branch = index(m);
            return possible(yes | bit(branch),no) || possible(yes,no | bit(branch));
        }
    }
};

struct Solver {
    int union_order;
    std::uint64_t nodes = 0, propagation_conflicts = 0, attachment_conflicts = 0;
    bool exists(Partial graph) {
        ++nodes;
        if (!graph.propagate()) { ++propagation_conflicts; return false; }
        const bool exterior = graph.n > union_order;
        if (exterior) {
            const Attachment row(graph, union_order);
            if (!row.possible(graph.red[union_order],graph.blue[union_order])) { ++attachment_conflicts; return false; }
        }
        int u=-1,v=-1,best=-1;
        for (int i=0; i<union_order; ++i) {
            const Mask unknown=first(union_order)&~(first(i+1)|graph.red[i]|graph.blue[i]);
            for (Mask m=unknown; m; m&=m-1) {
                const int j=index(m);
                const int a=size(graph.red[i]&graph.red[j]), b=size(graph.blue[i]&graph.blue[j]);
                const int score=8*std::min(a,b)+a+b;
                if (score>best) { best=score;u=i;v=j; }
            }
        }
        if (u<0) {
            std::vector<Mask> bad;
            cliques(graph.red,first(union_order),5,0,bad);
            cliques(graph.blue,first(union_order),5,0,bad);
            return bad.empty();
        }
        Partial other=graph;
        graph.set(u,v,false); other.set(u,v,true);
        return exists(graph) || exists(other);
    }
};

int main(int argc, char** argv) {
    if (argc<4) return 2;
    std::vector<Alignment> alignments;
    std::set<int> wanted;
    std::string line;
    for (int i=3;i<argc;++i) {
        std::ifstream f(argv[i]); if (!f) return 2;
        while (std::getline(f,line)) {
            std::istringstream s(line);
            Alignment a{};
            if (!(s>>a.left_id>>a.p>>a.right_id>>a.q>>a.common)) return 2;
            int j; while(s>>j) a.image.push_back(j);
            wanted.insert(a.right_id); alignments.push_back(a);
        }
    }
    std::vector<Graph> left(1);
    std::ifstream l(argv[1]); if (!l) return 2;
    while (std::getline(l,line)) left.push_back(graph6(line));
    std::unordered_map<int,Graph> right;
    std::ifstream h(argv[2]); if (!h) return 2;
    int record=0; while (std::getline(h,line)) if (wanted.count(++record)) right.emplace(record,graph6(line));
    int row=0;
    for (const auto& a:alignments) {
        Partial p=assemble(left.at(a.left_id),right.at(a.right_id),a);
        const int n=p.n;
        if (n<35) std::abort();
        if (n==35) { ++p.n; p.set(23,n,false);p.set(a.p,n,false); }
        Solver solver{n};
        const bool possible=solver.exists(p);
        std::cout<<++row<<'\t'<<a.left_id<<'\t'<<a.p<<'\t'<<a.right_id<<'\t'<<a.q<<'\t'<<n<<'\t'
                 <<solver.nodes<<'\t'<<solver.propagation_conflicts<<'\t'<<solver.attachment_conflicts<<'\t'
                 <<(possible? "SAT":"UNSAT")<<'\n'<<std::flush;
        if (possible) return 1;
    }
    if (alignments.empty()) return 2;
}
