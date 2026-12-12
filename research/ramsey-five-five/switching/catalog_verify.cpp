// Verify binary cut constraints directly from the graph6 adjacency lists.
// Every row is checked on all 28 edges. A full-rank result needs only sound
// rows, so it does not depend on the producer finding every coherent set.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Bits = std::uint64_t;
constexpr int n = 42;
constexpr Bits full = (Bits{1} << n) - 1;
using Graph = std::array<Bits, n>;

void require(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}

Graph graph6(const std::string& text) {
    require(text.size() == 145 && text[0] == n + 63, "invalid 42-vertex graph6");
    Graph adj{};
    int position = 0;
    for (int j = 1; j < n; ++j) for (int i = 0; i < j; ++i, ++position) {
        int ch = text[1 + position / 6] - 63;
        require(ch >= 0 && ch < 64, "invalid graph6 digit");
        if ((ch >> (5 - position%6)) & 1) {
            adj[i] |= Bits{1} << j;
            adj[j] |= Bits{1} << i;
        }
    }
    return adj;
}

bool valid(const Graph& g, Bits block, bool color) {
    int root = std::countr_zero(block);
    Bits labels = (g[root] ^ (color ? full : 0)) & block & ~(Bits{1} << root);
    if (std::popcount(labels) != 4) return false;
    Bits vertices = block;
    while (vertices) {
        int i = std::countr_zero(vertices);
        vertices &= vertices-1;
        bool sameColor = color != bool((labels >> i) & 1);
        Bits expected = labels ^ (sameColor ? full : 0);
        if ((expected ^ g[i]) & vertices) return false;
    }
    return true;
}

struct Audit {
    const std::vector<Bits>& blocks;
    const Graph& graph;
    std::ostream& cutLog;
    int graphId;
    int deletes;
    std::uint64_t tested = 0, constant = 0, covered = 0, outstanding = 0;
    std::uint64_t byFive = 0;
    int smallestOverlap = n;

    static Bits findClique(const Graph& red, bool color, Bits available, int needed, Bits chosen) {
        if (!needed) return chosen;
        while (std::popcount(available) >= needed) {
            int v = std::countr_zero(available);
            available &= available-1;
            Bits neighbors = color ? red[v] : ~red[v];
            Bits result = findClique(red,color,available & neighbors,needed-1,chosen | (Bits{1}<<v));
            if (result) return result;
        }
        return 0;
    }

    void auditCutSpace(Bits removed) {
        Bits body = full ^ removed, free = body;
        Graph pivots{};
        int rank = 0;
        for (Bits row : blocks) {
            if (row & removed) continue;
            while (row) {
                int pivot = std::countr_zero(row);
                if (pivots[pivot]) row ^= pivots[pivot];
                else {
                    pivots[pivot] = row;
                    free &= ~(Bits{1} << pivot);
                    ++rank;
                    break;
                }
            }
            if (rank == n - deletes - 1) break;
        }
        ++tested;
        if (rank == n - deletes - 1) {
            ++constant;
            ++covered;
            smallestOverlap = std::min(smallestOverlap, n-deletes);
            return;
        }
        require(std::popcount(free) <= 15, "kernel too large for this verifier");
        int overlap = n;
        bool survived = false;
        Bits candidate = free;
        for (;;) {
            Bits cut = candidate;
            for (int i = n-1; i >= 0; --i)
                if (pivots[i] && (std::popcount(pivots[i] & cut) & 1)) cut |= Bits{1} << i;
            int unchanged = std::max(std::popcount(cut), std::popcount(body ^ cut));
            overlap = std::min(overlap, unchanged);
            if (unchanged < 37 && !(cut & (body & -body))) {
                Graph red{};
                for (int v = 0; v < n; ++v)
                    red[v] = graph[v] ^ cut ^ (((cut>>v)&1) ? full : 0);
                Bits bad = findClique(red,true,body,5,0);
                bool color = bool(bad);
                if (!bad) bad = findClique(red,false,body,5,0);
                cutLog << graphId << ' ' << removed << ' ' << cut << ' ' << bad << ' ' << color << '\n';
                if (!bad) survived = true;
            }
            if (!candidate) break;
            candidate = (candidate-1) & free;
        }
        smallestOverlap = std::min(smallestOverlap, overlap);
        if (overlap >= 37) ++covered;
        else if (survived) ++outstanding;
        else ++byFive;
    }

    void visit(Bits options, int k, Bits removed) {
        if (k == 0) { auditCutSpace(removed); return; }
        while (std::popcount(options) >= k) {
            Bits vertex = options & -options;
            options ^= vertex;
            visit(options, k-1, removed | vertex);
        }
    }
};

int main(int argc, char** argv) {
    require(argc == 5, "usage: verify catalog.g6 block-certificate.tsv deleted-count cuts.tsv");
    int count = std::stoi(argv[3]);
    require(count >= 0 && count <= 5, "deleted-count must be in 0..5");
    std::ifstream graphs(argv[1]), rows(argv[2]);
    require(graphs.good() && rows.good(), "cannot open an input");
    std::uint64_t total = 0, constant = 0, covered = 0, left = 0, byFive = 0;
    std::ofstream cuts(argv[4]);
    require(cuts.good(), "cannot write cut log");
    int index = 0, minOverlap = n;
    std::string line, certificate;
    while (std::getline(graphs, line)) {
        auto g = graph6(line);
        require(bool(std::getline(rows, certificate)), "missing certificate");
        std::istringstream fields(certificate);
        int id;
        require(bool(fields >> id) && id == ++index, "wrong record number");
        std::vector<Bits> masks;
        Bits mask;
        while (fields >> mask) {
            require(!(mask & ~full) && std::popcount(mask) == 8, "bad eight-set");
            require(valid(g,mask,false) || valid(g,mask,true), "bad block equation");
            masks.push_back(mask);
        }
        require(fields.eof() && !masks.empty(), "bad certificate fields");
        Audit work{masks,g,cuts,id,count};
        work.visit(full,count,0);
        total += work.tested;
        constant += work.constant;
        covered += work.covered;
        left += work.outstanding;
        byFive += work.byFive;
        minOverlap = std::min(minOverlap,work.smallestOverlap);
    }
    require(index == 328 && !std::getline(rows,certificate), "wrong certificate length");
    std::cout << "Donors " << index << ", deleted " << count << ", windows " << total
              << ", constant only " << constant << ", overlap >=37 " << covered
              << ", additional five-set exclusions " << byFive << ", unresolved " << left
              << ", minimum parity-only overlap " << minOverlap << '\n';
}
