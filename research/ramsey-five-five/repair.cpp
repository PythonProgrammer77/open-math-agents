// Exhaustive switching and arbitrary rewiring on specified vertices.
// Build with c++ -std=c++20 -O3 repair.cpp -o repair.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Bits = std::uint64_t;
constexpr int n = 43;
constexpr Bits all = (Bits(1) << n) - 1;
using Graph = std::array<Bits, n>;

Bits bit(int i) { return Bits(1) << i; }

int take(Bits& set) {
    int i = std::countr_zero(set);
    set &= set - 1;
    return i;
}

Graph decode(const std::string& line) {
    if (line.size() != 152 || line[0] != 63+n) throw std::runtime_error("bad graph6 record");
    Graph graph{};
    int pos = 0;
    for (int v = 1; v < n; ++v) for (int u = 0; u < v; ++u, ++pos) {
        if (((line.at(1+pos/6)-63) >> (5-pos%6)) & 1) {
            graph[u] |= bit(v);
            graph[v] |= bit(u);
        }
    }
    return graph;
}

// Recursive clique test. Removing the least candidate first visits each subset once.
template<int size>
bool clique(const Graph& graph, Bits candidates, bool red) {
    if constexpr (size == 1) {
        return candidates != 0;
    } else {
        while (candidates) {
            int v = take(candidates);
            Bits adjacent = red ? graph[v] : ~graph[v];
            if (clique<size-1>(graph, candidates & adjacent, red)) return true;
        }
        return false;
    }
}

class Search {
    const Graph seed;
    Graph rows{};
    Bits body = 0;
    int freeCount = 0;
    std::vector<Bits> extensions;
    std::vector<Bits> equalities;

    void addBlocks(const Graph& triangles, Bits available, Bits group, int need, Bits labels) {
        if (need == 0) {
            if (std::popcount(group & labels) == 4) equalities.push_back(group);
            return;
        }
        while (std::popcount(available) >= need) {
            int v = take(available);
            addBlocks(triangles, available & triangles[v], group | bit(v), need-1, labels);
        }
    }

    void collectEqualities() {
        for (int r = 0; r < n; ++r) for (int t = 0; t < 2; ++t) {
            Graph triangles{};
            for (int i = 0; i < n; ++i) {
                bool toggle = bool(seed[r] & bit(i)) != bool(!t);
                triangles[i] = seed[i] ^ seed[r] ^ (toggle ? all : 0);
            }
            Bits labels = (seed[r] ^ (t ? all : 0)) & ~bit(r);
            addBlocks(triangles, all & ~(bit(r+1)-1), bit(r), 7, labels);
        }
    }

    void setRow(int v, Bits previous, Bits neighbors) {
        rows[v] = neighbors;
        while (previous) {
            int u = take(previous);
            if (neighbors & bit(u)) rows[u] |= bit(v);
            else rows[u] &= ~bit(v);
        }
    }

    [[noreturn]] void witness(Bits first, Bits second, bool redEdge) {
        Graph graph = rows;
        Bits missing = all ^ body, assigned = body;
        for (Bits mask : {first, second}) {
            if (!missing) break;
            int v = take(missing);
            graph[v] = mask | (redEdge ? (assigned ^ body) : 0);
            for (int u = 0; u < n; ++u) {
                if (!(assigned & bit(u))) continue;
                if (graph[v] & bit(u)) graph[u] |= bit(v);
                else graph[u] &= ~bit(v);
            }
            assigned |= bit(v);
        }
        if (clique<5>(graph, all, true) || clique<5>(graph, all, false))
            throw std::runtime_error("invalid witness");
        std::cout << "WITNESS";
        for (Bits row : graph) std::cout << " " << (row & all);
        std::cout << std::endl;
        std::exit(3);
    }

    // Assign the edges from a free vertex. A color is illegal exactly when
    // its neighbors already contain a four-clique of that color.
    void extend(Bits remaining, Bits red, Bits blue) {
        if (!remaining) {
            ++extensionCount;
            if (freeCount == 1) witness(red, 0, false);
            extensions.push_back(red);
            return;
        }
        int v = take(remaining);
        if (!clique<3>(rows, red & rows[v], true)) extend(remaining, red | bit(v), blue);
        if (!clique<3>(rows, blue & ~rows[v], false)) extend(remaining, red, blue | bit(v));
    }

    void finish() {
        ++bodyCount;
        if (freeCount == 0) witness(0, 0, false);
        extensions.clear();
        extend(body, 0, 0);
        if (freeCount > 2) {
            attach(all ^ body, 0);
            return;
        }
        if (freeCount != 2) return;
        for (std::size_t i = 0; i < extensions.size(); ++i) {
            for (std::size_t j = i; j < extensions.size(); ++j) {
                Bits x = extensions[i], y = extensions[j];
                ++pairCount;
                if (!clique<3>(rows, x & y, true)) witness(x, y, true);
                if (!clique<3>(rows, body & ~(x | y), false)) witness(x, y, false);
            }
        }
    }

    void attach(Bits pending, std::size_t firstIndex) {
        if (!pending) {
            if (clique<5>(rows, all, true) || clique<5>(rows, all, false))
                throw std::runtime_error("invalid reconstructed witness");
            std::cout << "WITNESS";
            for (Bits row : rows) std::cout << " " << (row & all);
            std::cout << std::endl;
            std::exit(3);
        }
        Bits previous = all ^ pending, earlierFree = previous ^ body;
        int v = take(pending);
        // The new vertices can be permuted, so enumerate multisets of body neighborhoods.
        for (std::size_t j = firstIndex; j < extensions.size(); ++j) {
            Bits subset = earlierFree;
            for (;;) {
                Bits red = extensions[j] | subset;
                if (!clique<4>(rows, red, true) && !clique<4>(rows, previous ^ red, false)) {
                    setRow(v, previous, red);
                    attach(pending, j);
                }
                if (!subset) break;
                subset = (subset-1) & earlierFree;
            }
        }
    }

    void testCut(Bits cut) {
        Bits remaining = body, previous = 0;
        while (remaining) {
            int v = take(remaining);
            Bits red = previous & (seed[v] ^ cut ^ ((cut & bit(v)) ? all : 0));
            if (clique<4>(rows, red, true) || clique<4>(rows, previous ^ red, false)) return;
            setRow(v, previous, red);
            previous |= bit(v);
        }
        finish();
    }

    void parityCuts(Bits deleted) {
        Graph basis{};
        Bits freeBits = body;
        for (Bits eq : equalities) {
            if (eq & deleted) continue;
            while (eq) {
                int pivot = std::bit_width(eq)-1;
                if (basis[pivot]) eq ^= basis[pivot];
                else {
                    basis[pivot] = eq;
                    freeBits &= ~bit(pivot);
                    break;
                }
            }
        }
        Bits anchor = body & -body;
        if (std::popcount(freeBits) > 12) { switches(0, body, 0); return; }
        Bits choice = freeBits;
        for (;;) {
            Bits cut = choice;
            for (int i = 0; i < n; ++i)
                if (basis[i] && (std::popcount(basis[i] & cut) % 2)) cut |= bit(i);
            if (!(cut & anchor)) testCut(cut);
            if (!choice) break;
            choice = (choice-1) & freeBits;
        }
    }

    void switches(Bits previous, Bits remaining, Bits cut) {
        if (!remaining) { finish(); return; }
        int v = take(remaining);
        Bits neighbors = (seed[v] ^ cut) & previous;
        // A cut and its complement give identical edges on the body.
        int choices = previous ? 2 : 1;
        for (int side = 0; side < choices; ++side) {
            Bits red = side ? (previous ^ neighbors) : neighbors;
            if (clique<4>(rows, red, true) || clique<4>(rows, previous ^ red, false)) continue;
            setRow(v, previous, red);
            switches(previous | bit(v), remaining, cut | (side ? bit(v) : 0));
        }
    }

public:
    std::uint64_t bodyCount = 0, extensionCount = 0, pairCount = 0, cases = 0;
    explicit Search(Graph input) : seed(input) { collectEqualities(); }
    void run(Bits freeVertices) {
        freeCount = std::popcount(freeVertices);
        body = all ^ freeVertices;
        ++cases;
        if (freeCount <= 2) switches(0, body, 0);
        else parityCuts(freeVertices);
    }
    void chooseFree(Bits available, int need, Bits chosen = 0) {
        if (!need) { run(chosen); return; }
        while (std::popcount(available) >= need) {
            int v = take(available);
            chooseFree(available, need-1, chosen | bit(v));
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 3) throw std::runtime_error("usage: repair seeds.g6 number-of-free-vertices");
    int freeCount = std::stoi(argv[2]);
    if (freeCount < 0 || freeCount > 4) throw std::runtime_error("supported range is 0 to 4");
    std::ifstream input(argv[1]);
    if (!input) throw std::runtime_error("missing seeds");
    std::string line;
    int index = 0;
    while (std::getline(input, line)) {
        if (line.empty()) continue;
        Search search(decode(line));
        search.chooseFree(all, freeCount);
        std::cout << "seed " << ++index << ", free " << freeCount << ", cases " << search.cases
                  << ", valid switched bodies " << search.bodyCount << ", legal neighborhoods "
                  << search.extensionCount << ", unordered pairs " << search.pairCount
                  << ", witnesses 0" << std::endl;
    }
    if (!index) throw std::runtime_error("empty seed file");
}
