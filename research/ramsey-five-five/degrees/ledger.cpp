// Counts every 43-vertex degree histogram up to complementation.
// Run with "list" to print every histogram passing the stated relaxation.
#include <algorithm>
#include <array>
#include <iostream>
#include <string>
#include <vector>

using Hist = std::array<int, 7>;
constexpr int n = 43;
constexpr int minimum_edges[] = {50, 57, 68, 77, 88, 101, 116};
constexpr int maximum_edges[] = {85, 92, 100, 107, 114, 122, 132};
constexpr int choose2(int x) { return x * (x - 1) / 2; }
constexpr int stages = 7;
std::array<std::array<long long, stages>, 452> counts{};
long long all_compositions = 0;
bool print_survivors = false, print_rejected = false;

// k = e(G)-387, w=d-18. At a degree-18 root let b be the excess
// on its 24 nonneighbors and h their number of blue edges.
// h >= 128+k-b, h<=132. The catalog certificate forces b>=4 for h>=128.
int minimum_exterior(int k) {
    return std::max({0, k - 4, std::min(4, k + 1)});
}

int weight_extreme(const Hist& hist, int root, int size, bool largest) {
    int total = 0;
    for (int j = 0; j < 7 && size; ++j) {
        int w = largest ? 6 - j : j;
        int taken = std::min(size, hist[w] - int(w == root));
        total += w * taken;
        size -= taken;
    }
    return total;
}

int turan4(int size) {
    int forbidden = 0;
    for (int i = 0; i < 4; ++i) forbidden += choose2((size + i) / 4);
    return choose2(size) - forbidden;
}

// Incidences of each positive-degree tail with the zero-excess vertices.
// The optional weighted test then uses all positive vertices at once.
bool tail_capacity(const Hist& hist, int total, int cap) {
    const int z = hist[0], m = n - z;
    if (z == 0) return true;
    for (int lower = 1; lower <= 6; ++lower) {
        int size = 0, incidences = 0, fit = 0, left = cap;
        for (int w = lower; w <= 6; ++w) {
            size += hist[w];
            incidences += (18 + w) * hist[w];
            int taken = std::min(hist[w], left / w);
            fit += taken;
            left -= w * taken;
        }
        const int max_in_positive = 2 * turan4(size) + size * (m - size);
        if (incidences > max_in_positive + z * fit) return false;
    }
    int full = 0;
    for (int w = 1; w <= 6; ++w) full += hist[w] * w * (18 + w);
    return full <= (m - 1) * total + z * cap;
}

bool heavy_pairs(const Hist& hist, int cap) {
    const int m = n - hist[0];
    if (!hist[0] || cap >= 12 || m >= 9) return true;
    Hist universal{};
    for (int first = 1; first <= 6; ++first)
        for (int second = first; second <= 6; ++second) {
            if (!hist[first] || hist[second] <= int(first == second)
                || first + second <= cap) continue;
            // A mixed red/blue neighborhood is (4,4), of order <=17.
            if (second > m - 2) return false;
            if (second == m - 2) {
                universal[first] = hist[first];
                universal[second] = hist[second];
            }
        }
    int all_universal = 0;
    for (int x : universal) all_universal += x;
    // If forced universal vertices form a k-clique then the remaining
    // positive vertices induce a (5-k,5) graph.
    constexpr int largest[] = {45, 24, 13, 4, 0};
    return all_universal < 5 && m - all_universal <= largest[all_universal];
}

void emit(const Hist& hist, int edge_count, int stage) {
    if ((print_survivors && stage == stages) || (print_rejected && stage < stages)) {
        std::cout << edge_count << ' ' << stage;
        for (int x : hist) std::cout << ' ' << x;
        std::cout << '\n';
    }
}

void examine(const Hist& hist) {
    ++all_compositions;
    int total = 0, squares = 0, mixed = 0;
    for (int w = 0; w <= 6; ++w) {
        total += w * hist[w];
        squares += w * w * hist[w];
        mixed += hist[w] * (18 + w) * (24 - w);
    }
    if ((total & 1) || total >= 129) return;
    int k = total / 2, edges = 387 + k;
    auto& tally = counts[edges];
    ++tally[0];
    // Parent certificate and its averaging consequence exclude k<4.
    if (k < 4) { emit(hist, edges, 1); return; }
    ++tally[1];
    const int exterior = minimum_exterior(k);
    const int flip_exterior = minimum_exterior(129 - k);
    int summed_low = 0, summed_high = 0, a_min = 0, a_max = 0, h_min = 0, h_max = 0;
    for (int w = 0; w <= 6; ++w) {
        if (!hist[w]) continue;
        const int d = 18 + w, t = 42 - d;
        const int constant = 18 * d + choose2(t) - edges;
        int low = std::max(weight_extreme(hist, w, d, false),
                           minimum_edges[w] + minimum_edges[6 - w] - constant);
        int high = std::min(weight_extreme(hist, w, d, true),
                            maximum_edges[w] + maximum_edges[6 - w] - constant);
        if (w == 0) high = std::min(high, total - exterior);
        if (w == 6) high = std::min(high, 6 * d - flip_exterior);
        if (low > high) { emit(hist, edges, 2); return; }
        summed_low += hist[w] * low;
        summed_high += hist[w] * high;
        a_min += hist[w] * std::max(minimum_edges[w], constant + low - maximum_edges[6 - w]);
        a_max += hist[w] * std::min(maximum_edges[w], constant + high - minimum_edges[6 - w]);
        h_min += hist[w] * std::max(minimum_edges[6 - w], constant + low - maximum_edges[w]);
        h_max += hist[w] * std::min(maximum_edges[6 - w], constant + high - minimum_edges[w]);
    }
    ++tally[2];
    const int weighted_neighbors = 18 * total + squares;
    if (weighted_neighbors < summed_low || weighted_neighbors > summed_high) {
        emit(hist, edges, 3); return;
    }
    ++tally[3];
    const int all_monochrome = 12341 - mixed / 2;
    // Sum of red triangle incidences must be a multiple of three.
    const int tri_low = std::max(a_min, 3 * all_monochrome - h_max);
    const int tri_high = std::min(a_max, 3 * all_monochrome - h_min);
    if (3 * ((tri_low + 2) / 3) > tri_high) { emit(hist, edges, 4); return; }
    ++tally[4];
    Hist flip = hist;
    std::reverse(flip.begin(), flip.end());
    if (!tail_capacity(hist, total, total - exterior)
        || !tail_capacity(flip, 258 - total, 258 - total - flip_exterior)) {
        emit(hist, edges, 5); return;
    }
    ++tally[5];
    if (!heavy_pairs(hist, total - exterior)
        || !heavy_pairs(flip, 258 - total - flip_exterior)) {
        emit(hist, edges, 6); return;
    }
    ++tally[6];
    emit(hist, edges, stages);
}

void generate(Hist& hist, int index, int remaining) {
    if (index == 6) {
        hist[index] = remaining;
        examine(hist);
        return;
    }
    for (int count = 0; count <= remaining; ++count) {
        hist[index] = count;
        generate(hist, index + 1, remaining - count);
    }
}

int main(int argc, char** argv) {
    print_survivors = argc > 1 && std::string(argv[1]) == "list";
    print_rejected = argc > 1 && std::string(argv[1]) == "reject";
    Hist hist{};
    generate(hist, 0, n);
    std::array<long long, stages> totals{};
    if (!print_survivors && !print_rejected) {
        std::cout << "edges parity edge-bound per-root neighbor-sum triangles tails pairs\n";
        for (int edges = 387; edges <= 451; ++edges) {
            std::cout << edges;
            for (int i = 0; i < stages; ++i) {
                totals[i] += counts[edges][i];
                std::cout << ' ' << counts[edges][i];
            }
            std::cout << '\n';
        }
        std::cout << "TOTAL";
        for (auto x : totals) std::cout << ' ' << x;
        std::cout << "\nALL-COMPOSITIONS " << all_compositions << '\n';
    }
}
