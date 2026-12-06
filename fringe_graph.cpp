#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <stdexcept>
#include <vector>

// Each vertex records a core digit a and the counts of the eight other digits.
// Edges retain exact changes of total decimal length. Column addition here is
// literal and does not use the run-length transition in verify_rats.cpp.
using Counts = std::array<int, 10>;

class Graph {
    int bound, sample_length, per_digit;
    int choose[36][9]{};
    std::vector<int> next;
    std::vector<int8_t> gain;
    std::vector<uint8_t> seen;
    Counts counts{};
    std::uint64_t outside = 0;

    int rank(int core, const Counts& c) const {
        int result = (core - 1) * per_digit, cumulative = 0, i = 0;
        for (int digit = 1; digit <= 9; ++digit) {
            if (digit == core) continue;
            cumulative += c[digit];
            ++i;
            result += choose[cumulative + i - 1][i];
        }
        return result;
    }

    void edge(int core, int fringe) {
        counts[core] = sample_length - fringe;
        std::array<int, 60> word{};
        int k = 0;
        for (int digit = 1; digit <= 9; ++digit) {
            std::fill_n(word.begin() + k, counts[digit], digit);
            k += counts[digit];
        }
        if (k != sample_length) throw std::logic_error("incorrect representative length");
        Counts out{};
        int carry = 0;
        for (int i = 0; i < k; ++i) {
            int s = word[i] + word[k - 1 - i] + carry;
            ++out[s % 10];
            carry = s / 10;
        }
        if (carry) ++out[carry];
        int len = k + carry - out[0];
        int b = core <= 4 ? 2 * core : 2 * core - 9;
        int u = rank(core, counts);
        if (next[u] != -2) throw std::logic_error("duplicate rank");
        gain[u] = len - k;
        if (len - out[b] <= bound) next[u] = rank(b, out);
        else { next[u] = -1; ++outside; }
    }

    void enumerate(int core, int digit, int remaining) {
        if (digit == 10) { edge(core, bound - remaining); return; }
        if (digit == core) { enumerate(core, digit + 1, remaining); return; }
        for (int n = 0; n <= remaining; ++n) {
            counts[digit] = n;
            enumerate(core, digit + 1, remaining - n);
        }
    }

    void print_vertex(int u) const {
        int core = u / per_digit + 1;
        int remainder = u % per_digit;
        int bars[9]{};
        int cursor = bound + 7;
        for (int i = 8; i >= 1; --i) {
            while (choose[cursor][i] > remainder) --cursor;
            bars[i] = cursor;
            remainder -= choose[cursor][i];
            --cursor;
        }
        bars[0] = -1;
        std::cout << "  core=" << core << " other_digits=";
        int i = 0;
        for (int d = 1; d <= 9; ++d) {
            if (d == core) continue;
            ++i;
            for (int j = bars[i] - bars[i-1] - 1; j > 0; --j) std::cout << d;
        }
        std::cout << " next_length_delta=" << int(gain[u]) << '\n';
    }

public:
    explicit Graph(int f) : bound(f), sample_length(2*f+2) {
        for (int n = 0; n < 36; ++n) {
            choose[n][0] = 1;
            if (n) for (int i = 1; i <= 8; ++i)
                choose[n][i] = choose[n-1][i] + choose[n-1][i-1];
        }
        per_digit = choose[bound+8][8];
        next.assign(9*per_digit, -2);
        gain.assign(next.size(), 0);
        seen.assign(next.size(), 0);
    }

    void run() {
        for (int core = 1; core <= 9; ++core) enumerate(core, 1, bound);
        std::vector<int> path;
        std::uint64_t pos = 0, zero = 0, neg = 0;
        for (int start = 0; start < int(next.size()); ++start) {
            if (seen[start]) continue;
            int u = start;
            path.clear();
            while (u >= 0 && !seen[u]) {
                if (next[u] == -2) throw std::logic_error("unvisited rank");
                seen[u] = 1;
                path.push_back(u);
                u = next[u];
            }
            if (u >= 0 && seen[u] == 1) {
                int drift = 0, period = 0;
                int v = u;
                do { drift += gain[v]; ++period; v = next[v]; } while (v != u);
                if (drift == 0) ++zero;
                else if (drift < 0) ++neg;
                else {
                    ++pos;
                    std::cout << "positive_cycle period=" << period << " drift=" << drift << '\n';
                    do { print_vertex(v); v = next[v]; } while (v != u);
                }
            }
            for (int v : path) seen[v] = 2;
        }
        std::cout << "fringe_bound=" << bound << " vertices=" << next.size()
                  << " exit_edges=" << outside << " positive_cycles=" << pos
                  << " zero_cycles=" << zero << " negative_cycles=" << neg << '\n';
    }
};

int main(int argc, char** argv) try {
    if (argc != 2) throw std::invalid_argument("usage: fringe_graph MAX_OTHER_DIGITS");
    int f = std::stoi(argv[1]);
    if (f < 0 || f > 26) throw std::invalid_argument("implemented range: 0 through 26");
    Graph(f).run();
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
