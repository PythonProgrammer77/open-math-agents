#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Key = std::uint64_t;
using Counts = std::array<int, 10>;
constexpr int width = 7;
constexpr int mask = (1 << width) - 1;

Key pack(const Counts& c) {
    Key key = 0;
    for (int i = 1; i <= 9; ++i) {
        if (c[i] > mask) throw std::overflow_error("digit count exceeds packing capacity");
        key |= Key(c[i]) << ((i - 1) * width);
    }
    return key;
}

Counts unpack(Key key) {
    Counts c{};
    for (int i = 1; i <= 9; ++i, key >>= width) c[i] = key & mask;
    return c;
}

Key from_string(const std::string& s) {
    Counts c{};
    if (s.empty() || s == "0" || !std::is_sorted(s.begin(), s.end()))
        throw std::invalid_argument("expected positive sorted nonzero digits");
    for (char ch : s) {
        if (ch < '1' || ch > '9') throw std::invalid_argument("expected digits 1..9");
        ++c[ch - '0'];
    }
    return pack(c);
}

std::string as_string(Key key) {
    const auto c = unpack(key);
    std::string s;
    for (int i = 1; i <= 9; ++i) s.append(c[i], char('0' + i));
    return s;
}

// Add from the units position. For a run of equal raw column sums,
// incoming carry stabilizes after at most one column (and is unchanged for 9).
Key next_counts(const Counts& c) {
    int low = 1, high = 9;
    while (!c[low]) ++low;
    while (!c[high]) --high;
    int low_left = c[low], high_left = c[high], carry = 0;
    Counts out{};
    while (true) {
        int take = std::min(low_left, high_left);
        int sum = low + high, first = sum + carry;
        ++out[first % 10];
        carry = first / 10;
        out[(sum + carry) % 10] += take - 1;
        low_left -= take;
        high_left -= take;
        if (low_left == 0) {
            do { ++low; } while (low <= 9 && !c[low]);
            if (low > 9) break;
            low_left = c[low];
        }
        if (high_left == 0) {
            do { --high; } while (!c[high]);
            high_left = c[high];
        }
    }
    if (carry) ++out[carry];
    return pack(out);  // Sorting drops zero digits.
}

class Verification {
    // A positive entry refers to an actual iterate of the canonical seed.
    // A negative entry gives the period of a witnessed cycle.
    std::unordered_map<Key, int> known;
    std::vector<Key> trail;
    std::uint64_t creepers = 0, periodic = 0, cycles = 0;
    Counts seed{};
    int end_length;
public:
    explicit Verification(int length) : end_length(length) {
        Key x = from_string("12334444");
        for (int k = 0; k <= 160; ++k) {
            known.emplace(x, 1);
            x = next_counts(unpack(x));
        }
    }

    int classify(Key x) {
        trail.clear();
        int outcome;
        while (true) {
            auto hit = known.find(x);
            if (hit != known.end()) { outcome = hit->second; break; }
            auto repeat = std::find(trail.begin(), trail.end(), x);
            if (repeat != trail.end()) {
                outcome = -static_cast<int>(trail.end() - repeat);
                ++cycles;
                break;
            }
            if (trail.size() >= 10000) throw std::runtime_error("unresolved trajectory: " + as_string(x));
            trail.push_back(x);
            x = next_counts(unpack(x));
        }
        for (Key y : trail) known.emplace(y, outcome);
        return outcome;
    }

    void enumerate(int digit, int remaining) {
        if (digit == 9) {
            seed[9] = remaining;
            if (classify(next_counts(seed)) > 0) ++creepers;
            else ++periodic;
            return;
        }
        for (int cnt = 0; cnt <= remaining; ++cnt) {
            seed[digit] = cnt;
            enumerate(digit + 1, remaining - cnt);
        }
    }

    void run() {
        for (int len = 1; len <= end_length; ++len) {
            enumerate(1, len);
            std::cout << "through_length=" << len << " sorted_seeds=" << creepers + periodic
                      << " reach_creeper=" << creepers << " reach_cycle=" << periodic
                      << " distinct_cycles=" << cycles << " cached=" << known.size() << std::endl;
        }
    }
};

int main(int argc, char** argv) try {
    if (argc == 2 && std::string(argv[1]) == "--step") {
        std::string seed;
        while (std::cin >> seed) std::cout << as_string(next_counts(unpack(from_string(seed)))) << '\n';
        return 0;
    }
    if (argc != 2) throw std::invalid_argument("usage: verify_rats MAX_SORTED_LENGTH | --step");
    int len = std::stoi(argv[1]);
    if (len < 1 || len > mask) throw std::invalid_argument("length out of range");
    Verification(len).run();
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
