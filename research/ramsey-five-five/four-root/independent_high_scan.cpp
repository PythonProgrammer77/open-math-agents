#include <algorithm>
#include <bit>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>

int main(int argc, char** argv) {
    std::map<int, std::map<int, long long>> good;
    std::map<int, long long> all;
    std::map<int, int> least;
    std::map<int, long long> achievers;
    std::map<int, std::vector<long long>> first_indices;
    std::string line;
    for (int file = 1; file < argc; ++file) {
        std::ifstream handle;
        if (std::string(argv[file]) != "-") handle.open(argv[file]);
        std::istream& input = std::string(argv[file]) == "-" ? std::cin : handle;
        if (!input) return 2;
        while (std::getline(input, line)) {
            const int n = line[0] - 63;
            std::vector<unsigned> adj(n);
            int pos = 0, edges = 0;
            for (int y = 0; y < n; ++y) for (int x = 0; x < y; ++x, ++pos) {
                if ((line[1+pos/6] - 63) & (32 >> (pos%6))) {
                    adj[x] |= 1u << y;
                    adj[y] |= 1u << x;
                    ++edges;
                }
            }
            ++all[n];
            unsigned heavy = 0;
            for (int x = 0; x < n; ++x) if (std::popcount(adj[x]) >= 10) heavy |= 1u << x;
            int twice = 0;
            for (int x = 0; x < n; ++x) if ((heavy >> x) & 1u) twice += std::popcount(adj[x] & heavy);
            if (twice == 0) ++good[n][edges];
            if (!least.contains(n) || twice/2 < least[n]) {
                least[n] = twice/2;
                achievers[n] = 0;
                first_indices[n].clear();
            }
            if (twice/2 == least[n]) {
                ++achievers[n];
                if (first_indices[n].size() < 3) first_indices[n].push_back(all[n]);
            }
        }
    }
    for (auto [n,total]: all) {
        std::cout << "n " << n << " all " << total << " independent-high by edges";
        for (auto [e,count]:good[n]) std::cout << ' ' << e << '=' << count;
        std::cout << " minimum induced heavy edges " << least[n] << " attained " << achievers[n]
                  << " first one-based indices";
        for (auto i:first_indices[n]) std::cout << ' ' << i;
        std::cout << '\n';
    }
}
