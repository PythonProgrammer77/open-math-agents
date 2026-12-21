// Independent search for a 12-point set with all prescribed label counts.
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>

using Row = std::array<int, 7>;
struct Search {
    std::vector<Row> rows;
    std::vector<int> quota;
    std::vector<std::vector<int>> buckets;
    std::array<int, 12> chosen{};
    std::ofstream output;
    unsigned long long count = 0;
    unsigned long long nodes = 0;

    bool available(int cell) const {
        for (int label : rows[cell]) {
            if (quota[label] == 0) return false;
        }
        return true;
    }

    void visit(int open, int depth) {
        ++nodes;
        if (open == 0) {
            for (int left : quota) if (left != 0) throw std::logic_error("unfinished quota");
            ++count;
            for (int cell : chosen) output << cell << ' ';
            output << '\n';
            return;
        }

        int best = -1, minimum = 13;
        for (int j = 0; j < 12; ++j) {
            if ((open & (1 << j)) == 0) continue;
            int options = 0;
            for (int cell : buckets[j]) options += available(cell);
            if (options == 0) return;
            if (options < minimum) {
                best = j;
                minimum = options;
            }
        }
        for (int cell : buckets[best]) {
            if (!available(cell)) continue;
            chosen[depth] = cell;
            for (int label : rows[cell]) --quota[label];
            visit(open ^ (1 << best), depth + 1);
            for (int label : rows[cell]) ++quota[label];
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    std::ifstream input(argv[1]);
    int total;
    if (!(input >> total) || total <= 0 || total > 84) return 3;
    Search search;
    search.quota.resize(total);
    for (int& v : search.quota) if (!(input >> v) || v <= 0 || v > 12) return 3;
    search.rows.resize(144);
    for (Row& row : search.rows) {
        for (int& v : row) if (!(input >> v) || v < 0 || v >= total) return 3;
    }

    for (int axis = 0; axis < 7; ++axis) {
        std::map<int, std::vector<int>> lines;
        for (int i = 0; i < 144; ++i) lines[search.rows[i][axis]].push_back(i);
        if (lines.size() != 12) continue;
        for (const auto& [label, cells] : lines) {
            if (search.quota[label] != 1 || cells.size() != 12) return 3;
            search.buckets.push_back(cells);
        }
        break;
    }
    if (search.buckets.empty()) return 4;
    search.output.open(argv[2]);
    if (!search.output) return 5;
    search.visit((1 << 12) - 1, 0);
    std::cout << argv[1] << " " << search.count << " transversals in " << search.nodes << " nodes\n";
}
