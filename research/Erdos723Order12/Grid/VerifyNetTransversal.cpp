// Enumerate balanced lines in the supplied 144-row array of coarse symbol labels.
#include <algorithm>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Row = std::vector<int>;

struct Search {
    std::vector<Row> rows;
    std::vector<int> remaining, chosen;
    std::vector<std::vector<int>> strips;
    std::vector<int> stripQuota;
    std::ofstream output;
    unsigned long long count = 0, nodes = 0;

    bool available(int cell) const {
        for (int label : rows[cell]) if (remaining[label] == 0) return false;
        return true;
    }

    void update(int cell, int delta) {
        for (int label : rows[cell]) remaining[label] += delta;
    }

    void visit(int open) {
        ++nodes;
        if (open == 0) {
            for (int left : remaining) if (left != 0) throw std::logic_error("unfinished quota");
            ++count;
            for (int cell : chosen) output << cell << ' ';
            output << '\n';
            return;
        }
        int best = -1;
        long long minimum = 10000001;
        for (int j = 0; j < int(strips.size()); ++j) {
            if ((open & (1 << j)) == 0) continue;
            int n = 0;
            for (int cell : strips[j]) n += available(cell);
            int k = stripQuota[j];
            if (n < k) return;
            long long options = 1;
            for (int i = 1; i <= k; ++i) {
                options = std::min(10000000LL, options * (n-i+1) / i);
            }
            if (options < minimum) {
                best = j;
                minimum = options;
            }
        }
        choose(open ^ (1 << best), best, 0, stripQuota[best]);
    }

    void choose(int open, int strip, int first, int need) {
        if (need == 0) {
            visit(open);
            return;
        }
        const auto& cells = strips[strip];
        for (int i = first; i+need <= int(cells.size()); ++i) {
            int cell = cells[i];
            if (!available(cell)) continue;
            chosen.push_back(cell);
            update(cell, -1);
            choose(open, strip, i+1, need-1);
            update(cell, 1);
            chosen.pop_back();
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    std::ifstream input(argv[1]);
    int total;
    if (!(input >> total) || total <= 0 || total > 156) return 3;
    Search search;
    search.remaining.resize(total);
    for (int& n : search.remaining) if (!(input >> n) || n <= 0 || n > 12) return 3;
    std::string line;
    std::getline(input, line);
    while (std::getline(input, line)) {
        std::istringstream cells(line);
        Row row;
        int label;
        while (cells >> label) {
            if (label < 0 || label >= total) return 3;
            row.push_back(label);
        }
        if (row.empty() || (!search.rows.empty() && row.size() != search.rows[0].size())) return 3;
        search.rows.push_back(row);
    }
    if (search.rows.size() != 144) return 3;

    std::map<int, std::vector<int>> best;
    for (int j = 0; j < int(search.rows[0].size()); ++j) {
        std::map<int, std::vector<int>> groups;
        for (int i = 0; i < 144; ++i) groups[search.rows[i][j]].push_back(i);
        if (groups.size() > best.size()) best = std::move(groups);
    }
    for (const auto& [label, cells] : best) {
        if (int(cells.size()) != 12*search.remaining[label]) return 3;
        search.strips.push_back(cells);
        search.stripQuota.push_back(search.remaining[label]);
    }
    if (search.strips.size() > 12) return 3;
    search.output.open(argv[2]);
    if (!search.output) return 5;
    search.visit((1 << search.strips.size()) - 1);
    std::cout << argv[1] << " " << search.count << " transversals in " << search.nodes << " nodes\n";
}
