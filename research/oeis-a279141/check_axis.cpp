// Direct simulation of the five physical Rule 137 cells. Rows store deviations
// from the alternating background. Each 64-bit word spans 64 physical columns.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Word = std::uint64_t;

int main(int argc, char** argv) {
    const int limit = argc == 2 ? std::atoi(argv[1]) : 4096;
    if (limit < 24 || limit > 16384) return 2;
    const int words = (limit + 64) / 64 + 1;
    std::vector<Word> current((limit + 3) * words), next(current.size());
    current[0] = 1;
    std::uint64_t count = 0;
    for (int t = 0; t <= limit; ++t) {
        const Word bg = (t & 1) ? ~Word{0} : Word{0};
        const auto axis = [&](int x) { return ((current[x / 64] ^ bg) >> (x % 64)) & 1; };
        for (int j = 0; t >= 24 && 4*j + 16 <= t; ++j) {
            const bool first = axis(4*j+2), second = axis(4*j+4);
            const bool phase = j % 2 == 0 ? t % 2 == 0 : (t + j/2) % 3 != 2;
            if (first != second || first != phase) {
                std::cerr << "Mismatch at stage " << t << ", pair " << j << '\n';
                return 1;
            }
            ++count;
        }
        if (t == limit) break;
        for (int y = 0; y <= t+1; ++y) {
            const Word* row = &current[y*words];
            const Word* below = &current[(y == 0 ? 1 : y-1)*words];
            const Word* above = &current[(y+1)*words];
            for (int i = 0; i <= (t+1-y)/64; ++i) {
                const Word p = row[i] ^ bg;
                const Word west = ((row[i]<<1) | (i == 0 ? (row[i]>>1)&1 : row[i-1]>>63)) ^ bg;
                const Word east = ((row[i]>>1) | (row[i+1]<<63)) ^ bg;
                const Word north = above[i] ^ bg, south = below[i] ^ bg;
                const Word allOff = ~(east | west | north | south);
                const Word odd = east ^ west ^ north ^ south;
                next[y*words+i] = ((~p & allOff) | (p & odd)) ^ ~bg;
            }
        }
        current.swap(next);
    }
    std::cout << "Checked both hypotheses on " << count << " pairs of stage and spatial index through stage "
              << limit << ".\n";
}
