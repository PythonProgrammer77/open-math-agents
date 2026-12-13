# Independent replay of the weighted private-class projection

The private class belongs to an ordered pair of roots of a red four-clique. Its graph is a red/blue coloring with no monochromatic four-clique. The two intersecting red contact sets are triangle-free, and their shared part is red-independent. At a common-link order \(c\), a donor with \(h\) internal edges contributes the score \((2c-19)/h\). The implementation represents all scores as integers by multiplying by 5,354,228,880.

The first checker enumerates each oriented edge of every triangle-free donor with independence number at most four. It canonizes its induced contact graph before expanding arbitrary vertex labels, and records the shared subset as a separate mask in that arbitrary order. This gives 49 uncolored canonical contact graphs, 34,667 labeled contact graphs and 1,079,105 distinct labeled graph and shared-subset pairs. In each private host the checker enumerates the triangle-free subsets. A bit-set index finds the highest scoring second contact set with the specified intersection. It starts with an empty answer at each host order.

| Private order | Complete (4,4) catalog | Marginal sum attained | Strictly smaller joint optimum | Impossible |
| --- | ---: | ---: | ---: | ---: |
| 17 | 1 | 847 | 727 | 4 |
| 16 | 2 | 1,269 | 309 | 0 |
| 15 | 640 | 1,510 | 67 | 0 |

All 4,733 rows match the originating score table, including every individual marginal and joint score. [Source](check_scores.cpp) · [Donor counts](donor-counts.txt) · [Independent scores](independent-weights.tsv)

The second checker reconstructs each separate marked-edge score from the diagonal of the order-17 table. For an edge pair with summed-score loss \(a_{ij}\), any true edge losses obey \(x_i+x_j\ge a_{ij}\). The strongest fractional matching penalty is half the maximum assignment value of the symmetric six-by-six matrix \((a_{ij})\), with zero diagonal and zeros for missing constraints. Indeed, symmetrizing a permutation gives a feasible fractional matching after dropping its diagonal. Conversely any fractional matching gives a symmetric doubly stochastic matrix by placing its vertex slacks on the diagonal. Decomposing that matrix into permutations proves the reverse inequality. A subset dynamic program computes the maximum assignment value.

Every labeled degree choice contributes its stabilizer order divided by its frame stabilizer order. Summing these contributions computes the orbit count. The checker reproduces all 8,097 recorded frame rows and all aggregate values. Of 7,734,903 input populations, 310,901 receive a sharper score. The comparison excludes 15,301 populations on 700 frames, including 15,171 excluded by an individual pair. This leaves **7,719,602** populations at this stage. The count uses the same degree-24 and prior transversal-score inputs as the original ledger. [Source](check_ledger.cpp) · [Complete ledger](independent-ledger.tsv) · [Counts](ledger-counts.txt)

```sh
c++ -O3 -std=c++20 check_scores.cpp -o check-scores
c++ -O3 -std=c++20 check_ledger.cpp -o check-ledger
./check-scores /path/to/catalogs recovered-scores.tsv
cmp recovered-scores.tsv independent-weights.tsv
./check-ledger recovered-scores.tsv /path/to/frames.tsv /path/to/four-root-h24.tsv /path/to/transversal-audit/score-loss.tsv recovered-ledger.tsv
cmp recovered-ledger.tsv independent-ledger.tsv
```

The catalog directory contains McKay's \(r(3,5)\) graph6 files at orders 3 through 13 and the \(r(4,4)\) files at orders 15 through 17. The two graphs at order two are generated directly. The input manifest identifies every external dataset, including the three frame inputs. [Input digests](input-sha256.txt) · [McKay's Ramsey graph catalogs](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)
