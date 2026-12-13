# Four certified independent-high neighborhood bounds

Let `F` contain no clique of size four and no independent set of size five. Assume that its vertices of degree at least ten form an independent set. Write `M(d)` for the most edges in such a graph on `d` vertices.

| Conclusion | Only necessary rooted case | Independent verification |
|---|---|---|
| `M(20) ≤ 96` | At least 97 edges, four high vertices, maximum degree thirteen, total degree shortfall at most two | [Proof](independent-high-sat-common/20-97-13-4-1.drat.xz) · [Replay](m20-97-portable-check.txt) |
| If `d=20` and at most three vertices are high, then `e(F) ≤ 95` | At least 96 edges forces precisely three vertices of degree thirteen and seventeen of degree nine | [Proof](independent-high-sat/20-96-13-3-1.drat) · [Replay](m20-three-portable-check.txt) |
| `M(22) ≤ 105` | At least 106 edges, four high vertices, maximum degree thirteen, total degree shortfall at most two | [Proof](independent-high-sat-common/22-106-13-4-1.drat.xz) · [Replay](m22-106-portable-check.txt) |
| `M(23) ≤ 110` | At least 111 edges, four high vertices, maximum degree thirteen, total degree shortfall at most one | [Proof](independent-high-sat-common/23-111-13-4-1.drat.xz) · [Replay](m23-111-portable-check.txt) |

The upper bounds need no assumption on how `F` arose. Its set of high vertices has size at most four. Every degree is also at most thirteen because each vertex neighborhood is a triangle-free graph with independence number at most four. If `F` has `h` high vertices and maximum degree `c`, then `2e(F) ≤ 9d + h(c−9)`. Inserting the target edge counts gives the single root configurations in the table.

Fix vertex zero at a vertex of degree thirteen and use the unique graph on its thirteen neighbors. All other high vertices then lie among its non-neighbors. Edges between high vertices are forbidden. Free degree slots at a low vertex measure its shortfall from degree nine, and free slots at a high vertex measure its shortfall from degree thirteen. Unary indicators enforce each shortfall and their summed budget. The 20-vertex three-high case has budget zero and uses only exact degrees, the forbidden cliques, and symmetry breaking. The 1,902-variable, 9,801-clause input for this case has a 22 KB DRAT proof checked using 5,697 resolution steps.

For the other three entries the CNF also applies a common-neighbor bound to each edge `vw` from a high vertex `v`. In `N_F(v)`, the non-neighbors of `w` induce a triangle-free graph with independence number at most three. Thus `w` has at most eight such non-neighbors, so `c_F(vw) ≥ d_F(v)−9`. Its common neighbors form an independent set, hence `c_F(vw)≤4`. In particular every edge incident to a degree-thirteen vertex has exactly four common neighbors in `F`.

The 22-vertex proof for 106 edges has 5,938 variables, 29,803 clauses and 4,117,541 checked resolution steps. Its CNF and proof SHA-256 hashes are `bd798bf86156dee52326048b0378ed116ca01467fe12fea66654685174ead95c` and `3350cb4394dc965f802654e86a9cd5ae2c46f8b39240f4db9154e970175d7fb1`. For the 20-vertex three-high case they are `8957dc0ffb3f66fb0affd9d2ec85c82fd8316d240c6a6d70ca77fd0ffaea5510` and `113ee7854a8ef47893141f3f71e8514cffe0f56b7784a3db608af3f851395e56`.

One standard-library program reconstructs and hashes all five certificates, including the smaller 107-edge proof sufficient for the regular theorem. The active proof file may be copied to any local path. [Standalone generator](verify_m22_107.py) · [DRAT checker source](drat-trim.c) · [Symmetry justification](regular-no-adjacent.md) · [Complete 13-vertex link catalog](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

```sh
cc -O2 drat-trim.c -o drat-trim
python3 verify_m22_107.py --case 20-96-three --proof 20-96-13-3-1.drat --checker ./drat-trim
python3 verify_m22_107.py --case 22-106 --proof 22-106-13-4-1.drat --checker ./drat-trim
```
