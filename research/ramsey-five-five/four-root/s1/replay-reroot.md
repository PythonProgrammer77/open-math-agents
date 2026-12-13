# Replaying the complementary mark analysis

Python 3 and a C++20 compiler reproduce the incidence data. The graph6 inputs, source signatures and marked-edge roles are under `inputs`. Their public catalog provenance is documented in `reroot-results.md`. Run the following from the extracted source directory.

```sh
python3 genuine_reroot.py --p 47
python3 genuine_reroot.py --p 48
c++ -O2 -std=c++20 audit_genuine.cpp -o audit_genuine
./audit_genuine inputs/root/matching-link-roles.tsv inputs/catalog/extrema-certificate/signatures.tsv
cmp genuine-P47-patterns.tsv audit-P47-patterns.tsv
cmp genuine-P48-patterns.tsv audit-P48-patterns.tsv
python3 frontier_reroot.py
lean -j1 ComplementCounts.lean
```

Extract the proof archives in the same directory. An ordinary build of drat-trim checks all the certificates. The auxiliary checker configuration changes only its initial dynamically resizable allocation and hash-bucket count from 1,000,000 to 16,381 to reduce repeated startup costs for the small cases. The order-13 ledger was also fully verified using the original checker defaults.

```sh
cc -O2 inputs/catalog/drat-trim.c -o drat-trim
python3 universal_drat.py --p 47 --orders 13 12 --checker "$PWD/drat-trim"
python3 replay_genuine_local.py 48 13 --checker "$PWD/drat-trim"
python3 replay_genuine_local.py 48 12 --checker "$PWD/drat-trim"
python3 maximum_drat.py --p 48 --order 11 --checker "$PWD/drat-trim"
```

The checker reconstructs each CNF from its graph6 donor and its complete source cell data. The finite source models pin the indicated triangle-free induced graph, allow each permissible assignment of contact types to it, and leave the other low-low adjacencies as Boolean variables. The four high vertices form an independent set. Clauses forbid all red four-cliques and independent five-sets and enforce the exact low-degree budget. Identical fixed outside types may be permuted, and the pinned donor can be relabeled by any automorphism. Lexicographic symmetry clauses select a representative within those actions. When the donor is vertex-transitive a necessary nonempty class may be assigned to its first vertex. The positive-control program fixes every edge of each of eight genuine equality graphs in the same local encoder and checks the recovered graph directly. Set `CADICAL` to a CaDiCaL executable to run `python3 positive_controls.py` and regenerate SAT traces.
