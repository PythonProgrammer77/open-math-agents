# Forced opposite common neighborhoods in the sparse-exception branch

Assume a red/blue coloring on 43 vertices with neither monochromatic five-clique nor a monochromatic four-clique containing two high edges with a common endpoint. An edge is high when its same-color codegree is at least ten. Assume the sum of squared red-degree deviations from 21 is one, orient red so that the exceptional vertex has red degree 20, and pick a red neighbor of that vertex whose red neighborhood has 100 edges and four red high neighbors including the exceptional vertex.

The earlier rerooting certificates force the four red codegrees at this site to be 11,12,12,12. The four high neighbors form an opposite blue four-clique. **Two disjoint edges of this blue four-clique have codegrees 12 and 13, or 13 and 13.** The other four edges have codegrees eight or nine. In particular at least one common blue neighborhood is the unique triangle-free order-13 graph with independence number at most four. The surviving mark tables comprise seven with high codegrees 12 and 13, and three with two 13s. They have 343 labelled splits into the 17 low red neighbors and 21 blue neighbors of the original center, supported by 59 possible red contact multisets. These are necessary conditions; existence of an order-43 graph remains open.

The pool of 17 low red neighbors induces a graph `F` with red degrees `9 − t(x)`, where `t(x)` is the number of red contacts with the four high vertices `Q`. For a red-independent set `S` in `F`, every vertex of `Q` outside its contact union can be added to `S`. Conversely a red-independent set in `F ∪ Q` splits into its low part and a set disjoint from those contacts. This proves the exact Hall-type inequality used for independent sets of sizes two through five in `fixed47.py`. A red triangle in `F` is forbidden if the masks of all three vertices have a common bit. Red four-cliques in `F` are forbidden. The resulting 17-vertex Ramsey constraints are equivalent to the full 21-vertex local Ramsey conditions.

For each high vertex with red degree `h`, its red-neighbor set `X` within `F` is triangle-free with independence number at most four. Every vertex of `X` has between `h − 9` and four red neighbors there. Its red neighbors form an independent set, while its red nonneighbors induce a triangle-free graph with independence number at most three, of order at most eight by `R(3,4)=9`. The complete graph catalogs also confirm these intervals directly. Write `Y=F\X`. Since `e(F)=53` and `d_F(y)=9−t(y)`, the edge counts satisfy `e(Y)=100−9h−Σ_{y∈Y}t(y)+e(X)`. The complete `(3,5;11)` and `(3,5;12)` catalogs bound `e(X)` by 15 through 22, and 20 through 24. The linear ordering of equal-mask vertices in the CNF chooses an admissible representative of each graph under permutations inside those contact classes.

One hundred and seventy-one individual fixed-contact refutations and 29 complete maximum-12 families with 12 possible donors each give 519 independently replayed DRATs in this supplement. The first 154 individual refutations force a blue 13. The final 17 exclude a matching with codegrees 11 and 13. The complete source-to-opposite table is computed independently in Python by a bounded margin decomposition and in C++ by assigning the double-contact cells after Möbius inversion. All 122 rows, including every canonical source ID and all 3,852 baseline labelled split multiplicities, agree. The sorted raw ledger SHA-256 is `5f2689ee87151beb4556f10881c941a08a9583c95014b743dcc6f6d9de824af8`.

`HallContacts.lean` kernel-checks the contact criterion with Mathlib's `SimpleGraph` and actual clique freeness. `Receiver13.lean` verifies the explicit circulant graph with steps ±1 and ±5 modulo 13. The common blue nonneighbors of either endpoint of an edge induce a blue four-vertex path and a unique isolated vertex. A red-triangle-free four-subset of that five-set must occupy precisely the path. The isolated vertex sees two blue neighbors of each endpoint. The accompanying independent catalog check supplies the isomorphism to the distributed graph6 input. The two concrete extremal local examples in this bundle have 114 and 113 red triangles, respectively, so their identical contact multiset does not imply that they are isomorphic.

Extract the original reroot source, maximum-13 source and this supplement in one directory. Verify each bundle manifest before extraction. The compact summary and the full independent replay run with

```sh
python3 source_table_ledger.py
c++ -O2 -std=c++20 -o audit_source_support audit_source_support.cpp
./audit_source_support inputs/root/matching-link-roles.tsv inputs/catalog/extrema-certificate/signatures.tsv
python3 certified_receivers.py
python3 certified_receivers.py --checker /absolute/path/to/drat-trim
python3 check_receiver13.py
```

For the Lean files, use Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. `check_hall.py` accepts the compiled Mathlib project location through `RAMSEY_LEAN_PROJECT` and the Lean executable through `LEAN`. The second file imports only Lean core.
