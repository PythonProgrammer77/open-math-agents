# Four labels characterize fixed donor-order and edge-count projections

Four exterior parts have sizes at most three. Each is a blue clique. For each pair of parts fix the order $n$ and edge count $h$ of its triangle-free Ramsey donor, and the endpoint degrees of its marked edge as prescribed by the two part sizes. Let $c_{ij}$ be the largest red matching between the two parts in any such marked donor. A joint blue-five-free projection exists **if and only if** one can give the vertices of each part distinct labels from four labels so that each pair of parts shares at most $c_{ij}$ labels.

For sufficiency, choose a donor for each pair whose matching covers the shared labels, and use the allowed row and column permutations to identify its matched endpoints. The four label classes are red cliques. A marked root can take any label missing from its own part and can join that red clique. The projection cannot contain a red five, since every occupied exterior part precludes its missing marked root and supplies at most one red-clique member.

## Abstract matching bounds

For part sizes $a,b$ and upper bound $k$ on the red matching, the absence of a blue five requires $k\ge a+b-4$. Indeed a bipartite graph with maximum matching at most $k$ has a vertex cover of size at most $k$, leaving at least $a+b-k$ mutually blue vertices. The obvious upper bound is $\min(a,b)$.

With the four part sizes sorted, there are 35 size vectors and 2,149 ordered cap vectors inside these ranges. A label is described by the subset of parts in which it occurs. Enumerating four such columns as an unordered multiset gives every possible label placement. Of the cap vectors, 1,551 permit four labels and 598 fail. There are 60 coordinatewise maximal failures and 28 orbits under permutations of equal-size parts.

For each of these 28, an independent finite check used a red edge variable for every cross-pair. It prohibited every matching of size one more than the prescribed cap and required a red edge in every five-set. This gave 26 checked DRAT refutations and two graphs. A second search solved all 28 cases in 477 states using only required red edges. From the current requirements in each block, choose an admissible red superset. A still-blue five-set forces a further red edge in at least one of its cross-pairs, which gives an exhaustive branch. All 596 impossible non-four-label profiles are already dominated by the 26 negative maximal cases.

Exactly two cap vectors admit an abstract blue-five-free graph while failing four labels, with pairs ordered 01, 02, 03, 12, 13, 23.

| Part sizes | Cap vector |
|---|---|
| 2, 2, 3, 3 | 1, 1, 1, 1, 1, 2 |
| 2, 3, 3, 3 | 1, 1, 1, 2, 2, 2 |

A three-part omits exactly one label. A pair of three-parts with cap two must omit different labels. A two-part that meets any such three-part in at most one label must contain its missing label. In the first case the two small parts must both consist of the two missing labels, exceeding their common cap one. In the second case the single small part would need all three distinct missing labels.

## The fixed-stratum condition closes both exceptions

There are exactly seven $(n,h)$ pairs producing a two-by-three crossing matrix with maximal matching at most one under the prescribed two tip degrees. At $(7,7),(8,8),(9,10),(10,12),(11,15),(12,20)$, every admissible matrix has exactly one red edge. At $(9,17)$ the red edges fill exactly one row. The eight labeled matrices are 1, 2, 4, 7, 8, 16, 32, and 56, using bit $3i+j$ for entry $ij$. **Every such matrix has a zero row on the two-vertex side.** The complete small catalogs and all relevant marked edges were rechecked directly.

For sizes 2,3,3,3, each large part has a small vertex that is blue to all of it. The pigeonhole principle gives one small vertex blue to two entire large parts. Their cap of two leaves four mutually blue vertices, giving a blue five with this small vertex.

For sizes 2,2,3,3, call the large parts $C,D$. In each small part, the vertices blue to all of $C$ and all of $D$ must be distinct, by the preceding four-vertex argument for $C,D$. The vertices in the two small parts that are blue to all of $C$ must be joined by a red edge, since $C$ is a blue triangle. The same holds for the vertices blue to all of $D$. These two disjoint red edges contradict the cap one between the small parts.

The argument applies more generally to any collection of independently relabelable pair-matrix families with the zero-row property whenever a two-by-three family has maximum matching at most one. Unions of entire fixed $(n,h)$ strata have this property.

## Sharpness for individually fixed donor graphs

Both abstract exceptions actually occur for six fixed marked donor graphs. The file `actual-donors.json` gives concrete graph6 records, ordered tip vertices, row and column labels, and all red crossing edges for both examples. The examples have respectively 18 and 22 red edges in the complete set of triple parts. All five-sets were checked.

Both counterexamples also occur when one fixes the six underlying donor graphs while allowing any eligible marked edge within each graph. There are 44 individual graph/tip-type choices whose two-by-three maximum matching is one and which admit a red two-edge column, meeting both rows. For example, order-seven catalog graph 12 with eight edges has exactly masks 9, 18 and 36. Six explicitly checked underlying graph identities and matrices giving each counterexample appear in `unmarked-examples.json`.

## Verification

Run the following commands in the extracted archive. The closure verifier regenerates the complete small Ramsey catalogs by vertex extension. The direct five-set search uses only Python’s standard library. The independent DRAT replay requires a C compiler.

```sh
sha256sum -c SHA256SUMS
cc -O2 drat-trim.c -o drat-trim
python3 verify_r35_closure.py
python3 replay_graph_proofs.py edge-proofs ./drat-trim
python3 direct_graph_search.py edge-proofs/results.json
python3 check_all_profiles.py edge-proofs/results.json
python3 donor_check.py . reference-examples.json regenerated-marked-donors.json
python3 unmarked_donors.py . regenerated-unmarked-donors.json
python3 check_donor_examples.py . unmarked-examples.json
```

The expected outputs include 26 external refutations, two verified graphs, 477 direct search states, the eight two-by-three matrices, and both kinds of donor counterexample. The reference input includes the original marked-donor examples from the parallel calculation. [McKay’s complete small Ramsey graph catalogs](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [DRAT-trim](https://www.cs.utexas.edu/~marijn/drat-trim/)
