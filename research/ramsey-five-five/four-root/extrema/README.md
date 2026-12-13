# Exact degree sequences at 21 vertices and 100 edges

[Download the complete verification archive](archive.md).

Let $F$ be a graph on 21 vertices with 100 edges, no four-clique, no independent five-set, and an independent set of vertices of degree at least ten. Exactly **nine degree sequences** occur. The table shows every possible multiset of degrees at least ten and the result of its check. Every unlisted low degree is nine.

| High degrees | Result | Low degrees below nine, or number of refutations |
|---|---|---|
| 12, 13, 13 | Realized | None |
| 13, 13, 13 | Excluded | 1 |
| 10, 11, 13, 13 | Realized | None |
| 10, 12, 12, 13 | Realized | None |
| 10, 12, 13, 13 | Realized | One eight |
| 10, 13, 13, 13 | Excluded | 1 |
| 11, 11, 12, 13 | Realized | None |
| 11, 11, 13, 13 | Realized | One eight |
| 11, 12, 12, 12 | Realized | None |
| 11, 12, 12, 13 | Realized | One eight |
| 11, 12, 13, 13 | Excluded | 66 |
| 11, 13, 13, 13 | Excluded | 1 |
| 12, 12, 12, 12 | Realized | One eight |
| 12, 12, 12, 13 | Excluded | 684 |
| 12, 12, 13, 13 | Excluded | 66 |
| 12, 13, 13, 13 | Excluded | 1 |
| 13, 13, 13, 13 | Excluded | 1 |

The tab-separated file `signatures.tsv` gives the complete status, the numbers of eights and nines in each realized sequence, and a graph6 witness or refutation count.

The high vertices form an independent set of size $h \le 4$. Every vertex has degree at most 13, since its neighbors induce a triangle-free graph with independence number at most four, and there is no such graph on 14 vertices. Thus $200 \le 13h+9(21-h)$, giving $h \ge 3$. Requiring the sum of the proposed high degrees and $9(21-h)$ to reach 200 gives precisely the 17 rows. For the nine realized rows this sum is 200 or 201, which also determines every low degree. Nine explicit graph6 records are checked by examining every four- and five-subset. The result classifies degree sequences. It leaves the number of isomorphism classes of extremal graphs open.

For a red-blue coloring of the complete graph on 43 vertices avoiding a monochromatic five-clique, suppose further that no monochromatic four-clique contains adjacent edges with same-color codegree at least ten. Then each monochromatic root neighborhood satisfies the independent-high condition. Any triangle using a heavy edge extends to a four-clique, since the triangle-free common-neighbor graph of an edge with codegree at least ten has minimum degree at least one. Indeed, an isolated vertex would leave a triangle-free graph on at least nine vertices with independence number at most three, contradicting $R(3,4)=9$. At any 21-vertex neighborhood attaining 100 edges, all incident same-color codegrees are at least eight, and at most one is eight. The table applies in each color independently when both neighborhoods attain this maximum.

In particular, if $D$ is the set of roots attaining the 21-vertex maximum in both colors, every edge of same-color codegree at most seven has both endpoints outside $D$. Among the vertices of $D$, the codegree-eight edges of each individual color form a matching.

## Covering the eight excluded rows

Each excluded multiset has a degree-13 vertex. Its neighbors induce the unique triangle-free graph of order 13 and independence number at most four. This graph is four-regular, with 26 edges. Five candidate rows contain at least three 13s and are refuted directly with just this link fixed.

For the two rows with precisely two 13s and high-degree sum at least 49, fix both of their whole neighborhoods. These are subsets of the same 17 low vertices. Distinct neighborhoods have intersections of size 9, 10, 11 or 12, giving 48, 10, 6 and 1 sufficient diagrams. A final diagram has identical neighborhoods. In this case one of the other high vertices has degree twelve. Among root relabelings under automorphisms of the fixed 13-link, choose a lexicographically minimal adjacency row for this third high vertex. If both remaining high vertices have degree twelve, first sort their two rows and minimize the first over the same automorphisms. This preserves an admissible labeling of every putative graph. Independent enumeration checks every labeled overlap map and membership in the expansion of the representatives. Each row has 66 refutations.

For the final row (12,12,12,13), the 17 low vertices split into the 13 neighbors $C$ of the high degree-13 root and four vertices $O$. The graph on these 17 vertices has $100-49=51$ edges. Since $e(C)=26$, there are $25-e(O)$ edges from $C$ to $O$. Let $s_1,s_2,s_3$ be the sizes of the intersections of $C$ with each of the three degree-12 neighborhoods. Counting degrees on $C$ gives

```
sum of degrees on C = 2·26 + (25−e(O)) + 13 + s₁+s₂+s₃.
```

The 17 low vertices together have a degree shortfall of two from nine, so the left side is at least $13·9-2=115$. Hence $s_1+s_2+s_3 \ge 25+e(O)$. Designate a degree-12 vertex having maximum intersection. Its intersection is at least nine and bounds the other two intersections above. For its neighborhood, enumerate every one of the 12 triangle-free graphs on 12 vertices with independence number at most four. Identifying induced isomorphic subsets of size 9 through 12 with subsets of $C$ gives 684 sufficient diagrams. An independent labeling check examines 75,192 induced-subset maps across the twelve graphs.

The CNFs forbid every four-clique and independent five-set, fix the high degrees, cap the other degrees by nine, and require a total of at least 100 edges. They enforce certain implied bounds to accelerate verification. If a vertex of degree $d$ is adjacent to $x$, its common-neighbor count with $x$ is at most four, because the common neighbors are independent. It is at least $d-9$, because the other neighbors avoiding $x$ are triangle-free and have independence number at most three. Only interchangeable unmarked vertices are sorted by their adjacency to the marked 13-link. The complete proof inputs are reconstructed by an independently written encoder. Each input and proof must match its SHA-256 digest and pass the supplied DRAT checker.

## Reproduction

The release contains nine graph6 witnesses, 821 DRAT proofs, and independent checks for the domain of 17 rows, the overlap covers, and the certificate for the accompanying four-donor exclusion. It also contains the earlier 68-proof certificate that 100 is the sharp maximum at order 21. Run these commands in the unpacked directory using Python 3 and a C compiler.

```sh
sha256sum -c SHA256SUMS
cc -O2 drat-trim.c -o drat-trim
python3 verify_r35_closure.py
python3 verify_21_overlap.py double13.json
python3 verify_mixed_overlaps.py
python3 replay_extrema.py
python3 verify_four_donors.py
```

The expected final outputs report 10,089 verified extension isomorphisms and no graph at order 14, 75,192 mixed labeled subset maps, 821 regenerated CNFs with all DRAT checks verified, and exact donor dual value $2481/2$. Each proof is replayed separately. The earlier maximum certificate has its own manifest and instructions inside `m21-certificate.tar.gz`. See `extremal-overlaps.md` for simultaneous common-edge lower bounds and `reciprocal-donor-result.md` for the scope of the four-donor exclusion.

The graph6 catalogs come from Brendan McKay’s collection, whose small triangle-free strata are checked in the release by successive vertex extension. DRAT proofs are checked with the bundled C source of DRAT-trim. [McKay’s Ramsey graph data](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [DRAT-trim](https://www.cs.utexas.edu/~marijn/drat-trim/)
