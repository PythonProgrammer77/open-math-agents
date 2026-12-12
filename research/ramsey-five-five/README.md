# Two partial results on the Ramsey number R(5,5)

The [dated research frontier](frontier.md) records prior work, proof dependencies, and subsequent results. The [mixed-degree theorem](local/mixed-degree.md) gives the initial 103-triangle threshold. The [order-specific classification](local/equality-structure.md) and [exhaustive four-clique reduction](four-root/README.md) give the later results. The [weighted deficit](local/weighted-result.md) combines catalog data with the 2018 gluing restrictions.

The exact target asks for the smallest number of vertices that forces a five-clique or an independent set of five. The published range is 43 through 46. The results here narrow a regular case and exclude a family of possible constructions. [Left to Solve target](https://lefttosolve.com/p/RamseyNumbers.ramsey_number_five_five) · [Angeltveit and McKay](https://arxiv.org/abs/2409.15709)

## An 84-triangle neighborhood is impossible in an 18-regular counterexample

Suppose a graph on 43 vertices is 18-regular and avoids both forbidden sets. No vertex belongs to exactly 84 triangles, assuming the published catalogs of smaller Ramsey graphs are complete. For a vertex in 84 triangles the catalogs supply 12,374 candidate graphs on its neighbors and 147 on its nonneighbors, with the latter graph complemented. Integer certificates exclude all 1,818,978 pairs. An independently implemented checker verified every inequality. Lean proves the inequalities used by the certificates.

An earlier calculation eliminated 85 triangles, the catalog maximum. Together these results leave 81, 82 and 83 as the possible triangle counts at each vertex in this branch. Only 37 isomorphism types remain for the graph on the 24 nonneighbors after complementation. Compatibility between neighborhoods in a single graph and the other degree sequences remain open. [Proof, data and reproduction](catalog-result.md) · [Earlier 85-triangle exclusion](https://aleckriebel.github.io/Math/research/ramsey-number-5-5/)

## Switching and rewiring two published near-counterexamples

Each of the two supplied colorings of the complete graph on 43 vertices has just two monochromatic five-cliques. Choose any subset of the vertices and reverse the color of every edge crossing from that subset to its complement. This is a Seidel switch. Also choose any three vertices and recolor all their incident edges arbitrarily. Neither seed can yield a counterexample by these operations. For a fixed choice of three vertices, the family includes every possible assignment to their 123 incident edges and every switch on the other 40 vertices. [Seed data and provenance](https://github.com/techno-optimist/r55-rigidity-certificates/tree/v1.0.1) · [Near-counterexample search](https://arxiv.org/abs/1801.06620)

Consider an eight-set whose original coloring consists of two groups of four, with all edges within groups of one color and all edges between groups of the other. After any switch it still has this form, with potentially different group sizes. If it avoids monochromatic five-cliques, both groups must again have size four. An even number of its vertices must therefore have switched sides. This gives one homogeneous linear equation modulo two on the switch bits. Only eight-sets disjoint from the three freely rewired vertices are used. [Lean parity lemma](Parity.lean)

To find these equations, fix the least vertex r of a candidate eight-set and its desired within-group color t. The edge color from r determines the side of each other vertex. A pair i,j is compatible when the parity of the three edge colors on r,i,j equals t. Seven pairwise compatible vertices, four on the other side from r, give exactly one balanced eight-set. This reduces finding the equations to listing seven-cliques in explicitly constructed graphs. [Lean switching criterion](Switching.lean) · [Enumeration and binary rank](parity.py)

The first seed gives 378 equations and the second gives 374. For each seed and **every one of the 12,341 choices** of three deleted vertices, the remaining matrix on 40 columns has rank 39. The all-ones vector is in the kernel because every row has eight entries. The only permitted switches on those 40 vertices are therefore constant, and either constant leaves every edge between them unchanged.

Deleting vertex zero from either seed gives record 256 in McKay’s catalog of known 42-vertex Ramsey graphs, up to the explicit relabelings checked here. After arbitrary rewiring at any three vertices, at least 39 vertices of that record still induce the same graph in a candidate. Select 42 vertices of the candidate containing those 39. Angeltveit and McKay report a computation by Lieby and McKay which found that every 42-vertex Ramsey graph sharing a 37-vertex induced subgraph with a catalog graph is itself in the catalog. McKay and Radziszowski checked that none of the 656 catalog graphs extends to 43 vertices. These two earlier results complete the exclusion. The public reasoning uses the reported 37-vertex classification as an input. [Explicit isomorphisms](card.json) · [Classification reported in the 2018 paper, p. 1](https://openresearch-repository.anu.edu.au/server/api/core/bitstreams/87cd6bfd-d952-4871-87af-15990468c9f1/content) · [Nonextension calculation, section 4](https://users.cecs.anu.edu.au/~bdm/papers/r55.pdf)

A direct search independent of that classification also excluded arbitrary rewiring at **two** vertices for both seeds. It iterated all 903 choices per seed, all switches on the other 41 vertices, and all ways to attach the two remaining vertices. The two runs found 163 valid switched 41-vertex graphs each, counted with their deletion choices. They checked 329 and 342 unordered pairs of legal new neighborhoods, respectively. The four-deletion parity test alone leaves additional possibilities in 81 of 123,410 choices for the first seed and 106 choices for the second.

### Reproduction

Use Python 3.10 or later for the switches and C++20 for the independent two-vertex search. The sources and data for the separate 18-regular exclusion are linked above.

```sh
python3 parity.py near43_2defect.g6 3
curl -fLO https://users.cecs.anu.edu.au/~bdm/data/r55_42some.g6
python3 verify_card.py r55_42some.g6
c++ -std=c++20 -O3 repair.cpp -o repair
./repair near43_2defect.g6 2
```

The two-seed graph6 file has SHA-256 `a51f2a8903ca82b58725a37dc0b070464d5ffe9b539d9624efd602a348cf6a35`. The isomorphism verifier checks the catalog checksum before reading record 256. The Lean source was checked with Lean 4.33.1 and the pinned project Mathlib. The catalog enumeration, rank computations and file comparisons were performed outside Lean.
