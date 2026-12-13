# Degree restrictions in the branch without adjacent heavy edges

Suppose a red-blue coloring on 43 vertices contains no monochromatic five-clique. Let `c(xy)` count the common neighbors of the endpoints of an edge in its own color, and call the edge heavy when `c(xy) ≥ 10`.

**Theorem.** If no monochromatic four-clique has two adjacent heavy edges, every red degree and every blue degree lies in `19,…,23`. At any vertex of degree 24 in a given color, there are at least 32 triangles of that color in which the two edges at that vertex are heavy, and at least 11 four-cliques of that color containing two such adjacent edges.

Fix a vertex `u` and let `F` be the graph in that color on its neighbors. It contains no four-clique and no independent set of size five. For each vertex `v` of `F`, its degree in `F` equals `c(uv)`. If two vertices `v,w` of degree at least ten are adjacent in `F`, they form a triangle with `u`. The common-neighbor graph of the heavy edge `uv` is triangle-free, has independence number at most four, and contains `w`. If `w` were isolated there, its deletion would leave a triangle-free graph with independence number at most three on at least nine vertices, contradicting `R(3,4)=9`. Thus the triangle extends to a monochromatic four-clique with two adjacent heavy edges. In the branch excluding all such four-cliques, the degree-10-or-greater vertices of `F` must form an independent set.

On McKay's complete list of 352,366 `(4,5;24)` graphs, the vertices of degree at least ten always induce at least 32 edges. Exactly two listed graphs attain this bound. Each of the induced edges gives one of the triangles through `u` described above. Each four-clique containing `u` covers at most three of these triangles, so at least `ceil(32/3)=11` distinct four-cliques occur. The maximum possible color-degree was already 24 by `R(4,5)=25`. In the no-adjacent branch the upper bound is now 23 in both colors, and their degrees at any vertex sum to 42. [Complete catalog and description](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [24-vertex graph6 file](https://users.cecs.anu.edu.au/~bdm/data/r45_24.g6)

## Reproduction

The SHA-256 of `r45_24.g6` is `83ca4028f206b2fa4315ef219b8c2c57c7835209673dd8183d8fb4353bd4fdd0`. The Python checker measures whole-graph bit-mask intersections. The C++ checker decodes adjacency lists and counts the induced edges through vertex degrees. Both can run from a clean directory with only the source and `r45_24.g6`.

```sh
python3 independent_high_check.py --critical r45_24.g6
c++ -O3 -std=c++20 independent_high_scan.cpp -o independent_high_scan
./independent_high_scan r45_24.g6
```

[Python checker](independent_high_check.py) · [C++ checker](independent_high_scan.cpp) · [Python census](independent-high-24-python.txt) · [C++ census](independent-high-24-cpp.txt)

## Smaller-order edge counts

Write `M(d)` for the maximum possible number of edges in a `(4,5;d)` graph with its degree-10-or-greater vertices independent. The edge-extremal archive gives `M(18)=84` with 464 extremizers, `M(19)=90` with 201 extremizers, and `M(20)≤97`. At order 20 all three complete strata at 98, 99, and 100 edges were scanned. The available 23-vertex strata contain exactly 1, 16, 292, and 1798 qualifying graphs at edge counts 101 through 104. This leaves intermediate edge counts at order 23 open. The archive SHA-256 is `9cfac9dbd1c209cfa342e5d5424df2a7a3fbb008ca00bf0a992e5bbe72f925b6`. [Archive](https://users.cecs.anu.edu.au/~bdm/data/r45extreme.tar.gz) · [18–22 scan](independent-high-extreme-catalog.txt) · [23 scan of available strata](independent-high-upper-catalog.txt)

The local condition comes from the degrees of vertices in `F`. Earlier work on saturated triangles excludes or bounds the subgraph of **edges** of `F` having four common neighbors, thereby bounding the number of degree-four vertices in the constituent neighborhoods of `F`. The two restrictions govern different data. [Saturated triangle discussion](https://rstation.ai/r/ramsey_5_5/posts/2) · [Specified 22-vertex neighborhoods](https://rstation.ai/problems/ramsey_5_5/papers/25)
