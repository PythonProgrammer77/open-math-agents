# The four heavy neighbors at a degree-19 extremal root

Let \(G\) be a red-blue coloring of the complete graph on 43 vertices with no monochromatic five-clique. Call an edge heavy when its endpoints have at least ten common neighbors in its color. Assume no monochromatic four-clique contains two adjacent heavy edges. If a vertex of red degree 19 belongs to 90 red triangles, it has four red-heavy neighbors and their ambient red degrees sum to at least 86. The conclusion applies to either color.

Write \(u\) for the root and \(F=G[N_R(u)]\) for its red link. Two heavy red neighbors of \(u\) cannot be adjacent in \(F\). Indeed, a red triangle containing two incident heavy edges extends to a red four-clique. Inside the triangle-free common-neighbor graph of a heavy edge, an isolated vertex would leave at least nine vertices with neither a triangle nor an independent four-set. This contradicts \(R(3,4)=9\). The ambient degrees lie between 19 and 23 by the separate 24-vertex independent-high census.

The complete published 90-edge layer on 19 vertices has 5,887,380 graphs. Exactly 201 have independent vertices of local degree at least ten. In all of them that set \(Q=(q_0,q_1,q_2,q_3)\) has size four. The order uses the source graph6 labels. The checker reads the complete archive, tests every record, and matches the retained graph6 strings and their one-based source indices. The original archive has SHA-256 9cfac9dbd1c209cfa342e5d5424df2a7a3fbb008ca00bf0a992e5bbe72f925b6. The uncompressed 90-edge member has SHA-256 c6d7437608a6ff87c969ea1628fead0f885a55cc2c788d458f9eded6c237d8a0. [Source archive](https://users.cecs.anu.edu.au/~bdm/data/r45extreme.tar.gz) · [Retained source records](catalog-201.tsv)

For fixed ambient degrees \(D_i\) at these four vertices, let \(x_m\) count blue neighbors of \(u\) whose red neighbors in \(Q\) have four-bit mask \(m\). There are 23 such vertices. The mask zero is excluded by the blue four-clique \(Q\). A singleton at \(q_i\) is blue to the other three vertices of \(Q\). Those singletons, including any already in \(F\), form a red clique together with \(q_i\), so there are at most three at each position. The prescribed \(D_i\) fix all four red incidence sums.

For each pair, write \(J_{ij}=|N_F(q_i)\cap N_F(q_j)|\). Its own blue codegree is
\[
42-D_i-D_j+J_{ij}+\sum_{m\supseteq\{i,j\}}x_m.
\]
The six edges of \(Q\) are blue. Their heavy subset lies in one of the three perfect matchings. The two selected matching edges have codegree at most thirteen by \(R(3,5)=14\), and the remaining four edges have codegree at most nine. Checking these three matchings covers every possible set of heavy edges.

The checker enumerates the four triple masks and the full mask. It next tries the singleton counts, at most three each. This leaves six pair counts with four prescribed degree sums. If \(d_i\) are these residual degrees, \(x=x_{01}\), \(y=x_{02}\) and \(K=(d_0+d_1+d_2-d_3)/2\), then the four remaining counts are \(d_0-x-y,\ K-x-y,\ d_1-K+y,\ d_2-K+x\) in pair order \(03,12,13,23\). Nonnegativity and the six recorded caps give integer intervals for \(x,y,x+y\). This proves feasibility or infeasibility of each projected quartet with integer arithmetic. The complete census covers all 70 nondecreasing four-tuples in the allowed five ambient degrees and all assignments to the named \(q_i\). [Independent checker](check_19.py) · [Complete degree-profile result](verification.txt)

All profiles with sum at most 84 are excluded. Two profiles of sum 85 survive this first test, \((20,20,22,23)\) and \((20,21,22,22)\). In each case only raw indices 5887277, 5887292, 5887337 and 5887360 survive. There are sixteen distinct labeled exterior multiplicity choices in total across both profiles. Each forces four blue edges of codegree nine and a matching of two blue edges of codegree thirteen, with exactly eleven exterior singleton vertices in the entire quartet. A thirteen-vertex triangle-free graph with independence number at most four is four-regular. This follows from degrees at most four and at least \(13-9=4\). The remaining two quartet vertices have degrees one plus the corresponding two opposite singleton counts in the common-neighbor graph of a blue edge. A pair of opposite degree-thirteen edges therefore demands exactly twelve singleton vertices. This excludes all sixteen choices. [Every 85-degree trace](marked-85.tsv) · [Independent reconstruction](marked_19.py) · [Verification transcript](marked-verification.txt)

For a separate check and the next layer, the marked checker embeds the known blue common-neighbor subgraph of each edge of \(Q\) into a complete triangle-free Ramsey donor. It fixes the other two quartet vertices as an oriented edge and preserves every available incidence to them. The six columns have pair order \(01,02,03,12,13,23\). A zero rules out that edge link. At sum 85 all sixteen rows have exactly five passing links. At sum 86 there are 3,787 distinct labeled traces. Of these, 1,239 pass all six edge-link tests, 2,404 fail exactly one, and 144 fail two. The 1,239 joint candidates are necessary-data survivors; the separate embeddings do not establish a host graph. [Complete 86-degree traces](marked-86.tsv) · [Verification transcript](marked-86-verification.txt) · [Small Ramsey catalogs](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

## Reproduction

The commands use only Python's standard library. Provide McKay's complete extremal archive and the small graph6 catalogs under their original names.

```sh
python3 check_19.py --archive /path/to/r45extreme.tar.gz --all-profiles
python3 marked_19.py --sum 85 --catalog /path/to/catalogs --output regenerated-85.tsv
python3 marked_19.py --sum 86 --catalog /path/to/catalogs --output regenerated-86.tsv
```
