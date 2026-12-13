# Every regular candidate has adjacent heavy edges in a monochromatic four-clique

A regular `(5,5;43)` coloring has color degrees 20 and 22 after interchanging colors, once the previously excluded 18/24 case is set aside. Under the no-adjacent-heavy four-clique assumption, the order-24 neighborhood census also excludes an 18/24 regular coloring directly. In the 20/22 case give red degree 20 and blue degree 22. Call an edge heavy when its same-color codegree is at least ten. In each colored neighborhood its heavy vertices are independent by the triangle-extension argument. [Order-24 census and extension lemma](independent-high.md)

**Local bound.** A 22-vertex `(4,5)` graph whose vertices of degree at least ten form an independent set has at most 106 edges. There can be at most four such vertices. Their degree is at most thirteen because the neighborhood of each is a `(3,5)` graph. This gives twice the edge count at most `9·22+4·(13−9)=214`. To attain 107 edges there must be exactly four independent vertices of degree 13 and eighteen vertices of degree nine. The neighborhood of any one of the four degree-13 vertices is the unique `(3,5;13)` graph. This forces a single finite case. [McKay's catalog](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [Independent completeness check for the small links](verify_r35_closure.py)

The certificate fixes vertex zero at such a maximum-degree vertex, vertices 1–13 at the unique link in its published graph6 order, vertices 14–16 at the three other high vertices, and vertices 17–21 at the five remaining low vertices. It enforces each vertex degree exactly, forbids every four-clique and every independent five-set, and forbids edges between the four high vertices. The unknown incidences in the three interchangeable high rows and five interchangeable low rows are sorted lexicographically on columns 1–13. Among relabelings by the automorphisms of the 13-vertex link, its first high row can be taken lexicographically minimal after sorting the three high rows. Choosing a lexicographic minimum of the entire sorted triple gives this ordering simultaneously. There are 2,519 variables and 16,507 clauses. The DRAT refutation has 695,878 checked resolution steps. It suffices to download the single proof file and use the standalone standard-library generator below.

```sh
cc -O2 drat-trim.c -o drat-trim
python3 verify_m22_107.py --proof 22-107-13-4-1.drat --checker ./drat-trim
```

| File | SHA-256 |
|---|---|
| Rooted CNF | `cd8aedc78746517dba22aee674963c520b5a1acb2a2d61c862135d33b45f9910` |
| DRAT proof | `7ca8f468cb7cbce09b8d93766c29546466ba94df08f99d98acbe2ca2f8021b44` |
| Unique 13-vertex link | `eb4d3f787f07ed14c0a82a83bee170ed096c24b6a7e971fded185ca1a760798f` |

[Standalone generator and verifier](verify_m22_107.py) · [DRAT proof](independent-high-sat/22-107-13-4-1.drat) · [Reconstructed CNF](independent-high-sat/22-107-13-4-1.cnf) · [Verifier source](drat-trim.c) · [Portable replay](m22-107-portable-check.txt)

**Regular contradiction.** At any vertex `u`, the number of red triangles `t_R` plus blue triangles `t_B` equals 201 by the partition into its 20 red and 22 blue neighbors. In detail there are 430 red edges, so `t_R+t_B = binom(22,2)−430+20·20=201`. The blue `(4,5;22)` neighborhood gives `t_B≤106`, so `t_R≥95`.

If `u` has at most two red-heavy neighbors, the sum of the red codegrees on its 20 red edges is at most `20·9+2·4=188`, which would give `t_R≤94`. If `u` has four red-heavy neighbors, write `H` for them. They form a blue four-clique. Let `n_j` count the 39 exterior vertices having exactly `j` red contacts to `H`. There is no vertex with zero contacts, and at most twelve with one. Indeed each blue triple of `H` has an independent blue common-neighbor set of size at most four and its fourth clique vertex already occupies one place. The four red degrees of size 20 give `Σ j n_j=80` and consequently `n₃+2n₄=2+n₁≤14`. Vertex `u` itself consumes two units of this positive excess over baseline two. Its 16 other red neighbors receive at most `2·16+14−2=44` total contacts to `H`. This is exactly the sum of the four heavy codegrees at `u`. The remaining sixteen incident red codegrees are at most nine each, so again `2t_R≤44+16·9=188`.

Every vertex must therefore have exactly three red-heavy neighbors. A three-regular graph on 43 vertices would have odd sum of degrees, a contradiction. Thus every regular 43-vertex candidate contains a monochromatic four-clique with two adjacent heavy edges.

A stronger single-case certificate gives the bound 105 at order 22. To have at least 106 edges requires four heavy vertices and maximum degree 13, since three heavy vertices or maximum degree 12 would allow at most 210 in the degree sum. There are at most two total units of shortfall from four degrees of 13 and eighteen degrees of nine. For each neighbor of a high vertex of degree `c`, the common-neighbor count in this 22-vertex graph is at least `c−9` and at most four. The lower bound follows from `R(3,4)=9` applied after deleting the neighbor and its neighbors inside the `(3,5;c)` link. The upper bound follows because all common neighbors of an edge are independent. The smaller certificate above suffices for the regular contradiction. Whether the optimum 105 is attained remains open. [106-edge input](independent-high-sat-common/22-106-13-4-1.cnf) · [106-edge DRAT proof](independent-high-sat-common/22-106-13-4-1.drat.xz) · [Independent proof check](independent-high-sat-common/22-106-13-4-1.verified)
