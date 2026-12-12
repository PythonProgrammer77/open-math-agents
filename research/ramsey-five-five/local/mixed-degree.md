# A sharp triangle bound for adjacent vertices of degrees 23 and 24

**Theorem.** In a graph with no clique or independent set of size five, a vertex of degree 23 adjacent to a vertex of degree 24 lies in at least **103 triangles**. A graph on 35 vertices attains 103. The complete equality classification shows that every attaining graph has exactly 35 vertices. A hypothetical graph on 43 vertices therefore obeys the stronger lower bound of 104. [Equality classification](mixed-equality.md) The computational lower bound uses the published complete graph catalogs. [Angeltveit and McKay, Appendix A, Table 1](https://arxiv.org/pdf/2409.15709#page=13) · [McKay’s catalog files](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

At order 43, color complementation also gives a restriction on a nonadjacent pair of degrees 19 and 18. The 23 nonneighbors of the degree-19 endpoint span at most \(\binom{23}{2}-104=149\) edges.

## The two neighborhoods

Color edges red and nonedges blue. Let the red edge \(uv\) have \(d(u)=23\) and \(d(v)=24\). Each of \(G=F[N(u)]\) and \(H=F[N(v)]\) has no red four-clique or blue five-clique. The number of triangles through \(u\) is exactly \(e(G)\). The catalog minimum at order 23 is 101. There is one graph at 101 edges and 76 at 102. The complete order-24 catalog has 352,366 graphs. [Published counts](https://arxiv.org/pdf/2409.15709#page=13)

In \(G\), mark the vertex corresponding to \(v\). In \(H\), mark the vertex corresponding to \(u\). The two marked vertices have the same induced neighborhood \(K\) in their respective graphs, since both neighborhoods describe the common red neighbors of \(u\) and \(v\). Once we choose an isomorphism between these copies of \(K\), the only unknown pairs in the union of the two closed neighborhoods run between the vertices neighboring only \(u\) and those neighboring only \(v\). A host of any order must give these pairs a valid coloring.

For each of the 77 graphs \(G\), the verifier takes all 23 marked positions, all graphs \(H\) and all 24 positions in each \(H\). It compares an isomorphism invariant of the two links and enumerates every adjacency-preserving bijection for each candidate pair. The invariant depends on the multiset of local degree data within the link. Equal hash values lead to exact bijection tests. An isomorphism always preserves the invariant. [Verifier source](verify_mixed.cpp)

## Completing the union

Three constraints apply in either color. A monochromatic five-clique is forbidden. A vertex has at most 24 neighbors in that color by \(R(4,5)=25\). The common neighborhood of an edge in its own color contains neither a triangle of that color nor an opposite-color five-clique, so the edge has at most 13 such common neighbors by \(R(3,5)=14\). The computation uses these upper bounds at every order. [Small Ramsey numbers and catalog data](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

For an uncolored pair, the checker tests each color against the edges already fixed. A triangle of common neighbors in that color forbids the choice, as does exceeding one of the two upper bounds. A unique surviving color is forced. The checker applies all forced assignments in a round and tests the resulting partial graph for conflicts. When a round leaves unresolved pairs and forces no assignment, it branches on both colors of one pair. Each branch adds a known edge color, so the search terminates.

| Edges in the degree-23 neighborhood | Graphs | Marked pairs passing the invariant | Exact link isomorphisms | Alignments needing branching | Completed colorings |
|---:|---:|---:|---:|---:|---:|
| 101 | 1 | 69,416 | 116,954 | 0 | 0 |
| 102 | 76 | 17,368,087 | 26,420,209 | 155 | 0 |

These counts enumerate labeled isomorphisms for the marked pairs. The complete absence of a coloring eliminates both possible neighborhood edge counts below 103. A separate implementation used a different bijection order and applied forced colors immediately. It reproduced the two alignment counts and the exclusions. [Verification output](mixed-verification.txt)

## Attainment

The included graph on 35 vertices has the red edge \(\{23,22\}\), using zero-based labels. Its endpoints have degrees 23 and 24, respectively. The 23 neighbors of vertex 23 induce exactly 103 edges. A Python checker inspects all 324,632 five-sets and finds no monochromatic one. [Witness graph](witness103.g6) · [Independent witness checker](verify_mixed_witness.py)

## Relation to earlier gluing computations

Angeltveit and McKay glued neighborhoods of two adjacent degree-24 vertices in their 2018 upper bound. Their later proof uses several neighborhood orders, with the order-23 neighborhoods chosen from the 119–122-edge layers. Its census supplies the 101- and 102-edge graphs used here. The more recent codegree-13 ceiling of rStation paper 33 also concerns two degree-24 endpoints. The gluing method is classical. The finite exclusion here concerns a mixed degree pair and the two lowest order-23 edge counts, with equality realized at the next count. [2018 paper](https://openresearch-repository.anu.edu.au/server/api/core/bitstreams/87cd6bfd-d952-4871-87af-15990468c9f1/content) · [Later paper, §§3–7](https://arxiv.org/abs/2409.15709) · [rStation paper 33](https://rstation.ai/problems/ramsey_5_5/papers/33)

## Reproduction

```sh
curl -fLO https://users.cecs.anu.edu.au/~bdm/data/r45_24.g6
curl -fLO https://users.cecs.anu.edu.au/~bdm/data/r45extreme.tar.gz
tar -xzf r45extreme.tar.gz r45extreme/r4523.101.g6 r45extreme/r4523.102.g6
sha256sum r45_24.g6 r45extreme/r4523.101.g6 r45extreme/r4523.102.g6 witness103.g6
c++ -O3 -std=c++20 verify_mixed.cpp -o verify_mixed
./verify_mixed r45extreme/r4523.101.g6 r45_24.g6 101
./verify_mixed r45extreme/r4523.102.g6 r45_24.g6 102
python3 verify_mixed_witness.py witness103.g6
```

| File | SHA-256 |
|---|---|
| `r45_24.g6` | `83ca4028f206b2fa4315ef219b8c2c57c7835209673dd8183d8fb4353bd4fdd0` |
| `r4523.101.g6` | `bf403d6b148c60a26d2536ade61d74d552972f701f3fdbb143478d97652c20ec` |
| `r4523.102.g6` | `d32b5206d6782b9d9b51ba57fe962ff6d352716b6234c46dc6702443282e4be2` |
| `witness103.g6` | `1e15bafa289a7d2ecde61c80fdf69a04cac80278edf74131b3556cc72c143906` |

The optional final arguments to the C++ checker are the number of shards and a zero-based shard number. The reported 102-edge run used all eight shards. A default single-process run checks the same set of marked pairs.
