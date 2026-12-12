# An excluded neighborhood in an 18-regular Ramsey graph on 43 vertices

**Theorem, using the published graph catalogs.** Suppose that G is an 18-regular graph on 43 vertices with neither a clique nor an independent set of size five. No vertex has exactly 84 edges in its neighborhood. Equivalently, no vertex lies in exactly 84 triangles.

The earlier catalog calculation for 85 edges and the catalog maximum of 85 now bound every neighborhood by 83 edges. The result concerns one regularity assumption in the search for R(5,5). The published bounds on the unrestricted Ramsey number are 43 and 46. [McKay’s graph catalogs](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [Earlier 85-edge argument](https://aleckriebel.github.io/Math/research/ramsey-number-5-5/) · [Angeltveit and McKay](https://arxiv.org/abs/2409.15709)

## Reduction to two smaller graphs

Fix v. Let A be the induced graph on its 18 neighbors and let H be the complement of the graph induced by its 24 nonneighbors. Both A and H have no four-clique and no independent five-set. Counting cross edges from the two sides gives 306−2e(A) = 2e(H)−120, hence e(A)+e(H)=213. When e(A)=84, the catalogs give 12,374 possibilities for A and 147 for H, counted up to isomorphism. The 147 graphs of order 24 have eight different degree profiles. The test below uses only this profile from H.

For b in H let T_b be the vertices of A **nonadjacent** to b in G. Regularity gives |T_b|=23−d_H(b). Each vertex a of A occurs in exactly 7+d_A(a) of these sets. A candidate T_b contains no independent four-set, since adjoining b to it would create an independent five-set. For each independent triple Q in A, at most four of the T_b contain Q. Indeed, those b form an independent set in H. Two adjacent members in H would join Q into an independent five-set in G.

## The certificate inequality

Assign an arbitrary integer price λ_a to each a in A and a nonnegative integer price μ_Q to each independent triple Q in A. For an allowed column T define its cost to be the sum of λ_a over a in T plus the sum of μ_Q over triples Q contained in T. Let m_t be the minimum cost of an allowed t-element column. If a required size admits no column, the pair is excluded immediately. Otherwise every gluing satisfies

$$\sum_{b\in H}m_{23-d_H(b)}
\;\le\;\sum_{a\in A}(7+d_A(a))\lambda_a+4\sum_Q\mu_Q.$$

The left side is a lower bound on the actual total column cost. Counting the same cost by vertices and triples gives the upper bound on the right. The exact vertex frequencies justify signed vertex prices. Triple prices must be nonnegative because their frequencies have only an upper bound. The general inequality and the clique-union lemma were checked with Lean 4.33.1. [Lean file](Capacity.lean)

The certificate contains one record for each of the 98,992 pairs of an A graph and an H degree profile. The records cover all 1,818,978 catalog pairs. Uniform triple prices and zero vertex prices eliminate 1,126,705 pairs. Pricing one vertex in addition eliminates 578,169. Joint prices eliminate the final 114,104. A separate checker regenerates all allowed columns by computing induced independence numbers, reconstructs their triple incidences, and checks every stated inequality with integer arithmetic. The finite computation is independently executed C++. The Lean file proves soundness of the underlying inequality. [Independent checker](verify_prices.cpp) · [Compressed certificates](certificates.tsv.xz)

## Reproduction

The bundled 18-vertex list is the member `r45extreme/r4518.84.g6` of McKay’s extremal archive. The 24-vertex list is the full `r45_24.g6` from the same archive page. The checker takes input in the published line order, with no graph6 header. [Extremal archive](https://users.cecs.anu.edu.au/~bdm/data/r45extreme.tar.gz) · [24-vertex catalog](https://users.cecs.anu.edu.au/~bdm/data/r45_24.g6) · [Compressed 18-vertex list](A84.g6.xz)

```sh
xz -dc A84.g6.xz > A84.g6
xz -dc certificates.tsv.xz > certificates.tsv
curl -fLO https://users.cecs.anu.edu.au/~bdm/data/r45_24.g6
sha256sum A84.g6 r45_24.g6 certificates.tsv
c++ -std=c++20 -O3 verify_prices.cpp -o verify_prices
./verify_prices
```

| Input | SHA-256 after decompression |
|---|---|
| A84.g6 | `471e92087741febbe0fe8417c8f65230e4fa1012dbefb01f4823f5a333ca6134` |
| r45_24.g6 | `83ca4028f206b2fa4315ef219b8c2c57c7835209673dd8183d8fb4353bd4fdd0` |
| certificates.tsv | `e61ae4fe6856f49972346442655ff48a935f93923d9cc1d588dfce67765b4f26` |

## Remaining cases

Using the earlier 85-edge exclusion, H must have at least 130 edges for every v. The complete 24-vertex catalog contains 32 graphs with 130 edges, three with 131 and two with 132, its maximum. Thus every vertex in a hypothetical 18-regular graph has a complementary neighborhood drawn from these 37 types. Its neighborhood in G spans 81, 82 or 83 edges. The compatibility of all these neighborhoods in one 43-vertex graph remains open here. The 43-vertex problem also allows other degree sequences.
