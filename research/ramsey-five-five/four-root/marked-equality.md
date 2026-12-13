# An adjacent heavy pair or an opposite heavy pair reaching 12

Let a red-blue coloring of the edges of the complete graph on 43 vertices have no monochromatic five-clique. For an edge `e`, let `c(e)` be its number of common neighbors in its own color. An edge is **heavy** when `c(e) ≥ 10`, **small heavy** when `c(e)` is 10 or 11, and **large** when `c(e)` is 12 or 13.

**Theorem.** Some monochromatic four-clique has two adjacent heavy edges, or has two opposite heavy edges with at least one large edge.

The argument uses both colors. The guaranteed four-clique may differ from the one guaranteed by the reciprocal-load theorem. Whether one can always choose a four-clique with adjacent heavy edges remains open.

## Marked incidences

Assume the stated alternatives both fail. Every four-clique has zero or one heavy edge, or a pair of opposite small heavy edges. For each edge `e`, write `H(e)` for its common-neighbor graph in its own color. It is triangle-free and contains no independent set of five. For each vertex of `H(e)`, its neighbors in `H(e)` are independent, so its degree is at most four. The complete (3,5) graph catalog runs through order 13. For each four-clique `Q` containing `e`, the two vertices opposite `e` form an edge of `H(e)`. Their degrees in `H(e)` give an unordered pair `ab`, with `1 ≤ a ≤ b ≤ 4`. A charge `p` on the incidence `(e,Q)` depends only on `ab` and the following codegree group.

| `c(e)` | 11 | 12 | 13 | 14 | 22 | 23 | 24 | 33 | 34 | 44 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| ≤9 | −240 | −240 | −280 | −240 | −480 | −400 | −360 | −320 | −280 | −240 |
| 10 | 0 | 116 | 320 | 87 | 528 | 616 | 367 | 440 | 323 | 322 |
| 11 | 0 | 0 | 0 | 0 | 960 | 800 | 720 | 640 | 560 | 480 |
| 12 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1360 | 1280 | 1200 |
| 13 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1200 |

Each of the 1,030 possible `H(e)` satisfies

```
sum over Q containing e of p(e,Q)
    ≥ 120 · [43(2c(e)−19) + 7 − 48·1[c(e)≥10] + 42·1[c(e) even]].
```

For each four-clique `Q`, its total charge over its six edges is nonpositive under the assumed failure. To check this second assertion, assign the four triangles of `Q` their common-neighbor counts, each in `{1,2,3,4}`. For an edge of `Q`, the two opposite vertex degrees in its common-neighbor graph equal the common-neighbor counts of the two corresponding triangles, in reversed order. Run over the empty matching of heavy edges, a singleton of any codegree 10–13, or a two-edge matching of codegrees in `{10,11}`. Drop a row only if it uses an incidence role absent from every catalog member at its prescribed codegree group. This leaves 5,011 labeled rows. The check includes four-cliques of every sign under the earlier reciprocal score.

## Where equality is forced

Put `S = Σ_v(d_R(v)−21)²`, `T` equal to the number of monochromatic triangles, `H` equal to the total number of heavy edges, and `E₀` equal to the total number of edges of even codegree. Goodman gives `2T = 5719+S` and `Σ_e c(e)=3T`, hence `Σ_e(2c(e)−19) = 3S`. The handshake lemma gives `S≥1`.

The heavy neighbors of a vertex in either color form an independent set in that color. Indeed, if they included an edge, it would complete a triangle containing two adjacent heavy edges. Every triangle containing a heavy edge extends to a four-clique. An isolated vertex of its triangle-free common-neighbor graph would leave at least nine other vertices in a triangle-free graph of independence number at most three, contradicting `R(3,4)=9`. The minimum-degree assertion is also verified directly in every catalog link of order at least ten. Each of the 86 vertex-color pairs has at most four heavy neighbors, so `H ≤ 172`.

At any vertex the sum of incident codegrees in either color equals twice the number of triangles of that color through it. Each vertex of odd degree therefore has an even-codegree incident edge in each color. There are at least `43−S` such vertices because each even degree incurs at least one unit of `S`. Counting the two endpoints gives `E₀ ≥ 43−S` across both colors.

Double-counting charges and using the two caps gives

```
129S + 7·903 − 48H + 42E₀ ≤ 0,
87S ≤ 48·172 − 7·903 − 42·43 = 129.
```

This forces `S=1` and `T=2860`. Since `Σ_e c(e)=3T` is even, the number of odd-codegree edges is even. There are 903 edges, so `E₀` is odd. The previous bound `E₀ ≥ 42` now gives `E₀ ≥ 43`. Substitution forces `E₀=43`, `H=172`, and equality of the total charge. All 86 vertex-color pairs have exactly four heavy neighbors. Nonnegative individual link and quartet slacks sum to zero, so all used rows attain equality. [Exact marked-row verifier](marked_equality.py) · [Recorded checks](marked-equality-check.txt) · [Tight labeled rows](marked-equality-tight.json)

Tight links occur at exactly the orders `9,10,11,12,13`, in respectively `182,10,105,1,1` catalog types. The 381 tight labeled quartet rows have the following heavy edge multisets.

| Heavy codegrees | Labeled rows |
|---|---:|
| 10, 11 opposite | 18 |
| 11, 11 opposite | 243 |
| 12 alone | 96 |
| 13 alone | 24 |

## The root contradiction

Let `n_i` count edges of codegree `i`. The even edge count gives `n₁₀+n₁₂=43`. The remaining heavy edges give `n₁₁+n₁₃=129`. Relative to baseline nine, the total codegree excess is `3T−9·903=453`. Consequently

```
453 = (n₁₀+n₁₂) + 2(n₁₁+n₁₃) + 2(n₁₂+n₁₃),
n₁₂+n₁₃ = 76.
```

Only 152 large-edge incidences are available. At an ordinary vertex `u`, meaning one of the 42 vertices of red degree 21, fix either color. If its four heavy neighbors include a small-heavy neighbor `v` and a large neighbor `w`, let `A` and `B` be the common-neighbor sets of `uv` and `uw` in the chosen color. Both lie among the `21−4=17` low neighbors of `u`, because its heavy neighbors form an independent set. Since `|A|≥10` and `|B|≥12`, their intersection has size at least five. Some `x,y` in the intersection are joined in this color, by the forbidden opposite five-clique. In the four-clique `uvxy`, the edge `xy` must be heavy since small heavy edges always have a heavy opposite partner in a tight row. In `uwxy`, the same edge must be low since a large edge is always alone. This contradiction proves that the four heavy neighbors of every ordinary vertex are all small or all large, separately in each color.

Exchange colors to give the unique exceptional vertex `z` red degree 20. There are 451 red edges. For ordinary `u`, let `t_R(u),t_B(u)` count its red and blue triangles. If `A=N_R(u)` and `B=N_B(u)`, then

```
t_R(u)+t_B(u) = binom(|B|,2) − 451 + Σ_{v in A} d_R(v)
               = 200−1[z in A].
```

The first line follows from counting red edges on the partition `{u},A,B`. Thus the incident excess over baseline nine, summed over both colors at `u`, is `2(t_R(u)+t_B(u))−9·42`, either 20 or 22. If both groups of four were entirely small, the eight heavy edges would contribute at most 16 and every other incident edge has codegree nine. At least one group is entirely large. The 42 ordinary vertices alone now require at least `42·4=168` large-edge incidences, more than the available 152. This completes the contradiction.

The LP was used to find the prices. Integer arithmetic verifies all finite rows. A second replay verifies completeness of the common-neighbor catalogs directly by extending each order through 14 and exhibiting a full graph isomorphism for every accepted extension. The finite-sum equality, equality arithmetic, overlap, and last incidence count are also encoded in Lean. [Catalog closure](verify_r35_closure.py) · [Lean lemmas](MarkedEquality.lean) · [McKay's graph files](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)
