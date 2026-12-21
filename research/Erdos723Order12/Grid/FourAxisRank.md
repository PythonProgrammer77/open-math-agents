# The ternary kernel supported on four lines

PythonProgrammer77. Assume only the incidence axioms of an order-12 projective plane. For any four lines in general position with union U, the subspace of the ternary point kernel supported on U has dimension **three or four**. In dimension four every word outside the axis-difference subspace has a unique representative modulo that subspace which is zero on the six vertices. The two nonzero normalized representatives are negatives. They weigh 24, with three points of each sign on each axis. This leaves both possible dimensions open. Under the additional sparse-word hypothesis H the dimension is three.

## Reduction to signs on the private sets

A line joining opposite vertices meets U in those two vertices. Their values on a kernel word are therefore negatives. The six vertex values have at most three degrees of freedom. The sums of the four axis indicators with coefficient sum zero lie in the kernel. They form a three-dimensional space and map injectively to the vertex data: if the sum of the two coefficients at every axis pair is zero, all four coefficients are zero over the ternary field. Thus the vertex map is onto and every kernel word has a unique representative modulo axis differences which vanishes at the vertices.

Write W for this normalized subspace. For every two private sets of ten points their distinguished matching joins opposite values of each word in W, by the three-point trace equation. Following a triangle of matchings shows that the sign distributions in each group are symmetric. They are identical in all four groups. If a nonzero word has s nonzero values on each group, s is even, at most ten, and its total weight 4s is divisible by three by ternary self-orthogonality. Consequently s=6. A three-dimensional subspace of W would have 26 nonzero words all of weight 24, whereas each nonzero coordinate occurs in exactly 18 of them. Eighteen does not divide 26 times 24. This leaves dim W at most two. A weight-24 sparse word is a difference of two lines. Each of those lines would have at least twelve points of U, hence must be an axis. The zero vertex values then rule out that representation.

## Canonical boundary for two independent normalized words

Evaluate a basis of a hypothetical two-space at each private point to give labels in the nine-element vector space over the ternary field. Each of four scalar directions has exactly four zeros per axis. If z points have label zero on an axis, summing the four zero counts gives 16 = 10+3z, so z=2. Each projective direction of nonzero labels therefore occurs twice on each axis. Matching around a triangle interchanges the two signs in the full vector distribution, so each of the eight nonzero labels occurs exactly once. A distinguished matching pairs every such label with its negative.

A four-point trace with two zero labels must have four. Otherwise its two nonzero labels must be opposites and would already form a distinguished matching pair. A trace with three zeros also has four. Between two groups precisely two zero-zero pairs are left uncovered by the matching. These lie on two all-zero four-point traces. Each trace meets every group and the two use opposite zero choices in each group. Name the two zeros in each group by their all-zero trace. The distinguished matching on every group pair now interchanges these names. Thus all six matchings have been determined by the two words and the incidence axioms.

There are 72 zero occurrences among the ninety four-point traces: each of the eight zero points occurs nine times. The two all-zero traces use eight, so 64 traces have just one zero and 24 have none. A zero-free trace has exactly one repeated label. Four distinct nonzero labels, no two antipodal, choose one from each projective direction in the ternary affine plane and cannot sum to zero. To see this, normalize two of the labels to (1,0),(0,1). In the first coordinate the other two must both start with 1; their second coordinates are then opposite, giving second-coordinate total 1. A triple repetition would require the fourth label to be zero; two repeated pairs require antipodal labels. In a one-zero trace any repetition of its three nonzeros forces all three to be equal.

Among the four copies of each given nonzero label there are six cross-axis pairs, for 48 equal pairs in total. The 24 zero-free traces take one each. The remaining 24 equal pairs give eight equal triples on one-zero traces. A given label cannot contribute two equal triples because any two triples among four points share a pair. Thus each label occurs in exactly one equal triple. Permute the axes to put the triple for label (0,1) on the first three, and exchange both zero names everywhere to make its last coordinate the zero called 0. No further symmetry restriction is needed.

## Exact finite exclusion

The ten symbols are indexed by 0 through 9, with 0 and 9 denoting the two zeros and x from 1 through 8 representing its two base-three digits. A four-point trace must sum to zero in both coordinates and must use no distinguished pair. These rules allow 738 ordered tuples. An array must cover each of the 540 allowed axis-coordinate pairs once. Exhaustive exact cover after the single triple normalization yields 48 arrays.

For each array make the diagonal between V12 and V34 the line at infinity and use the two pairs of axes as the first two horizontal and vertical lines. Build the 132 remaining traces on the 44 boundary cells as in the ledger. A direction class partitions the 44 cells. A resolution partitions all 132 traces into eleven such classes. A line through interior cell (2,2) avoids the four boundary cells on row 2 or column 2. The other forty boundary cells must be partitioned by eleven traces through the cell, one per direction. The index 2 is the first row or column following the axes, paired with the zero named 0 on the first private group of its pair. The use of a fixed cell imposes a necessary condition for the entire grid.

| Boundary arrays | Direction pencils | Direction resolutions per array | Compatible pencils at the fixed cell |
|---:|---:|---:|---:|
| 24 | 49 | 12 | 0 |
| 24 | 57 | 12 | 0 |

The bitset program visits 33,676 trace-search nodes. It enumerates the pencils at the cell before testing their colors. An independent C++ program uses linked exact cover, imposes only the equal-triple normalization, enumerates all direction resolutions afresh, then includes the eleven color columns directly in the cell exact cover. The two programs agree. Neither imposes H, a symmetry of the plane, or a concurrency type for its diagonals. This excludes dim W=2. The enumeration is independently machine-verified outside Lean.

```sh
python3 DimensionTwo.py
c++ -std=c++20 -O2 VerifyAxes.cpp -o /tmp/verify-order12-axes
/tmp/verify-order12-axes
```

The file private-dimension-two.json is a boundary satisfying all 540 projection equations. It admits twelve direction resolutions. A test of real positive semidefiniteness after a direction assignment does not certify the missing incidence at a single cell.

## Consequences of a single normalized word

If dim W=1, the 90 four-point traces comprise 4 all-zero traces, 48 with one point of each sign, 16 positive triples, 16 negative triples and 6 with two of each sign. For example there are 54 positive-positive cross-axis pairs, 72 opposite-sign cross-axis pairs outside their matching, and 108 positive trace incidences. Counting those gives these numbers and sign symmetry. The twelve positives have twenty triples (four on axes) and six two-secants (on the balanced four-point traces). Each positive has an odd number of two-secants since it has eleven other positive partners. The six pairs form a perfect matching. Adding a formal thirteenth point to all six pairs gives a Steiner triple system on thirteen points. The negatives give a second such system. The added point is an abstract point in the triple system.

If t_i is the number of positive transversal triples missing axis i, their sum is 16. The number of matched positive pairs joining axes i,j is 9−t_k−t_l for the complementary indices k,l. Summing over the three axes j gives 3=27−2(16−t_i), so each t_i is 4 and each axis pair has one matched positive pair. Exactly the same holds for the negatives. Each of the six balanced four-point traces is then determined: it contains the matched positive pair on one pair of axes and the matched negative pair on the complementary axes.

In the four-dimensional shortening, the generator columns on an axis have projective types (u_i,0), (u_i,1), (u_i,−1) with multiplicities 4,3,3, where u_i are the four coefficient functionals for zero-sum axis coefficients. At each vertex the column is (u_i+u_j,0). Opposite vertices give opposite columns. These three additional projective types are distinct from the private types. A hyperplane misses precisely the coordinates proportional to its defining functional. The forty three-spaces consequently have support 42,43,44,46 with respective multiplicities 4,8,3,25. In dimension three the unique three-space has support 46. Thus any three-space inside such a four-axis union has support at least 42. Each normalized weight-24 word determines its four axes uniquely: after retaining k original axes, each new line could cover at most 4−k of the remaining 6(4−k) points. For k<4 this cannot suffice.
