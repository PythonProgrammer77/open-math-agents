# Line sets with all pencil sizes divisible by four

PythonProgrammer77, 21 December 2026. Throughout, N has lines as rows and points as columns. Let T be any set of lines in a putative projective plane of order 12 such that every point is on 0, 4, 8, or 12 members. All assertions through the size table hold for an arbitrary such plane.

## Integer and ternary constraints

Write t for the indicator and r=Nᵀt/4. Summing the pencil sizes gives 4∣13|T|, so write |T|=4b. From NNᵀ=12I+J,

    sum r = 13b,       sum r² = b²+3b,       Nr = b·1 + 3t.

Let n_j count points where r=j, and u=n₃. The two moments give n₂=b(b−10)/2−3u, n₁=b(23−b)+3u, and n₀=157−13b+b(b−10)/2−u. Nonnegativity and 0≤b≤39 give the entire table. The composition records positive and negative coordinates after ternary reduction, writing 2 as −1.

| Lines | Range of u | n₀ | Ternary lift | Composition |
|---:|---:|---:|---|---|
| 0 | 0 | 157 | | |
| 40 | 0 | 27 | 1−r | (27,0) |
| 48 | 0–4 | 13−u | 1−r | (13,12−3u) |
| 56 | 0–3 | 3−u | r−1 | (28−3u,3) |
| 88 | 0–3 | 3−u | 2−r | (22+3u,3) |
| 96 | 8–13 | 13−u | r−2 | (13,3u−24) |
| 104 | 26–27 | 27−u | 2−r | (3,27) or (0,27) |
| 144 | 156 | 1 | | |

The 40 and 104 rows give kernel words. The other ternary lifts shown have syndrome one. In the 144 row the unique missed point determines all 13 omitted lines. The actual-plane moment formulas, list of eight sizes, and the collinear four-center classification below are checked in Lean, including the existing signed weight-gap theorem as an input to that classification. [FourDivisible.lean](FourDivisible.lean)

For 48 lines, the integer lift z=1−r has sum 1, squared norm 25 and Nz=1−3t. Let E be the u points at r=3. Writing x=z+3·1_E gives signed entries with weight 25−3u. If u>0 the weight gap makes x a single line L. Summing x gives u=4 and E lies on L. Consequently N1_E=t+4·1_{line L}. Thus T consists of the four pencils at E with L removed. If u=0, x has composition (13,12). Conversely a syndrome-one word x of this composition has integer sum 1 and norm 25. The entries of v=(1−Nx)/3 are integral and satisfy sum v=sum v²=48 by the incidence moments. Hence v is binary, Nᵀv=4(1−x), and v is its unique 48-line mask.

For 96 lines put z=r−2 and let E contain the n₀ zero points. Then x=z+3·1_E has composition (13,15−3n₀). For n₀≥2 the gap forces x=1_L, giving n₀=5, E⊂L, and t=1+4·1_{line L}−N1_E. This selects the eight pencils at the other points of L, excluding L itself. The remaining cases have nonsparse words of weight 25 or 28.

A reduced sum of at most three signed lines has unsigned-by-sign compositions (0,0), (0,13), (12,12), (1,24), (12,22), (3,33), (0,36), or (12,25). Check the single, two-line, collinear-in-the-dual and triangle configurations at their intersections. Comparing every row of the table with this list proves the following conditional conclusion.

**If every constant-syndrome word of weight at most 34 on the points is sparse, the number of four-divisible line sets is exactly 314,472.** These sets are empty, four collinear pencils with their axis removed, eight collinear pencils with their axis removed, or the complement of one pencil. Their counts are 1, 157·binom(13,4), 157·binom(13,8), and 157. The degree-twelve centers reconstruct the four-pencil set. The zero centers reconstruct the eight-pencil set. This uses a weaker assumption than H and makes no dual sparsity assumption.

For a missed point p, complementing within the 144 lines off p gives a bijection on pointed masks of sizes w and 144−w. Away from p this exchanges r=0 with r=3, and r=1 with r=2. Thus n₀'=1+u and u'=n₀−1. In particular there are 27 masks of size 104 with u=26 per size-40 mask in aggregate, and 13 masks of size 96 with n₀=1 per size-48 mask with u=0.

## An extension criterion for a 36-point configuration

Suppose S consists of 36 points with all line sizes in {0,3,4}. There are 48 trisecants and 81 four-secants from the first two incidence moments. Each point of S is on four trisecants, by covering its 35 other points with 13 lines. At an exterior point p the equation 3i+4j=36 makes the number i of trisecants a multiple of four. Apply the 48-line result to T, the trisecants. If no point sees 12 trisecants, each exterior point is on a four-secant. Then S admits no one-point extension as a degree-four arc and T yields the canonical (13,12) word. Otherwise there are exactly four points on 12 trisecants. They are on a common line L. At each of them there are no four-secants. The equation N1_E=t+4·1_{line L} shows that every trisecant meets E exactly once and every other line except L misses E. L is disjoint from S because any point of E has one empty line and twelve trisecants, and L is not a trisecant. Adding E therefore gives a maximal 40-point degree-four arc, and this extension is unique because all other exterior points lie on four-secants. This argument is unconditional and does not force such an S to occur.

## A Boolean cubic whose zeros of the gradient count the masks

Let F be the squarefree cubic, over the binary field, summing X_a X_b X_c over unordered noncollinear triples. For any even subset A of points let h be its odd-secants indicator. At a point p define D_p(A) as the parity of pairs in A whose joining line misses p. These are precisely the monomials in the formal partial derivative of F at p. Each pencil has an even number of lines of h. Indeed the sum of m_l=|A∩l| over that pencil is |A|+12·1_A(p). Since floor(m/2)=binom(m,2) modulo two, its number of odd lines divided by two, reduced modulo two, equals

    |A|/2 − sum_{l through p} binom(m_l,2) ≡ D_p(A).

Thus h is a four-divisible mask exactly at the even zeros of the gradient of F. Conversely for such a mask, Nr=b·1+3t gives N(r mod 2)=t since every allowed b is even. The parity of sum r is even as well. If ρ is the binary incidence rank, restricting N to even point vectors drops the rank by one (the parity of a vector equals that of its image and N1=1). Each mask therefore has 2^(157−ρ) even preimages. The exact count forced under H is 314472·2^(157−ρ). An independent conflicting count would exclude H. The ordinary moment identities provide no such count.

The cubic identity is valid at all orders divisible by four. An exact control enumerates the even image in the plane of order four and finds 22 masks. Deterministic tests of the gradient identity and genuine collinear-pencil masks also pass in the field planes of orders eight and sixteen. Run the script with Python 3. [Degree-table and control verifier](FourDivisible.py)

The full 36-point alternative, producing a signed norm-25 word of sum one or a disjoint collinear extension of size four to a 40-point (0,4)-arc, is now kernel-checked from the projective-plane axioms. Its uniqueness assertion above is a separate mathematical deduction. [TriSecantExtension.lean](TriSecantExtension.lean)

There is also a direct value formula for the cubic. For an even point set A of size a, the number of odd secants modulo eight equals 13a−2 binom(a,2)+4 sum_l binom(|l∩A|,3), by expanding the indicator of odd size. The first two terms sum to 14a−a², divisible by eight for even a. Since binom(a,3) is even, the parity of collinear triples equals the parity of noncollinear triples. Thus F(A)=wt(h)/4 modulo two. The quadratic critical equations retain information beyond divisibility of the weight. A nonstandard mask gives an unconditional coverage bound, with at most five points missed by the nonzero-syndrome family alone. [Coverage proof](MaskCoverage.md)

The field controls also verify the cubic value identity and the trisecant construction by deleting every secant of an explicit degree-four arc in each of orders 4, 8 and 16. All resulting trisecants are precisely the pencils at the removed points minus the common line. These test planes come from [Denniston's maximal-arc construction](https://doi.org/10.1016/S0021-9800(69)80095-5).
