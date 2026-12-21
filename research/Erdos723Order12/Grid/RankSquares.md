# A two-point rank obstruction for the archived spectra

Let E have n elements and let a matroid on E have rank R. For subsets T of size j and nullity t=j−r(T), write P(j,t) for their number. A closure element of T is a point of E outside T whose addition keeps the rank fixed. Write ℓ(T) for their number and F(j,t) for its sum over those T. Addition of a closure element raises the nullity by one. Counting adjacent Boolean levels gives

    F(j,t) = (n−j) Σ_{u≤t} P(j,u) − (j+1) Σ_{u≤t} P(j+1,u).

Consider ordered pairs (e,f) of distinct points outside T such that the intermediate set S=T∪{e} has nullity t and f is a closure element of S. There are (j+1)F(j+1,t) triples. When T already has nullity t, e can be any nonclosure element of T and f can be any closure element of T. Closure is monotone. At least R−j+t nonclosure elements exist because T extends to full rank. When T has nullity t−1, choose e and f among the closure elements of T. An integer ℓ satisfies ℓ(ℓ−1)≥2kℓ−k(k+1) for every integer k. These disjoint choices give the universal inequality

    (j+1)F(j+1,t) ≥ (R−j+t)F(j,t) + 2k F(j,t−1) − k(k+1)P(j,t−1).

For n=157, R=79, j=73, t=2 and k=1, expand in P. The only coefficients are in the following table.

| j | t=0 | t=1 | t=2 |
|---|---:|---:|---:|
| 73 | −840 | −838 | −672 |
| 74 | 6882 | 6882 | 6734 |
| 75 | −5550 | −5550 | −5550 |

Its value must be nonnegative. The archived all-genus witness gives −3521217267362890241484859191044010875379170. Its ordinary MacWilliams identities, positive subset counts and single-element flag conservation therefore do not extend to the rank function of any matroid.

## Fixing only three ordinary spectra

For a ternary code whose shortening to T has dimension t, 3^(gt) counts ordered g-tuples supported inside T. If A_g(u) counts those with exact union size u, then

    Σ_t 3^(gt) P(j,t) = Σ_{u≤j} binom(157−u,j−u) A_g(u).

Bound each row of the preceding table above on the discrete arguments x=3^t by a cubic p(x). The coefficients in increasing degree are

| j | constant | x | x² | x³ |
|---|---:|---:|---:|---:|
| 73 | −831 | −37/3 | 10/3 | 0 |
| 74 | 57175101/8320 | 77219/5760 | −59459/17280 | 6179/224640 |
| 75 | −1157175/208 | 925/48 | −925/144 | 925/1872 |

The three containment moments and the population at j determine the sum of these majorants. For the archived *joint-family* three spectra, the sum is −3521191560590293195539556158381362017793651. Every choice of higher spectra with those first three is excluded. The universal square inequality itself has no sparsity hypothesis. The numerical spectra arose in a more restricted branch. The following command needs only standard Python. It verifies every majorization and evaluates the form and upper bound independently from the archived counts.

    python3 VerifyRankSquare.py

The lower moment projections alone have not yielded a contradiction for all allowed spectra. SquareFlags.py implements both sides of each two-element square and the ternary cap on the number of parallel classes in a contraction. SquareControl.py checks it on explicit small ternary matroids. SquareCuts.py eliminates the local pair-count variables. VariableTriples.py lifts selected cuts to cubic moment inequalities and varies the degree-three spectrum. Its replacement spectrum is a witness only to the specific projected constraints that it passes.

The replacement integer spectrum satisfies all 262 projected cubic inequalities and the discrete moment-cone facet tests separately at every Boolean layer, even using the H-conditional support floors. On the actual two-point interval from 73 to 75, it fails the joint system with those floors. A 108-row rational Farkas certificate has constant −1 and all variable coefficients nonpositive; each inequality multiplier is nonnegative. The same interval is rationally feasible with just the first two ordinary spectra fixed. This distinction survives independent exact evaluation of all rows. The question of varying the third spectrum inside the joint system remains a separate step.

    python3 LayerDual.py check . local-square-dual Grid/revised-genus-three.json 0 3 73 73 1

Allowing all 55 degrees of freedom in the third spectrum inside the joint interval yields another, distinct integer spectrum that passes both the 262 projections and all the local square inequalities on 73, 74 and 75 simultaneously. The saved interval populations and loop flags are rational. RobustSquare.py protects the three moment equalities against rounding the spectrum parameters by using four copies of the local system at vertices of a simplex containing the entire rounding-error box. The convex combination representing the rounded parameters supplies the exact rational flags. The standalone check regenerates the equations and evaluates this witness.

    python3 VerifyJointLocal.py

This interval does not refute the entire sparsity branch. Simultaneous integral populations and coordinate-level compatibility across other intervals remain open.
