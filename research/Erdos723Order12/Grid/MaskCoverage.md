# A four-divisible set forces coverage at 152 points, with one possible exception in its degree spectrum

Let F be the nonsparse syndrome-one ternary words of weight at most 40, with nonsparse meaning that at least four signed line indicators are needed. In this range a nonsparse word requires at least fifteen. Call a point a hole if all of F vanish there.

**In every order-12 plane, either the only four-divisible line sets are the 314,472 standard ones, or at most five points are holes.** Here the standard sets are the empty set, four or eight collinear pencils with their axis removed, and the complement of a pencil. If a nonstandard mask occurs outside one particular degree spectrum, there are no holes. These implications allow arbitrary ternary spectra and are independent of H. [Four-divisible size theorem](FourDivisible.md) · [Line-complexity bound](../LineComplexity.lean)

## Reduction to one marked configuration

A nonsparse syndrome-one word x of weight w≤31 covers every point through its family of translates. It already covers its own support. At a missing point choose a line through it with i+2j≥w−27, where i,j count the signs of x on the line. The word −x−L then has syndrome one, marks the point and has weight at most 40. For w≤28, every line has i+2j≥1. For w=31 a line with i+2j≥4 exists because these numbers are 1 modulo three and sum to a+2b>13 in that pencil. Any of the short translates remains nonsparse since otherwise x would be represented by at most four lines. A nonsparse kernel word of weight at most 27 likewise gives full coverage by adding a suitable line to either sign. A size-104 mask with one missed point has an affine complement of size 40, yielding a pure kernel word of weight 27. Applying these facts to the degree table leaves only the size-88 mask with three points of degree twelve. It gives x of composition (31,3), with integer line sums 1 or 4.

In fact every (31,3) syndrome-one word gives this mask: the integer vector t=(4−Nx)/3 has sum and squared norm 88, hence is binary. Its pencil counts are 4(2−x). Consequently a positive point is on nine unselected lines, a negative on one, and a zero on five. On a line with j negatives there are i=4+j positives when unselected and i=1+j when selected.

Assume O is a hole. On an unselected line through O any negative would give i+2j≥7 and hence a short translate marking O. The same holds with two negatives on a selected line through O. The five unselected lines through O therefore contain four positives and zero negatives apiece. An unselected line M containing at least two negatives would give the nonsparse kernel word x−M of weight 39−3j≤33, zero at O. For a kernel word of weight 33 zero at O, some line through O has max(2i+j,i+2j)≥6: otherwise both values are at most 3 by their residues, the possible types are only (0,0),(1,1), and the pencil covers at most 26 points. For weight 30 a nonempty line in the pencil has maximum at least 3. Adding the appropriate sign of the kernel word to this line creates a short nonzero-syndrome word marking O. Thus the unique unselected lines M₁,M₂,M₃ through the three negatives are distinct, with five positives on each.

For each M_i, g=x−M_i, reduced to signed entries, is a nonsparse kernel word of weight 36. It is zero at O. If one of the five unselected lines U through O meets M_i at an unmarked point, g has type (4,1) on U. The shift −g+U has weight 40 and marks O. It is nonsparse because otherwise x would use at most five signed lines. Hence every such U meets each M_i at a positive point. This is the constraint used in the count below.

## Two exact intersection budgets

Let V contain the unselected lines with four positives and no negatives meeting all three M_i at positive points. Write z=|V| and d_p for the number through p. Every hole has d_p=5, and every point on the three M_i outside their five-positive subsets has d_p=0. The two budgets, summing over all 157 points, are

    sum binom(d_p,2) = binom(z,2),
    sum (d_p−1)(d_p−2)/2 = binom(z,2)−13z+157.

Both summands are nonnegative, including at d_p=0. Six holes would use 60 units in the first budget and 36 in the second. To charge the marked positives, in any group of k points with total incidence d the two convex summands have minimum when degrees differ by at most one.

First suppose the same positive belongs to all three M_i. Let t be the number of eligible lines through this point, 1≤t≤6 because three of its nine unselected lines are M_i themselves. The z₀=z−t other lines each meet one of the four private positives on each M_i. Two such groups determine at most 16 lines, so z₀≤16. Each four-point group has total incidence z₀. There are 24 points of degree zero on the three M_i. Charge those points, the common point of degree t and the three four-point groups.

In the other cases let m be the number of pairwise intersections that are positive. Each is on two M_i, and no eligible line can contain two of them. Put t_ij for the number of eligible lines through the shared positive of M_i,M_j, or zero if there is no such positive. If present, the point gets at least one eligible line from the pencil at O. Group i has k_i=5−number of shared positives on M_i private positives. A line through a shared positive must meet the third group at a private positive, so t_ij≤k_l with l the third index. The z₀ regular eligible lines satisfy z₀≤k_i k_j for every distinct i,j. The total degree of private group i is z₀+t_jl. At least 21+m points on the special lines have degree zero; this remains true if the three lines meet at one unmarked point. Charge those zero points, the shared positives individually, and the three private groups.

In every case the two remaining budgets cannot both pay for six holes. The maximum of the smaller integer bounds is five for m=0,1,2,3 and for the common-positive case. Python and Lean evaluate these bounds independently, with Lean checking all three labeled shared counts directly. The geometric reduction to the budgets is given above. The finite budget calculation was independently kernel-replayed and uses no axioms. [Python verifier](MaskCoverage.py) · [Lean budget certificate](HoleBudget.lean)

## Why one hole survives the current tests

Around a single O its thirteen lines have types (4,0) five times, (2,1) three times and (1,0) five times. Each M_i meets the first five at positives, its own negative-point ray at the negative, and all other rays at zeros. If the M_i form a triangle their three pair intersections lie on distinct rays. A shared point cannot lie on either participating negative's own ray. In the concurrent case the common point lies on a four-positive or a one-positive ray. Relabeling equivalent rays and negatives gives twelve cases.

In every case the smallest nonzero-syndrome translate of x marking O that uses at most eleven of these sixteen lines has weight 43. This exact dynamic program keeps the sum of the thirteen ray coefficients modulo three and the number used. Off O the rays are disjoint, so their contributions to the weight add. The choice of the three M_i coefficients is exhausted independently. Restricting to eleven ensures a short resulting word would still be nonsparse. The twelve local layouts need not extend to a plane.

An independent rational complete-spectrum and marked-line solution has more than 120 million words of composition (31,3) and still misses O throughout F. All 2053 earlier inequalities, the complete Fourier transform and all individual marked-line orbit equations pass in exact arithmetic. It is a feasible rational assignment to those equations. Neither the masks nor the words have been realized globally. [Rational witness](uncovered-point-mask88.json) · [Exact replay](UncoveredPoint.py)

    python3 MaskCoverage.py
    python3 UncoveredPoint.py uncovered-point-mask88.json
