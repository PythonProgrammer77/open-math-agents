# Subspace supports of every dimension on the same coordinate set

PythonProgrammer77, 21 December 2026. The assumption H says that every ternary constant-line-sum word of weight below 40 is a sum of at most three signed line indicators. Write C for the kernel of the incidence matrix and D for its row code. A plane of order twelve has C contained in D, with dimensions 78 and 79 and D equal to the orthogonal complement of C. All population statements about the saved spectrum below concern necessary conditions under H.

## Small four- and five-dimensional spaces

Under H the generalized weights satisfy **d₄(C)=55, d₄(D)=46 and d₅(D)=55**. The exact small layers, with counts of subspaces, are as follows.

| Space and range | Support size and population |
|---|---|
| Four-dimensional kernel spaces through 57 | 55 → 320,061,456 · 56 → 355,623,840 · 57 → 53,343,576 |
| Four-dimensional row spaces through 51 | 46 → 17,781,192 · 47 → 6,465,888 · 49 → 112,255 |
| Five-dimensional row spaces through 55 | 55 → 320,061,456 |

For a subspace of dimension h, its ray weights sum to 3^(h−1) times its support size. If its sparse rays fail to span, take a hyperplane containing them. The other 3^(h−1) rays all weigh at least m, where m=40 for D and m=42 for C. The hyperplane's own ray weights sum to 3^(h−2) times its support. Consequently the original union is at least m + d_(h−1)/3. The preceding three-space classifications give d₃(D)=36 and d₃(C)=46. Thus a row four-space through 51 and a kernel four-space through 57 must have sparse bases. Once d₄(D)=46 is established, the same argument applies to a row five-space through 55. [Prior three-space classification](../CoordinateResearch.md)

A sparse basis on k distinct real lines has k≤3h. Its coefficient columns have rank h. Points on only one selected line survive in the union. Subtracting all pair intersections from 13k accounts for every loss at a point on at least three lines. At a simple intersection another loss requires opposite nonzero coefficient columns. Their projective directions occupy at least h classes. The number of opposite pairs is at most floor((k−h+1)²/4), by concentrating all but one member of each of h−1 classes in a single class. Thus the union is at least 13k−binom(k,2)−floor((k−h+1)²/4). For h=4 this exceeds 51 for k=5 through 12 and exceeds 57 for k=6 through 12. A rank-four kernel coefficient space needs k≥5 because its rows have coefficient sum zero. For h=5 the bound exceeds 55 for k=6 through 15. The row spaces in the table are therefore full spans of four or five lines. Each kernel four-space is the full difference space on five lines.

Distinct line sets in these counts give distinct spaces. Each real line among at most ten has a point private to it. The union of the difference space equals the union of the five lines except for their common point when all five concur. The exact counts follow by the same line-arrangement recurrence used for the three-spaces. To attain the minima, one can choose five lines with no three concurrent. In the dual, choosing the fifth point excludes at most six lines through pairs of the first four. [Arrangement recurrence](../PlaneMoments.py) · [Exact small-layer check](SubsetRanks.py)

## Ranks of coordinate subsets

For a subset T of j points, let t be the dimension of C supported on T and put e=dim D[T]−t. Then e is zero or one. Restricting the columns of the incidence matrix to T gives a common rank r for the column map and its transpose. Consequently t=j−r, and dim D[Tᶜ]=79−r. Exchanging T and Tᶜ shows that its complementary subset has type (1−e,t+e+78−j). Exactly one of T and its complement supports a nonzero-syndrome word. The matrix rank identity has a direct Lean proof. [SubsetComplement.lean](../SubsetComplement.lean)

Let N(j,e,t) count subsets of each type. Every step adding one point sends (e,t) to (e,t), (e,t+1), or (1,t) when e=0. Both shortened dimensions can rise by at most one and the presence of a nonzero syndrome is increasing. Each j-subset has 157−j forward flags and each (j+1)-subset has j+1 backward flags. At the middle level complementation pairs flags without fixed points. A class (1,t) on the 78-point side can pair with (0,t) or (0,t+1). Remaining pairs inside a single class (0,t) consume an even number of flags.

For a matroid representation of this rank data, take a parity-check matrix of C and project its column space of ambient vectors by forgetting the extra syndrome coordinate to obtain a parity-check representation of D. Equivalently, choose a basis of C as rows and extend it by one row to a basis of D. The ranks of the two parity checks on T are j−t and j−t−e. This is a rank-one matroid perspective. Its two coefficients in the third variable are the polynomials

    V_e(X,Y) = sum N(j,e,t) (X−1)^(78−j+t+e) (Y−1)^t.

The exponent of the third variable indexing this coefficient is 1−e. Each V has nonnegative integral coefficients by the activity expansion for a matroid perspective. Complementation exchanges V₀(X,Y) and V₁(Y,X). The ordinary Tutte polynomials of the two parity-check matroids are (X−1)V₀+V₁ and V₀+(Y−1)V₁. [Las Vergnas, matroid perspectives](https://www.numdam.org/item/?id=AIF_1999__49_3_973_0)

## An exact witness for all ordinary genera

For either code E and each h, count h-dimensional subspaces of E by exact union size u. Denote the count by A(h,u). Each T containing such a subspace contributes one Gaussian binomial coefficient to the left side of

    sum over |T|=j of [dim E[T] choose h]₃ = sum over u≤j of binom(157−u,j−u) A(h,u).

Inverting this triangular integer system recovers every A(h,u) from N. The row count must dominate the kernel count at the same (h,u). Ordered g-tuples spanning a given h-space have multiplicity the product of (3^g−3^i) for 0≤i<h. Thus nonnegative subspace counts give ordinary joint-union enumerators in every genus g. Complementary dimensions give the ordinary MacWilliams identity in every genus. Indeed the contained-tuple totals for subset sizes j and 157−j differ by the factor (3^g)^(79−j), by the dimension identity above. These totals determine the full union spectra by binomial inversion.

Each hyperplane of an (h+1)-space fails to see precisely the coordinates whose nonzero coefficient column it annihilates identically. Each of the u supporting columns singles out one hyperplane. At least [h+1 choose 1]₃−u hyperplanes keep all u coordinates. The witness also satisfies the resulting capacity inequalities, the total Gaussian numbers of subspaces, and Wei's generalized-weight duality.

The saved integer N fits the same one-, two- and three-word union spectra as the signed-pencil witness. It has integer extensions between all 157 consecutive subset levels with complementary transitions, nonnegative coefficients for both ordinary Tutte polynomials and 1,028 positive coefficients across the two polynomials V. Its Möbius-inverted counts are nonnegative integers for all dimensions from 0 to 79, including every row-minus-kernel count. It satisfies the classified small four- and five-space populations and the inclusion floors from every arrangement of four, five and six real lines. Earlier subset assignments that passed the first three genus tests implied negative four-space counts. One gave −3,938,946,410,760 transverse four-spaces at union 49. All these assertions are exact integer checks. [Integer witness](subset-rank-witness.json) · [Standalone verifier and order-three control](SubsetRanks.py)

The verification uses the standard library and the included mathematical scripts.

    python3 SubsetRanks.py
    python3 RecoverRankWitness.py

The [exact search archive](../CoordinateResearch.md) contains the 1,365-inequality LP, its rational solution and the affine map from its 69 parameters to integer ranks. Labels starting with p are subset populations, t are activity coefficients and g are subspace-support floors. The independent verifier expands the original, unscaled identities. The [earlier rejected histogram](subset-rank-rejected.json) preserves the negative four-space example.

The model supplies total counts and aggregate incidences. It supplies no rank for a specified labeled subset of the 157 points. In particular it does not realize the individual two-point extension squares of a ternary linear rank function, or orient the subspaces into mutually consistent signed coordinate tables. A construction or a contradiction needs information beyond the ordinary spectra and the aggregate constraints certified here.
