# Responses and first crossings in A362373

The sequence follows Recamán's addition or novel subtraction unless the index n previously appeared. At a previously seen index its value is the sum of all earlier positions i with f(i)=n. The original question asks whether every nonnegative integer occurs.

Lean proves the quadratic bound 3 f(n) ≤ n² for every response. Write A for the earlier sources with value n, and D for their complement in the first n indices. A responding source i in A has its own earlier sources. These sets are disjoint for different i and lie in D. For the other sources i in A, the previous index i−1 lies in D, since an ordinary move of positive size cannot have the same value at two successive positions. Each charge of the first kind costs at most its source's response n. Each charge of the second kind adds one to its predecessor. Therefore the sum S of A satisfies S ≤ 2 sum(D) + n, giving 3S ≤ n². The same argument supplies an exact global sum identity.

For every L≥1 the first value at least L occurs by time L. That value is at most 2L−1 or its triple is at most (L−1)². A first crossing can overshoot an individual target. The other lemmas distinguish the forced circumstances for missing indices that move down, double their index after two moves, or merge with an older source. A missing interval [L,U] forces f(t−1)>U+t throughout L≤t≤U−L.

The first 3,200,000 steps matched all 16,385 terms published in the source table. Exactly 810,455 responding indices obeyed the quadratic bound. Independent sums over sources and responses both gave 1,027,905,069,172. Among 1..60,000, 13,286 values had yet to appear. An as-yet unobserved value can occur later. No proof of unrestricted coverage was obtained.

Compile Flow, Accounting, Obstruction, Budget, and Crossing, in that order, against the pinned project statement. The audit records the Lean axiom lists. Compile census.cpp with a C++ compiler and run it with step count, upper limit on values of interest, output table path, and the original b-file path. The table records individual finite observations.

[Original conjecture](https://oeis.org/A362373) · [Last-occurrence sibling](https://oeis.org/A340612) · [Product sibling](https://oeis.org/A364929)
