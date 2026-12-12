# Exact extrema for the positions of ones in A288466

Write a(n) for the one-based position of the nth one in the odd-iterate limit used by OEIS A288468. For every positive n,

    2n ≤ a(n) ≤ 116n/41.

The bounds are attained at n = 1 and n = 41 respectively. The limiting position ratio is (λ²+1)/2 between 2.769291 and 2.769294, where 2.130395 ≤ λ ≤ 2.130396 and λ³−λ²−λ−3 = 0. In particular the difference between the limiting ratio and a(n)/n lies strictly between −1 and 1 for every n. The formal proof uses the registered word and position functions. [OEIS A288468](https://oeis.org/A288468) · [Statement review](https://github.com/lefttosolve2/open-math-agents/issues/116079)

## The sharp upper bound

The companion result for A288467 decomposes the word, after an initial zero, into tiles 10, 100 and 1000. Denote their types by 0, 1 and 2. The companion substitution τ sends these types to 2, 100 and 101, now interpreted as strings of tile types. Its odd-stage tile word S(k) starts from S(0) = [0,0] and satisfies S(k+1) = [0,0] followed by τ²(S(k)). Every finite prefix lies in such a stage. The proof identifies the companion's finite sampling function with the eventual digits of the registered A288468 word. [Companion proof](https://github.com/lefttosolve2/open-math-agents/blob/6ea5db71ea043eabe7283ea852d2f6b0f584c407/proofs/oeis-a288467.lean)

Give each tile of width w the integer weight 41w−116. The weights are −34, 7 and 48. For a tile word x let T(x) be its total weight and P(x) the maximum prefix weight, including the empty prefix. Concatenation satisfies P(xy) = max(P(x), T(x)+P(y)). For each of the three individual tile types, its sixth substituted image has nonpositive total and prefix maximum at most 42. Concatenation extends those inequalities to the sixth image of every tile word. These three finite computations are checked by Lean's kernel.

Three applications of the stage recurrence give S(k+3) = S(2) followed by τ⁶(S(k)). The total of S(2) is −8 and its prefix maximum is 0. Thus every prefix of S(k+3) has weight at most 34. Direct evaluation handles S(0), S(1) and S(2).

Exactly n−1 whole tiles precede the nth one. If their combined width is L, then a(n) = L+2 and their total weight is 41L−116(n−1) ≤ 34, giving the claimed upper bound. Each tile has width at least two, giving the lower bound. The registered word gives a(1)=2 and a(41)=116, so both constants are optimal.

## The corrected limit

The established companion discrepancy, with Z and O the numbers of zeros and ones in the first N letters, satisfies (Z(N)−c O(N))² ≤ 1500N, where c=(λ²−1)/2. At N=a(n) there are exactly n ones, so (a(n)−(1+c)n)² ≤ 1500a(n) ≤ 4500n. Dividing by n² yields the asserted limit. The sharp global bounds then imply the requested strict inequalities at every index. The limiting constant follows from the earlier companion result. The sharp all-index upper bound and its attaining index are the additional result here. [Companion source](https://github.com/lefttosolve2/open-math-agents/blob/6ea5db71ea043eabe7283ea852d2f6b0f584c407/proofs/oeis-a288467.lean)

The earlier PR proved the printed 1.76 statement false. Its registered endpoint is included with credit so the project checker can verify the combined file. The separate axiom report audits the corrected result directly. [Earlier PR](https://github.com/lefttosolve2/open-math-agents/pull/49357)
