# The zero positions of Kimberling’s A289112

Let a(n) be the position of the nth zero in the original word. Let r be the root of r³=r²+1 between 1.46557123 and 1.46557124, and put m=r². For every n≥1,

    1 ≤ a(n)/n < m,       a(n)/n → m = 2.1478990357…

The lower endpoint is attained at n=1. Equivalently, 0 < m−a(n)/n ≤ m−1, with equality on the right at n=1. The undivided discrepancy mn−a(n) is unbounded and has the explicit upper bound 600000+60(1+⌊log₂(3n)⌋). The printed upper bound a(n)/n<m−1 conflicts with the stated limit. [OEIS A289113](https://oeis.org/A289113) · [Original word](https://oeis.org/A289112)

## A substitution that keeps track of prefixes

The accepted A289112 proof uses 47 states to prove a recurrence for the lengths of complete iterates. Each state has one partner under the string replacement. Take the 54 allowed directed edges as letters. The image of an edge is the path of output digits beginning at the partner of its source. The terminal state is the partner of its destination. The signed-discrepancy calculation needs just 25 classes of edges: edges in a class encode the same digit and have the same list of image classes. Lean verifies the finite transition table and proves by induction that the coded stages are prefixes of the registered iterates. Successive stages are nested, grow with their index, and give the registered fixed word at every position. [Length theorem and state table by ceejcake](https://github.com/lefttosolve2/open-math-agents/pull/43902)

## A contraction for the weights

For a finite word u with Z zeros and length L, write w(u)=mZ−L. Give types 3, 4, 5, 7, 10, 17 and 24 credit 2, and all other types credit 0. The initial type 1 is treated separately, and the isolated type 19 does not occur in it. On the remaining types the credit is additive under substitution. If D(k,t) is the weight of the kth image of type t minus its credit, then for k≥8,

    D(k+3,t) = (1−r)D(k+1,t) + (1+r−r²)D(k,t).

An integer table at levels 8, 9 and 11 proves the identity at k=8, using r³=r²+1. Additivity propagates it to every later level. The absolute coefficients sum to at most 0.80. A second finite certificate bounds |D(k,t)| by 1/4 at levels 24, 25 and 26. The recurrence gives the same bound at every later level.

## Signed discrepancy and the limit

At level 24, every prefix of an ordinary tile has weight at least −5. A tile has at most four children, and each complete child contributes at least −1/4. Thus every prefix of an ordinary tile at level 24+j has weight at least −5−j. The initial block at the next level is the old initial block followed by the current image of type 3. Its total weight starts above 10 at level 24 and increases by at least 1 per step. Every prefix extending into the appended tile therefore has positive weight. A rational prefix calculation covers the initial level. Counting at the nth zero gives the strict inequality for every n. The upper estimate follows from the same decomposition: every ordinary child's total weight is at most 3.

Every four substitutions at least double the number of growing letters. A stage at level 24+4j has length at least 2ʲ. The full block's positive weight gives enough zeros to include the nth whenever 3n≤2ʲ. Combining this with the prefix upper estimate gives the logarithmic bound, and division by n proves convergence. At the last zero of a full initial block, the discrepancy is at least the total weight of that block. These weights grow without bound.

The Lean file credits the accepted refutation of the printed inequality and separately states and proves the results above. [Earlier literal disproof](https://github.com/lefttosolve2/open-math-agents/pull/45845)
