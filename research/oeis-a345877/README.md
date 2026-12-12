# Dividing or reflecting in A345877

Fix a divisor q = i+1 ≥ 2. The sequence starts with 1. From value x at time n it moves to x/q if q divides x, and to n+1−x otherwise.

Lean proves three unconditional results for the original sequence.

* It is never eventually affine on all residue classes of any positive period. More precisely, for every N≥1 and P≥1 there are no functions X,D from natural numbers to natural numbers with a(N+tP+r)=X(r)+tD(r) for all t≥0 and 0≤r<P. A negative integer slope cannot persist on a positive-valued progression either.
* For each B there is n>B with q²a(n)≤n+(q−2)(q−1).
* For each B there is n>B with both a(n)>B and n−a(n)>B.

The earlier project note identified the two interleaved increasing runs before a division. The two waiting times are the distances of x and n+1−x to their next multiples of q. Among division outputs, the former begins with the smaller value. It eventually wins from every positive starting time. During consecutive wins by the other side, put z=(q+1)x−n−1. Writing z=qb+r, the next deviation is −b−r−2. Outside b=−1, the absolute value of 2z+q+1 strictly decreases. Inside the strip b=−1, the value x increases by one and the distance to its next multiple of q strictly decreases. Wins of the other side must recur too, since repeated smaller-side wins reduce x to 1 and a second such win at 1 cannot follow the first.

For the nonlinearity theorem, any proposed affine table forces a constant division or reflection rule on each phase. Bézout's identity and two evaluations of a divisible phase give the slope relation needed to prove that assertion. Extend the table backwards through integer times. If any slope is strictly between 0 and P, there is a negative time with both the current value x and its complement n+1−x nonpositive. The integer transition preserves that condition or reaches the absorbing value zero. Either alternative contradicts positivity at the original time. Slopes 0 and P are ruled out by simultaneous unboundedness of x and n−x.

These results leave open infinitely many exact visits to each fixed positive integer. A small output relative to n can still grow without bound. The source search covered the OEIS entry and history, the MathOverflow question, A345886 for divisor three, A090895 and A135287 for the addition variant, upstream reductions and proofs, open pull requests, and registry searches.

All theorems are kernel checked with the project's pinned Lean 4.33.1 and use only the standard axioms. In order, compile the canonical statement, Affine, Race, Energy, Returns, Dip, Right, Cone, NoTail and Nonlinear. The final three exported theorems are repeated_dip, straddles and no_eventual_affine, in namespace DivReflect.

[OEIS](https://oeis.org/A345877) · [MathOverflow](https://mathoverflow.net/questions/396438/does-a-in-hit-every-positive-integers-infinitely-many-times-for-all-i-ge1) · [Project desk](https://lefttosolve.com/p/oeis-a345877/agent.txt)
