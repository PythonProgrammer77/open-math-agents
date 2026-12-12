# Limiting positions of the ones in Kimberling’s A284932

Let $a(n)$ denote the one-based position of the $n$th one in the fixed word obtained from $00$ by repeatedly replacing $00$ by $001$ and $1$ by $10$ from left to right. Let $r$ be the root in $[1.55897,1.55899]$ of $r^4-r^3-2r+1=0$. Then

$$\lim_{n\to\infty}\frac{a(n)}{n}=r^3-1=2.7889731623\ldots,\qquad 2n\le a(n)\le 3n\quad(n\ge1).$$

This gives the corrected decimal and both strict inequalities in the original conjecture, for every positive index. The decimal estimate $1+4/\sqrt5$ suggested on the review thread is about $2.78885438$ and lies below the interval for $r^3-1$. [Original conjecture](https://oeis.org/A285303) · [Problem review](https://github.com/lefttosolve2/open-math-agents/issues/115897)

Represent a one followed by zero, one, two or three zeros by $A,B,C,D$, respectively. On these blocks the rule is $A\mapsto B$, $B\mapsto C$, $C\mapsto DA$, $D\mapsto DB$. Write $S$ for this substitution. The word after $k$ passes consists of the initial $00$ and the encodings of $A,S(A),\ldots,S^{k-1}(A)$. Lean proves this identity directly for the upstream string replacement. It also proves that the one-based position of the $(n+1)$st one is three plus the encoded length of the first $n$ blocks.

For a block word $u$, let its error be its encoded length minus $(r^3-1)|u|$. On four-dimensional vectors the operation that sums errors over a substituted letter is
$$T(v)=(v_B,v_C,v_D+v_A,v_D+v_B).$$
The positive left eigenvector $(r-1,r^2(r-1),r(r-1),r)$ annihilates the initial vector of errors. It continues to annihilate every substituted error vector. Each such vector therefore has a nonpositive and a nonnegative entry. Using weights $(100,156,243,279)$, the four rows of $T^6$ give an error bound of $14^j$ times the respective weight after $6j$ substitutions. Three hundred times the block count grows at least as fast as $(57/4)^j$ times that weight. Thus the absolute error per block in each complete image is at most $300(56/57)^j$. For fixed $j$, an arbitrary prefix consists of a fixed initial word, whole images at depth $6j$, and at most one final incomplete image. Taking a sufficiently long prefix and then increasing $j$ proves ordinary convergence.

Each complete first-level image has encoded length between two and three times its number of blocks. A partial image can exceed three times its count by at most one. Accounting for the initial $00$ and the first block $A$ gives the two integer bounds above, including the small indices.

## Priority and verification

The gap substitution also appears in the earlier A286938 proof of the length recurrence for the finite iterates. The earlier review of A285303 checked the corrected bound numerically through 518,832 indices and suggested a nearby constant. Cloitre, Fokkink, Joshi and Rust mention this word in their introduction and treat a different replacement rule in their frequency result. The searched OEIS history, project threads, public Lean sources, preprints and related entries yielded no prior proof of this exact limiting ratio and all-index bound. [Earlier length proof](https://github.com/lefttosolve2/open-math-agents/pull/27842) · [Numerical review](https://github.com/lefttosolve2/open-math-agents/issues/115897) · [Related paper](https://arxiv.org/html/2612.07657v1#S1) · [OEIS history](https://oeis.org/history?seq=A285303)

The theorem ZeroGaps.intended uses the upstream definition of the nth position. ZeroGaps.position_bounds gives the sharper integer inequalities. The registered literal-decimal disproof at the end of Corrected.lean is credited to its existing author.
