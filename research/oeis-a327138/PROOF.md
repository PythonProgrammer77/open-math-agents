# The positions of the strict local minima of cos(2k)

For $n\geq1$ let $b(n)$ be the $n$th positive integer $k$ with $\cos(2k)>\cos(2k+2)<\cos(2k+4)$. Then
$$b(n)=\left\lfloor n\pi-\frac{\pi+1}{2}\right\rfloor,$$
and
$$2.07<\frac{\pi+1}{2}<n\pi-b(n)<\frac{\pi+3}{2}<3.08.$$
This is the local-minimum sequence A327139 identified in the project review of the misplaced A327138 conjecture. [Statement review](https://lefttosolve.com/p/oeis-a327138) · [Local-minimum definition](https://oeis.org/A327139) · [Printed bound](https://oeis.org/A327138)

For every real $x$, one has $\cos(x)-\cos(x+2)=2\sin(x+1)\sin(1)$. Since $\sin(1)>0$, the two comparisons at $k$ say that $\sin(2k+1)>0$ and $\sin(2k+3)<0$. Their arguments are distance $2<\pi$ apart. Reducing the first argument modulo $2\pi$, the signs change in this direction exactly when an odd multiple of $\pi$ lies strictly between the arguments. Thus $k$ qualifies exactly when
$$2k+1<(2j+1)\pi<2k+3$$
for some $j\geq0$. Irrationality of $\pi$ excludes equality at the endpoints. For each $j$ the unique integer is $k=\lfloor((2j+1)\pi-1)/2\rfloor$. These integers are positive and strictly increase since successive floor arguments differ by $\pi>1$. They exhaust the qualifying positions in order. Substituting $j=n-1$ gives the formula and the bounds.

`KimberlingCos.nth_position` proves that `Nat.nth` of the original strict cosine comparisons equals this floor sequence. `KimberlingCos.intended` states the one-based floor formula and both pairs of strict inequalities for every positive index. The registered disproof of the literal rise claim is credited in `Corrected.lean`.

## Prior work

The site review identified the sequence and tested the interval through 200,000. Earlier work disproves the printed claim about *rises*, including failures at ranks one and five. The searched OEIS entries, their edit histories, project PRs, external Lean code and literature supplied no earlier all-index proof for the local minima in this search. A026309 and A246303 concern single rises under different indexing or step sizes. [Previous project disproof](https://github.com/lefttosolve2/open-math-agents/pull/10797) · [External rise refutation](https://github.com/thatnealpatel/proofs/blob/523bc69e76a9b500ea3fc45731b69bb0474a4dba/Proofs/Analysis/A327138Refutation.lean) · [Sister entry history](https://oeis.org/history?seq=A327139) · [Related rise sequence](https://oeis.org/A246303)
