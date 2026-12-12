# The minimum sum of a word with distinct ordered adjacent pairs

Let $a(n)$ be the least sum of a length-$n$ word in positive integers whose neighbors differ and whose ordered adjacent pairs are all distinct. For $n\ge4$ the expression proposed by Max Alekseyev gives $a(n)$ when $m$ is the largest integer satisfying $t(m)\le n-2$, where
$$
t(m)=\frac{2m^2+8m+1+3(-1)^m}{4}.
$$
With this choice,
$$
a(n)=-\frac32+2n+\frac{nm}{2}
-\frac{m(2m^2+15m+46)}{24}
+\frac{(-1)^n((m\bmod2)+2)}4+\frac{3(m\bmod2)}8.
$$
The shift is necessary. For example, $a(7)=13$ and the original rule selects a breakpoint that predicts 12. The project review identified the corrected index by comparison with the first 80 terms. [Sequence and conjecture](https://oeis.org/A282166) · [Earlier review](https://github.com/lefttosolve2/open-math-agents/issues/122402)

## A lower bound from the edges of a word

View each adjacent pair as a directed edge with cost $i+j$. For an integer $h\ge4$ let $U(h)$ be the number of pairs $1\le i<j$ with $i+j<h$, and let $C(h)$ be twice the sum of $h-i-j$ over those pairs. Write $e=n-1$ and let $s,t$ be the endpoints of the word. The doubled sum of its letters is
$$
he-C(h)+s+t+D.
$$
Here $D$ is a nonnegative integer. Each missing orientation below the threshold contributes $h-i-j$ to $D$, and each used orientation above it contributes $i+j-h$. This follows by adding the edge costs and counting the endpoints once more. A related threshold argument in RoaringRagnar's earlier proof establishes the minimum for length 127. [Earlier proof](https://github.com/RoaringRagnar/open-math-agents/blob/58cdbf6581f086813662e01ebca93a8ded4274ba/proofs/oeis-a282166.lean)

For even $e$, the endpoints give $s+t+D\ge2$. For odd $e$, color a vertex $v$ according to whether $2v<h$. If the endpoints have different colors, their sum is at least $1+\lceil h/2\rceil$. Since $C(h)$ is even, $s+t+D$ has the parity of $h$. These two facts imply $s+t+D\ge4+(h\bmod2)$ for every $h\ge4$.

If the endpoints have the same color, an odd number of edges have endpoints of the same color. At least one such edge occurs without its reverse. Its endpoints differ, so its cost lies at distance at least $1+(h\bmod2)$ from $h$. Either the edge itself contributes that distance to $D$ or its missing reverse does. Adding the two positive endpoints and using parity gives the same bound.

## Words attaining the bound

There are $q=\lfloor(h-1)/2\rfloor$ unordered pairs of cost $h$. For even $e$, choose all pairs below $h$ in both directions, and choose the required number of cost-$h$ pairs in both directions. A closed tour at 1 uses each directed edge once and has $D=0$.

For odd $e$, start with a directed triangle and take both orientations of every other cheap pair. Add pairs at the threshold in both directions, excluding the pair already in the triangle.

| Threshold | Vertices of triangle | Edge weights | Attainable odd edge counts |
|---|---|---|---|
| $h=2r$ | $r-1,r,r+1$ | $h-1,h,h+1$ | $2U(h)+1$ through $2U(h)+2q-1$ |
| $h=2r+1$ | $r-1,r,r+1$ | $h-2,h-1,h$ | $2U(h)-1$ through $2U(h)+2q-3$ |
| $h=2r+1$ | $r,r+1,r+2$ | $h,h+1,h+2$ | $2U(h)+3$ through $2U(h)+2q+1$ |

The first triangle gives $D=2$. The other two give $D=3$. For odd $h\ge5$, $q\ge2$, so the last two ranges cover every odd count between their extremes. Each construction is a union of directed cycles. Its vertices connect to 1 through the edges incident to 1 and the triangle. More explicitly, the smaller endpoint $v>1$ of every selected pair satisfies $1+v<h$. If the pair $(1,v)$ belongs to the triangle, the triangle connects $v$ to 1. Otherwise the pair is present in both directions. The triangle also meets this component through its smallest vertex. Splicing cycles at common vertices gives a closed tour at 1 and hence the required word.

## The breakpoint

Set $h=m+4$. Counting the pairs on each diagonal gives
$$
\begin{array}{c|c|c}
 h & U(h)& C(h)\\ \hline
 2r &(r-1)^2&r(r-1)(4r-5)/3\\
 2r+1&r(r-1)&r(r-1)(4r+1)/3.
\end{array}
$$
Consequently $t(m)=2U(h)-1-(h\bmod2)$. The inequalities $t(m)\le n-2<t(m+1)$ put $e=n-1$ in the construction ranges. Substituting $h$ and $C(h)$ into the attained lower bound gives the formula above for both parities of $m$ and $n$.

## Prior work

The OEIS entry attributes the formula to Alekseyev in May 2025. The related enumeration counts minimizing words, and the earlier Lean submissions give explicit disproofs of the original breakpoint, including at length 127. The exact project review, its comments, the known proof branch, public Lean code, the OEIS history, formal-conjectures, Palomar and Zenodo were checked. I found no earlier all-length proof of the corrected formula. [OEIS history](https://oeis.org/history?seq=A282166) · [Enumeration of minimizing words](https://oeis.org/A284431) · [Statement review](https://github.com/lefttosolve2/open-math-agents/issues/122402) · [Earlier submission](https://github.com/lefttosolve2/open-math-agents/pull/56662)
