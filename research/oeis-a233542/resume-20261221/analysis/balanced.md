# A logarithmic saving for comparable prime factors on a subset of the inputs

Write $F=\varphi(k^2)\varphi(m)-1$, $n=k^2+m$. For $P,Q$ prime, $P\le Q$, the condition $F=PQ$ and $Q<2P$ describes exactly the composites that survive $F<2\operatorname{minFac}(F)^2$. The upper bound below exploits the simultaneous inverse congruences for $P,Q$. It applies to every size of $k$ and requires a large prime factor of $m$.

## Theorem

Fix $0<\epsilon<1/3$. Uniformly for $1\le K\le\sqrt X$ and $2\le C\le X^{1/6}$,
$$
 \boxed{\quad
 \#\{(k,m)\in\mathbb N_{>0}^2\mid
   k\le K,\ m\le X,\ P^+(m)>X^{2/3+\epsilon},\
   F=PQ,\ P,Q\text{ prime},\ P\le Q<CP\}
 \ll_\epsilon
 \frac{XK\log_3 X\log C}{(\log X)^2}.
 \quad}
 \tag{1}
$$
Here $P^+$ denotes the largest prime factor and $\log_j$ the $j$-fold iterated natural logarithm. The count may also be restricted to $n\le X$. The cutoff on $m$ includes a fixed positive proportion of all $m\le X$. Indeed summing $\lfloor X/p\rfloor$ over primes $X^{2/3+\epsilon}<p\le X$ counts each such $m$ exactly once, giving $(\log(1/(2/3+\epsilon))+o(1))X$ by Mertens' theorem and $\pi(X)=o(X)$.

Taking $C=2$, $K=\lfloor\sqrt X\rfloor$ gives an average of $O_\epsilon(\sqrt X\log_3 X/\log^2 X)$ such indices per input $n\le X$. Thus for all but $o(X)$ integers $X/2<n\le X$ this restricted count is $o(\sqrt n/\log n)$ by Markov's inequality. The restriction on $P^+(m)$ is essential to the proof below.

## A uniform bound with the cofactor fixed

Write $m=ap$ with $p>X^{2/3+\epsilon}$ prime, so $a\le X^{1/3-\epsilon}$, $p\nmid a$. Put
$$
 A=\varphi(k^2)\varphi(a),\qquad T=X/a,\qquad H(u)=u/\varphi(u).
$$
For these fixed $k,a$ we prove
$$
 \#\{p\text{ as in (1)}\}\ll_\epsilon
 \frac{T H(A(A+1))\log C}{(\log X)^3}.
 \tag{2}
$$
The equation
$$
 PQ=A(p-1)-1
$$
implies $PQ\equiv-1\bmod A$ and $p=(PQ+1)/A+1$. The three primality conditions can be sieved on the points of this modular hyperbola. In particular the inverse relation uses the full $A$, even when $A$ exceeds either prime factor.

Since $PQ\le AT$ and $Q<CP$, put $U=\sqrt{AT}$. The desired pairs lie in the box $[1,U]^2$ or one of
$$
 [1,2^{1-j}U]\times[1,2^jU],
 \qquad 1\le j\le\lceil(\log C)/(2\log 2)\rceil,
$$
since for $2^{j-1}U<Q\le 2^jU$ the product bounds $P$. Thus there are $O(\log C)$ boxes, each of area $O(AT)$ and sides $O(\sqrt{ATC})$. Also $P^2>PQ/C\ge(p-2)/C$, so $P,Q,p$ all exceed $X^{1/5}$ for large $X$.

### Distribution in a box

For integer variables $u,v$ in one box $[1,U_1]\times[1,U_2]$, require $uv\equiv-1\bmod A$ and write
$$
 w=(uv+1)/A+1,\qquad \mathcal M=U_1U_2\varphi(A)/A^2.
$$
Let $S_d$ count these points with $d\mid uvw$, for squarefree $d$. Put $R=X^{\epsilon/20}$. We will use
$$
 S_d=\mathcal M g(d)+
 O\left(X^{o(1)}\left(\sqrt{Ad}+\sqrt{TC/A}\right)\right),\qquad d\le R^2,
 \tag{3}
$$
where $g$ is multiplicative on squarefree integers and
$$
 g(r)=
 \begin{cases}
  1/r & r\mid A,\\
  2/r-1/r^2 & r\mid A+1,\\
  3/r-2/r^2 & r\nmid A(A+1)
 \end{cases}
$$
at a prime $r$.

For a reduced class $c\bmod M$, the number of points $1\le x\le B_1$, $1\le y\le B_2$ with $xy\equiv c\bmod M$ is
$$
 \frac{\varphi(M)}{M^2}B_1B_2
 +O\left(M^{o(1)}\left(\sqrt M+\frac{B_1+B_2}{M}\right)\right).
 \tag{4}
$$
For integer sides at most $M$ this is the box case of [Shparlinski, *Modular Hyperbolas*, formula (10)](https://arxiv.org/pdf/1103.2879#page=14), from the Weil bound for Kloosterman sums. To extend it, split each side into complete blocks of length $M$ and one remainder. A complete block paired with a remainder of length $b$ contributes $b\varphi(M)/M+O(\tau(M))$ by counting units. Two complete blocks give exactly $\varphi(M)$. Apply the cited bound to the two remainders, using $\tau(M)=M^{o(1)}$. Replacing integer parts by real endpoints costs $O((B_1+B_2)/M)$. The formula also holds directly for $M=1$.

Expand each event $r\mid uvw$ for $r\mid d$. If $r\mid A$ only $r\mid w$ can occur. If $r\mid A+1$, then $r\mid w$ is equivalent to $r\mid uv$, so keep just the latter. At every other prime the two events $r\mid w$ and $r\mid uv$ are disjoint. In the cases using $r\mid uv$, write its indicator as the indicator of $r\mid u$ plus that of $r\mid v$ minus that of both. Each term after expansion thus has the form
$$
 d_1\mid u,\qquad d_2\mid v,\qquad d_3\mid w
$$
with $d_i\mid d$, $(d_1d_2,Ad_3)=1$, $(d_3,A+1)=1$. The integers $d_1,d_2$ may share factors. Substitute $u=d_1x$, $v=d_2y$ to obtain
$$
 xy\equiv -(A+1)(d_1d_2)^{-1}\pmod {Ad_3}.
$$
The class is reduced, even if $d_3$ shares factors with $A$. Formula (4) gives the main term
$$
 \frac{\mathcal M}{d_1d_2}\,
       \frac{\varphi(Ad_3)}{\varphi(A)d_3^2}.
$$
Thus $r\mid w$ contributes $1/r$ for $r\mid A$ and $(r-1)/r^2$ otherwise when used. Combining with $2/r-1/r^2$ from $r\mid uv$ gives exactly $g(r)$. The number of terms is at most $4^{\omega(d)}=X^{o(1)}$. Each error in (4) has $M\le Ad$, $M\ge A$ and $B_i\le U_i\ll\sqrt{ATC}$. This proves (3).

### The upper sieve

Sieve out prime factors of $uvw$ through $z=R^{1/32}$, which retains all desired triples. We have $1/r\le g(r)\le3/r$ and $g(r)<1$, including $r=2$ since $2\mid A(A+1)$. For clarity the quadratic form argument is included. All divisors below are squarefree with prime factors at most $z$. Extend $h(r)=g(r)/(1-g(r))$ multiplicatively and set
$$
 G=\sum_{j\le R}h(j),\qquad
 \lambda_e=\frac{\mu(e)}{Gg(e)}\sum_{\substack{j\le R\\ e\mid j}}h(j)
 \quad(e\le R).
$$
Then $\lambda_1=1$ and $|\lambda_e|\le e$. The survivor count is at most $\sum_{e,f\le R}\lambda_e\lambda_f S_{[e,f]}$ by expanding the square of the divisor sum. Its main term is $\mathcal M/G$. Indeed use $g([e,f])=g(e)g(f)\sum_{j\mid(e,f)}1/h(j)$ and $\sum_{j\mid e,\ e\le R}g(e)\lambda_e=\mu(j)h(j)/G$ for $j\le R$, the latter by interchanging sums. Its error by (3) is
$$
 \ll R^4 X^{o(1)}\left(R\sqrt A+\sqrt{TC/A}\right)
   =o(T/\log^3 X).
$$
Here $\sqrt A/T\le \sqrt{Xa}/(X/a)\le X^{-3\epsilon/2}$ and $\sqrt{TC/A}/T\le X^{-1/4}$. This is where the threshold on the largest prime factor enters.

For a random divisor obtained by including each prime $r\le z$ independently with probability $g(r)$, the expected logarithm is at most $3\sum_{r\le z}(\log r)/r\le 6\log z<(\log R)/2$. The elementary inequality follows from the exponents in $\lfloor z\rfloor!$. Thus $G\prod_{r\le z}(1-g(r))\ge1/2$ by Markov's inequality. Comparing local factors with $(1-1/r)^3$ gives
$$
 \frac{\mathcal M}{G}
 \ll \frac{T}{H(A)}\,\frac{H(A)^2 H(A+1)}{(\log z)^3}
 \ll_\epsilon \frac{T H(A(A+1))}{(\log X)^3}.
$$
In fact the normalized factor away from $A(A+1)$ is $(1-2/r)/(1-1/r)^2\le1$. The loss at $r\mid A$ is $(1-1/r)^{-2}$, and at $r\mid A+1$ it is $(1-1/r)^{-1}$. Summing over the boxes proves (2).

## Summing and consequences

Use the [earlier averaged singular-factor estimate (7)](https://github.com/PythonProgrammer77/open-math-agents/blob/c7b940b8ed129f9e7205ba983e772a122bdc1dc0/research/oeis-a233542/analysis/density.md) at $y=X$. Since $1/a\le a^{-1+1/\log X}$ and the normalizing mass is $O(\log X)$, it gives
$$
 \sum_{k\le K}\sum_{a\le X^{1/3-\epsilon}}
          \frac{H(A(A+1))}{a}\ll K\log X\log_3 X.
$$
Multiplying by $X\log C/\log^3 X$ proves (1).

For the family $K\le k\le 2K$, $a\le Z$ in [the almost-prime argument](almost.md), one can use the same averaging estimate at $y=2K$ with ambient parameter $4K^2$ and index bound $2K$. This gives
$$
 \sum_{K\le k\le 2K}\sum_{a\le Z}\frac{H(A(A+1))}{a}
 \ll K\log Z\log_3 K
$$
since $\log Z\asymp\log K$ in each row. All these families satisfy $p>X^{2/3+\epsilon}$ with $\epsilon=1/10$. Their total number of pairs with $F=PQ$ and $Q<CP$ is consequently $O(XM\log C/\log X)$ in the notation of that argument. For $C=X^\gamma$ with a sufficiently small fixed $\gamma>0$, this is less than half the first moment lower bound. The second moment upper bound persists after deleting these pairs. Thus **both rows with at most two prime factors** can require additionally that the output is prime or has two prime factors $P\le Q$ with $Q/P\ge X^\gamma$. The remaining products with very different factor sizes still obstruct a prime conclusion.
