# Totient structure and a sieve for prime inputs

Write $n=k^2+m$, $k,m\ge1$, and
$$
 W=\varphi(k^2)\varphi(m)=k\varphi(k)\varphi(m),\qquad F=W-1.
$$
This note records exact congruences, two verified counterexamples to automatic compression into a single totient, and a counting bound for prime inputs. All claims concern [A233542](https://oeis.org/A233542).

## Valuations and characters

For each prime $r$, let $\alpha_r=v_r(k)$ and $\beta_r=v_r(m)$. Euler's product gives
$$
 v_r(W)=\max(2\alpha_r-1,0)+\max(\beta_r-1,0)
       +\sum_{p\mid k}v_r(p-1)+\sum_{p\mid m}v_r(p-1).
$$
Here both sums are over primes and a prime common to both inputs contributes twice. For $e=v_r(W)$ this forces $F\equiv-1\bmod r^e$ and $F\not\equiv-1\bmod r^{e+1}$. The congruences hold simultaneously with modulus $W$ by the Chinese remainder theorem. In particular each prime $p\mid km$ forces $p-1\mid W$. Each $p\mid k$ or $p^2\mid m$ also forces $p\mid W$.

If $F=P Q$ with primes $P,Q$ then $(P,W)=(Q,W)=1$, so
$$
 Q\equiv-P^{-1}\pmod {k\varphi(k)},\qquad
 Q\equiv-P^{-1}\pmod{\varphi(m)}.
$$
The first congruence is void for $k=1$ and the second is void for $m=1,2$. More precisely, given $r^e\parallel W$ with $e\ge1$, exactly one of the $r$ lifts of $-P^{-1}\bmod r^e$ to modulus $r^{e+1}$ is forbidden by the exact valuation. With $P$ fixed, these inverse conditions combine using **least common multiples**. Treating conditions modulo divisors of $k\varphi(k)$ as independent can overestimate their strength.

Suppose $F=q$ is prime and $4\mid W$, as holds whenever $k\ge2,m\ge3$. Then $q\equiv3\bmod4$. For every odd prime $r\mid W$, [quadratic reciprocity](https://mathworld.wolfram.com/QuadraticReciprocityTheorem.html) gives
$$
 \left(\frac rq\right)=(-1)^{(r-1)/2}\left(\frac{-1}r\right)=1.
$$
Thus each odd divisor of $W$ has order dividing $(q-1)/2$, which is odd and coprime to $W$. If $8\mid W$, the supplementary law for 2 extends this to every divisor of $W$. If $v_2(W)=2$, then $q\equiv3\bmod8$ and the character of $d\mid W$ is $(-1)^{v_2(d)}$. In particular all odd prime factors of $\varphi(m)$ obey the order restriction. An odd prime $p$ dividing $m$ just once may lie outside $W$. Writing $m=ap$, $A=k\varphi(k)\varphi(a)$, we then have $q\equiv-(A+1)\bmod p$, hence
$$
 \left(\frac pq\right)=\left(\frac{A+1}p\right).
$$
The formula allows zero when $p=q$. For example $k=2,m=p=3$ yields $q=3$. These character identities follow already from the congruences and primality. The sieve below uses genuinely distinct roots of three linear forms to obtain an extra logarithm for prime inputs.

## Compressing the product into one totient

Put $g=\operatorname{rad}(\gcd(k,m))$, the product of all primes dividing both numbers. Prime by prime,
$$
 W=\varphi(k^2m/g)\varphi(g).
$$
Indeed for a shared prime $p$ the two local factors multiply to $p^{2\alpha_p+\beta_p-2}(p-1)^2$. If every odd prime dividing $\varphi(g)$ divides $km$, we can absorb $\varphi(g)$ into the first argument. Set $u=k^2m/g$ and $v=\varphi(g)$. Every prime dividing $km$ divides $u$, so $\varphi(uv)=\varphi(u)v$ when all primes of $v$ divide $u$. When $u$ is odd and $v$ even, use $\varphi(2uv)=\varphi(u)v$ instead. This proves the following sufficient conditions.

* For a given $n$, if every prime $p\mid n$ with $p<\sqrt n$ is 2 or a Fermat prime, every decomposition yields a single totient. Indeed $g\mid n$ and $g\le k<\sqrt n$, so $v$ is a power of 2.
* This covers primes, powers of 2 or a Fermat prime, and numbers $n=sP$ with $P>\sqrt n$ prime and $s$ supported on 2 and Fermat primes.
* For a prime power $n=p^a$ with $p$ odd, decompositions with $p\nmid k$ are coprime. For $p\mid k$ the above criterion applies whenever every odd prime dividing $p-1$ divides $km$.

The first two conclusions concern compression alone. They give no primality assertion about $F$.

### Failure for a prime output and even for squarefree input

The following examples exhaust possible preimage primes. A prime $t$ dividing any putative $x$ with $\varphi(x)=W$ must satisfy $t-1\mid W$. Trial division certifies the displayed primes $F$ and the possible $t$.

| $n$ | $k$ | $m$ | prime $F$ | $W$ | possible $t$ |
|---|---|---|---|---|---|
| 552 | 23 | 23 | 11131 | $2^2\cdot11^2\cdot23$ | 2, 3, 5, 23, 47, 1013 |
| 1958 | 11 | 1837 | 182599 | $2^3\cdot5^2\cdot11\cdot83$ | 2, 3, 5, 11, 23, 41, 89, 101, 167 |

In the first row the two factors 11 require both 23 and 1013, since 11 itself is unavailable and only $23-1,1013-1$ contribute 11, once each. But these contribute at least three factors of 2.

In the second row $1958=2\cdot11\cdot89$ is squarefree. The factor 83 forces $167\parallel x$, leaving a totient factor $1100=2^2\cdot5^2\cdot11$. The 11 forces $11^2\mid x$ or $23\mid x$, since $89-1=88$ already exceeds the remaining 2-adic budget. Of the other possible primes with $t-1\mid1100$, only 5 or 101 can supply the remaining required factor of 5. Either costs two more factors of 2. This too is impossible.

[The verification script](non_totient.py) checks both examples by enumerating every possible prime power $t^e$ with $t^{e-1}(t-1)\mid W$ and multiplying the local options with distinct bases. Every preimage must occur in this finite enumeration.

## An upper bound for witnesses on prime inputs

Let $X$ be sufficiently large, $1\le K\le\sqrt X$ an integer and $L=\log\log X$. Then
$$
 \boxed{\quad
 \sum_{\substack{n\le X\\ n\ {\rm prime}}}
 \#\{1\le k\le K\mid k^2<n,\ F_n(k)\text{ prime}\}
 \ll \frac{XK\log L}{(\log X)^2}.
 \quad}
 \tag{1}
$$
In particular for almost all prime $n$ no $k\le o(\log n/\log_3 n)$ can work, in the sense that for each specified function in this range the exceptional primes have relative density zero. Here $\log_j$ is the $j$-fold iterated natural logarithm.

We adapt [the earlier density proof, sections 1–4](https://github.com/PythonProgrammer77/open-math-agents/blob/c7b940b8ed129f9e7205ba983e772a122bdc1dc0/research/oeis-a233542/analysis/density.md), using its estimates (2)–(6). Put $H(w)=w/\varphi(w)$. In bounding the left side it suffices to allow all $m\le X$ with $n=k^2+m$ prime. The $(\log X)^3$-smooth $m$ contribute $o(X/\log^3 X)$ per $k$ by estimate (3) there and Rankin's bound. Multiples of $p^2$ for some prime $p>(\log X)^3$ contribute $O(X/\log^3 X)$.

For the rest write $m=ap$ with $p$ the largest prime factor, $p\nmid a$, and group $\sqrt y<p\le y$ where $y=X^{1/u}$, $u=1,2,4,\ldots$, $y\ge(\log X)^3$. Then $a$ is $y$-smooth. Put $V=\min(y,X/a)$, omitting $V\le\sqrt y$. With $A=k\varphi(k)\varphi(a)$ all three forms
$$
 p,\quad ap+k^2,\quad Ap-A-1
$$
must be prime. Each exceeds $V^{1/320}$ on this range since the last is at least $p-2$. Modulo any prime $r$ the product has at least one root. It has at least two if $r\nmid ak$ and exactly three if furthermore
$$
 r\nmid W'=A(A+1)[a(A+1)+k^2A].
$$
Here $W'$ accounts for collisions and vanishing leading coefficients. As in the four-form bound (12) of [the almost-prime argument](almost.md), the elementary upper sieve bounds the count for fixed $k,a$ by
$$
 \ll\frac{V}{(\log y)^3}\, H(ak)^2 H(W').
 \tag{2}
$$
Indeed outside $akW'$ the normalized local factor is at most 1. At a prime dividing $ak$ the loss is at most $(1-1/r)^{-2}$, and away from $ak$ at most $(1-1/r)^{-1}$.

To average (2) take $s=1-1/\log y$ and choose $k$ uniformly through $K$ and independently $a$ from the law $a^{-s}/Z_y$ on all $y$-smooth positive integers, with $Z_y\ll\log y$ as in estimate (3) of the earlier proof. We claim
$$
 \mathbb E[{\bf1}_{a\le X}H(ak)^2H(W')]
      \ll \log L + \frac{L^4}{\log y}.
 \tag{3}
$$
First $\mathbb E H(ak)^2=O(1)$. Indeed $H(ak)\le H(a)H(k)$, and for $a$ expand over squarefree divisors using independent prime exponents and $\Pr(r\mid a)=r^{-s}\le e/r$ on $r\le y$. The resulting product is bounded by $\prod_r(1+O(r^{-2}))$. For $k$ use $\Pr(j\mid k)\le1/j$ in the same expansion.

Put $B_0=L^6$, $U=(\log X)^2$, and let $\mathcal G$ require some $t>U$ prime with $t\parallel a$. As in section 3 of the earlier proof, $\Pr(\mathcal G^c)\ll L/\log y$, and for $B_0<r\le U$,
$$
 \Pr(r\mid A(A+1),\mathcal G)\ll L/r.
$$
The same holds for $r\mid W'$. To see the extra case, $r\mid a$ has probability $O(1/r)$. Otherwise, outside $r\mid A$ write $a=bt$ with $t>U$ prime occurring once. Then $A=C(t-1)$ with $C=k\varphi(k)\varphi(b)$ and
$$
 a(A+1)+k^2A=bt(C(t-1)+1)+k^2C(t-1)
$$
is quadratic in $t$ with nonzero leading coefficient modulo $r$. For fixed $k,b$ there are at most two classes of $t$. Since $t>r$ and $t^{-s}\le e/t$, estimate (6) of the earlier argument bounds their weight by $O(L/r)$. Sum with weights $b^{-s}/Z_y$, allowing multiple choices of $t$.

For $a\le X$ the entire product $H(ak)^2H(W')\ll L^3$ pointwise by splitting prime divisors at $\log X$. Also
$$
 H(W')\le\prod_{r\le B_0}(1-1/r)^{-1}
       +H(W')\sum_{\substack{r\mid W'\\r>B_0}}1/r.
$$
The first term costs $O(\log L)$ after weighting by $H(ak)^2$. The event $\mathcal G^c$ costs $O(L^4/\log y)$ in the full expectation. On $\mathcal G$ the second term, with weight, costs
$$
 O\left(L^3\left(\frac{\log X}U+\sum_{r>B_0}\frac L{r^2}\right)\right)=O(1).
$$
This proves (3).

Finally $V\le X e^{1-u}a^{-s}$ since $\min(1,t)\le t^{1/\log y}$. Multiplying (2) by the counting factors and using (3) gives per group
$$
 \ll KX e^{-u}\left(\frac{u^2\log L}{(\log X)^2}
                  +\frac{u^3 L^4}{(\log X)^3}\right).
$$
Summing proves (1), and division by the prime count gives the stated typical lower bound on the least possible index.

## A strengthened necessary consequence

Suppose the conjecture holds for all sufficiently large prime inputs. For each fixed $\epsilon>0$ and all large $Y$ there must be at least
$$
 \exp\left[\left(\tfrac12-\epsilon\right)
                  \frac{\log Y\log_3 Y}{\log_2 Y}\right]
$$
distinct primes $q\le Y$ for which $q+1=\varphi(x)$ has a preimage of the form $x=k^2m$ with $(k,m)=1$, $k^2+m$ prime, and $k\gg \log Y/\log_3 Y$. In particular $k\varphi(k)\mid q+1$.

Indeed take $X=2\sqrt Y$ and choose a sufficiently small absolute constant $c>0$. By (1) and the prime number theorem, $\gg X/\log X$ primes $n\in(X/2,X]$ have no successful $k\le c\log X/\log_3 X$. For these $n$, the conjecture gives a larger $k$ and $q+1=\varphi(k^2m)\le n^2/4\le Y$. Apply the unconditional fiber bound (1) in [the earlier shifted-prime argument](https://github.com/PythonProgrammer77/open-math-agents/blob/c7b940b8ed129f9e7205ba983e772a122bdc1dc0/research/oeis-a233542/analysis/shifted.md) to these pairs exactly as there. The constant survives since $\log X\sim\tfrac12\log Y$.
