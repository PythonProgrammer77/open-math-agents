# Proper powers on the proposed large-prime family

Write $M=\lfloor\sqrt{n-1}\rfloor$, $1\le k\le M$, $m=n-k^2$ and $F=\varphi(k^2)\varphi(m)-1$. In particular $M^2<n\le (M+1)^2$,
$$
 F+1=k\varphi(k)\varphi(m)\le k^2(n-k^2)\le n^2/4\le (M+1)^4/4.
$$
Here a proper power has base and exponent at least two. All powers and exceptional sets below refer to indices, counting an index at most once.

## Density

For fixed $1/2\le\beta<1$, count $k=pt\le M$ with $p>M^\beta$ prime, $p\equiv5\bmod12$. The prime is unique since two such primes have product $>M$. Even $p^2$ is too large, so $1\le t<p$. The prime number theorem for the fixed progression, followed by partial summation, gives
$$
 \sum_{M^\beta<p\le M,\ p\equiv5(12)} \left\lfloor M/p\right\rfloor
 =\frac{M}{4}\log(1/\beta)+o(M).
$$
Indeed the rounding costs $O(M/\log M)$, and integrating $1/(4u\log u)$ gives the stated reciprocal mass with $o(1)$ error. This use is covered by [the prime number theorem in progressions](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/). At $\beta=3/4$ this proves the proposed constant. In an interval $aM<k\le bM$ for fixed $0\le a<b\le1$ the same formula holds with a multiplier $b-a$ by subtracting floors.

## Even exponents and cubes

We have
$$
 F+1=p(p-1)t\varphi(t)\varphi(m).
$$
In particular $F\ge3$ and $F\equiv3\bmod4$ even for $m=1,2$, so squares and all even exponents are impossible. If $F=x^3$, the only cube root of $-1$ modulo $p$ is $-1$, since $p\equiv2\bmod3$ and $(3,p-1)=1$. Write $x+1=ap$, $a\ge1$. Then
$$
 p-1\mid (a-1)^3+1=a(a^2-3a+3),\qquad 1\le a\ll M^{4/3-\beta}.
$$
The right side of the divisibility is positive, including $a=1$. For each $a$, its divisors determine at most $M^{o(1)}$ choices of $p$ by the divisor bound. The proposed estimate using $M^{1-\beta}$ choices for $t$ gives $O_\epsilon(M^{5/6+\epsilon})$ at $\beta=3/4$. In fact after $a,p$ are fixed one has
$$
 k\mid (ap-1)^3+1.
$$
Thus **the number of possible indices is at most $M^{4/3-\beta+o(1)}$**, giving $7/12$ in place of $5/6$. All enumerated integers have size $M^{O(1)}$, so the divisor bound is uniform. For example for every fixed $\epsilon>0$ the inequality $j+1\le\ell^{\epsilon j}$ holds for $j\ge1$ at all sufficiently large primes $\ell$, with bounded multiplicative losses at the remaining primes.

## Higher exponents and a finite statement

Take $B=(M+1)^4$. If $F=x^e$ with $e\ge5$, then $2\le x\le B^{1/e}$, $e\le\lfloor\log_2 B\rfloor$ and $k\mid x^e+1$. The union has size at most $M^{4/5+o(1)}$ even when all exponents and multiple representations are included. This bound works without a condition on $p$.

For a finite uniform version let $P=\lfloor M^\beta\rfloor$ and choose integers $A,H,D$ with
$$
 B<((A+1)(P+1)-1)^3,\qquad B<(H+1)^5,\qquad
 D\ge\max_{0\le v\le B}\tau(v+1).
$$
We can take $A=\lceil (B^{1/3}+1)/(P+1)\rceil$ and $H=\lfloor B^{1/5}\rfloor$. There is a single set $E$ of cardinality at most
$$
 AD^2+H\lfloor\log_2 B\rfloor D
$$
such that for every $k,m>0$ with $F\le B$ and $k$ having the specified prime $p>P$, membership outside $E$ excludes every proper power. It suffices to enumerate $1\le a\le A$, divisors $p-1$ of $(a-1)^3+1$, then divisors of $(ap-1)^3+1$, truncating at the value bound. For the other branch take $x\le H$, $e\le\lfloor\log_2 B\rfloor$ with $x^e\le B$, then divisors of $x^e+1$. The finite theorem is [uniform_clean](../lean/Cover233.lean). The [positive von Mangoldt sum criterion](../lean/Clean233.lean) holds exactly outside this cover. Neither enumeration depends on $n$.

For a common set throughout $X<n\le2X$, use $R=\sqrt X$, $k\in[R/3,R/2]$, $p>(2R)^\beta$, $B=(\lceil2R\rceil+1)^4$. Then $k^2<n$, $m\ge3$ for large $R$, and $p>M^\beta$ throughout. The constant factor in the prime cutoff changes the reciprocal mass by $o(1)$. The same power savings hold with $R$ in place of $M$.

## Tradeoffs with density

* At $\beta=8/15$ the two error exponents are equal to $4/5$. Down to $\beta=1/2$ the overall exponent is at most $5/6$ and uniqueness still holds. For $m\ge3$ the even-exponent obstruction holds for all $k\ge2$ by evenness of both totients. Thus we can use $p\equiv2\bmod3$, doubling the proportion to $\frac12\log(1/\beta)$ apart from negligible endpoints. Removing $k=M$ covers $m\le2$ for all sufficiently large $M$.
* Restricting $p\not\equiv1\bmod5$ costs a factor $3/4$ in density and replaces the exponent $4/5$ by $\max(4/5-\beta,4/7)$. Use the same argument for the fifth power, with $p-1\mid(a-1)^5+1$ and $a\ll M^{4/5-\beta}$, then start enumeration at seven. At $\beta=3/4$ the overall exponent is now $7/12$. The [two-prime construction](protected.md) instead gives a positive proportion satisfying deterministic congruence and size tests with **no deletion for powers**.
* For a larger set with a power saving one can combine the previous divisor argument with this one. Take $8/9\le b<1$ fixed. For $M^{4/9}\le k\le M$ with all prime factors $\le M^b$, either one factor is at least $M^{4/9}$ or successive multiplication up to this threshold gives a divisor $d\in[M^{4/9},M^{8/9}]$. Thus in either case one can use some $M^{4/9}\le d\le M^b$. Since $d\varphi(d)\mid F+1$, the number of cube possibilities is
$$
 \ll M^{o(1)}\sum_{M^{4/9}\le d\le M^b}(1+M^{4/3}/d^2)
 \le M^{b+o(1)} .
$$
Here the congruence has at most $3^{\omega(d\varphi(d))}$ roots, $d/\varphi(d)\le\tau(d)$, and each possible cube allows at most $\tau(x^3+1)$ indices. Of the remaining indices retain those with $p>M^b$, $p\equiv2\bmod3$ using the new cube bound. Removing $k<M^{4/9}$ and $k=M$ as well leaves a starting density $1-\frac12\log(1/b)$ with $M^{b+o(1)}$ possible further deletions. At $b=8/9$ this exceeds $94\%$. It can be made arbitrarily close to one with a smaller power saving.
* The [earlier power argument](https://github.com/PythonProgrammer77/open-math-agents/blob/24064461ece32443c638441f8ddd89ec3499b927/research/oeis-a233542/resume-20261221/analysis/phase4.md) covers **all** indices with error $O(M\log\log M/\log M)$ and improves this under a small-primorial restriction. Its high-power enumeration already works here. The new savings concern the exceptional large-prime cube case, the density tradeoff and the deterministic family. A single fixed power saving on the full interval has not been proved here.
