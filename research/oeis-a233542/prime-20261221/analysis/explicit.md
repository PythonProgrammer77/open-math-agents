# An explicit upper bound for the R3 square count

Put $M=\lfloor\sqrt{n-1}\rfloor$, $L=\lfloor\log_2 n\rfloor$,
$G=\lfloor\log_2 L\rfloor$. Other logarithms are natural. Write

$$
 T=\log M,\qquad U=\log T,\qquad
 m=n-k^2,\quad W=k\varphi(k),\quad F=W\varphi(m)-1
 \quad(1\le k\le M).
$$

For $3\le j\le G$ let $C_j$ count indices $k$ for which
$F+h^2=t^2$ for some integers $0\le h<j$ and $t\ge h+2$.
Every occurrence of a repeated value of $F$ counts separately.

**Theorem.** If $T\ge10^{18}$, then simultaneously for all these $j$,

$$
 C_j\le \frac{4 Mj}{5LG},\qquad
 C_j\le \left\lfloor\frac{Mj}{LG}\right\rfloor .
$$

In particular this holds for every integer $n\ge 2^{4\cdot10^{18}}$,
since then $M\ge 2^{2\cdot10^{18}}-1$. This is a sufficient threshold.
The bound leaves a large finite gap above the tested interval.
The proof uses only elementary estimates and quadratic reciprocity.
No zero-free region or theorem on primes in arithmetic progressions is needed.

## Preliminary bounds

All sums or products over $p$ in this section are over primes.
For $x\ge1$,

$$
 \theta(x)=\sum_{p\le x}\log p\le 3x,\qquad
 \sum_{p\le x}\frac{\log p}p\le\log x+3,\qquad
 \sum_{p\le x}\frac{\log p}{p-1}\le\log x+5. \tag{1}
$$

The product of primes in $(a,2a]$ divides $\binom{2a}a\le 4^a$ for
positive integers $a$. Summing over powers of two up to the next
power above $x$ gives $\theta(x)\le 4x\log2$. For the second bound
use $\sum_{p\le x}\lfloor x/p\rfloor\log p\le\log(\lfloor x\rfloor!)$.
For the third, $\log i\le\sum_{b<i}1/b$ gives
$\sum_{i\ge2}(\log i)/(i(i-1))\le\sum_{b\ge1}1/b^2<2$.

For $\delta>0$ and any set $\mathcal P$ of primes, differentiation
of the logarithm of a finite Euler product and (1) give

$$
 \prod_{p\le x,\ p\in\mathcal P}(1-1/p)^{-1}
 \le e^{\delta(\log x+5)}
     \prod_{p\in\mathcal P}(1-p^{-1-\delta})^{-1}. \tag{2}
$$

We use $1/\delta\le\zeta(1+\delta)\le1+1/\delta$, by integral comparison.
Taking $\delta=1/\log x$ in (2) gives
$\sum_{p\le x}1/p\le\log\log x+2$ for $\log x\ge10$.
Throughout the proof $T\ge10^{18}$ and $U\ge18\log 10>41$.
Since $n\le(M+1)^2$, we have
$L\le3T$, $G\le(U+\log3)/\log 2\le1.5U$.

## The exceptional shift $h=1$

We prove the more precise bound

$$
 \#\{k\le M:\ W\varphi(m)\text{ is a square}\}\le M/T^2. \tag{3}
$$

Let $y=T^5$, $E=T^{3/5}$, $z=e^E$, and let $v$ be the largest
positive integer with $v^2\mid W$. We first bound the exceptional
indices needed to ensure $v\le z^{1/20}$.

If $\ell^2\mid W$ for a prime $\ell>y$, one of four events occurs.
Either $\ell^2\mid k$, or a prime $p\mid k$ is $1\bmod\ell^2$,
or $\ell\mid k$ and a second prime divisor is $1\bmod\ell$,
or two distinct prime divisors are $1\bmod\ell$. This follows from
$W=\prod_{p^a\parallel k} p^{2a-1}(p-1)$.
Counting multiples, using
$\sum_{1<i\le M,\ i\equiv1\bmod d}1/i\le(1+T)/d$, bounds their union by

$$
 M(T+2)^2\sum_{\ell>y}\ell^{-2}\le4M/T^3.
$$

Next discard $\Omega(k)>40U$, with $\Omega$ counting prime factors
with multiplicity. These cost at most
$$
 M(3/2)^{-40U}\prod_{p\le M}(1-3/(2p))^{-1}
 \le M\exp(-40U\log(3/2)+6(U+2))\le M/T^8,
$$
since $-\log(1-3/(2p))\le6/p$.

For $a\ge1$, write $a_y$ for its part supported on primes at most $y$.
Discard any $k$ divisible by a prime $p$ with $(p-1)_y>\exp(40U^2)$.
Use $\delta=1/\log y$. The count is bounded by

$$
 M(1+T)\sum_{\substack{d_y=d\\d>\exp(40U^2)}}1/d
 \le M(1+T)e^{-8U}\prod_{p\le y}(1-p^{-1+\delta})^{-1}
 \le 2M/T^5 .
$$

Indeed $d\mid p-1$ costs at most $(1+T)/d$ in reciprocal mass,
even when summing over all integers $p>1$. For $p\le y$,
$p^{-1+\delta}\le\min(0.51,e/p)$. Hence the logarithm of this
product is at most $6(\log(5U)+2)\le 2U$.

For every remaining $k$, $v^2\mid W_y$ and

$$
 2\log v\le\log W_y\le40U(10U+40U^2)\le E/10.
$$

The last inequality holds at $U=41$ and its right side grows faster
than the cubic for $U\ge41$.

### Freezing the small prime divisors

Set $d=\prod_{p\le z,\ p\mid km}p$. If $d>M^{1/5}$, it has a divisor
$b$ in $(M^{1/5},M^{1/5}z]$ by multiplying one prime at a time.
Since $E\le T/10$, $b\le M$. There are at most $3^{\omega(b)}$ roots
of $k(n-k^2)\equiv0\bmod b$ by the degree bound over each prime
and the Chinese remainder theorem. Thus, with $\lambda=1/E$, the count
of discarded indices is at most

$$
 2M e^{-T/(5E)}\prod_{p\le z}(1+3p^{\lambda-1})
 \le 2M\exp(-T^{2/5}/5+3e(\log E+2))\le M/T^4 .
$$

Also discard $k<M/z^{1/20}$ at cost at most $M/T^4$.
These comparisons follow from $T^{2/5}\ge1000U$ and $E\ge1000U$,
both valid at $U=41$ and increasing relative to $U$ thereafter.

Now suppose $W\varphi(m)$ is a square. Write $W=a v^2$ with $a$
squarefree. Then $\varphi(m)=a s^2$ for an integer $s\ge1$.
For every positive integer $u$, ordering its distinct prime factors
from smallest to largest gives $u/\varphi(u)\le1+\log u/\log2$
by bounding the $i$th prime from below by $i+1$ and telescoping.
It follows that

$$
 s=v\sqrt{\varphi(m)/W}
 \le v\sqrt{2T}\,(M+1)/k\le z^{3/20}.
$$

For fixed $d$ and one root class modulo $d$, among indices producing
exactly this $d$ the primes up to $z$ dividing $k$ and $m$ are fixed.
Write $C$ for the ratio of the two corresponding truncated products
$\prod(1-1/p)$, with the $k$ product in the numerator.
There are at most $5T$ primes dividing $km$, so each omitted product
lies between $1-5T/z$ and $1$. Thus
$$
 \frac n{k^2}=1+(s/v)^2 C(1+\eta),\qquad |\eta|\le10T/z.
$$
Consequently $k$ differs from $\sqrt{n/(1+(s/v)^2 C)}$ by at most
$10MT/z$, since $|\sqrt{1+w}-1|\le |w|$ for $w\ge-1$.

There are at most $z^{1/5}$ pairs $(s,v)$. Each gives at most
$20MT/(zd)+1$ indices per root class. As $3^{\omega(d)}$ is at most
the number of ordered factorizations of $d$ into three positive factors,
$\sum_{d\le M^{1/5}}3^{\omega(d)}/d\le(1+T)^3$. The remaining count
is at most
$$
 z^{1/5}(20MT/z+M^{1/5})(1+T)^3\le M/T^4 .
$$
Here $E\ge1000U$ and $E\le T/10$ again suffice.
Adding all six bounds, namely $4M/T^3$, $M/T^8$, $2M/T^5$ and three
terms $M/T^4$, proves (3).

## A uniform count for each odd shift $3\le h<G$

Put $D=h^2-1$, $C=\log(8D)$, so
$4<C\le\log(32U^2)$. Define $\chi(a)$ to be zero when $(a,2D)>1$
and the Jacobi symbol $(D/a)$ otherwise. Quadratic reciprocity makes
this a real character modulo $8D$. It is nonprincipal since
$(h-1)^2<D<h^2$. Indeed if an odd prime occurs to odd order in $D$,
choose $a\equiv1\bmod8$ which is a nonresidue at one such prime and
$1$ at all the other odd prime divisors of $D$. If none occurs,
choose $a\equiv5\bmod8$ and $1$ at every odd prime divisor.
These choices give character $-1$.

Call primes with $\chi(r)=-1$ inert. If $F+h^2=t^2$, then
$t^2=W\varphi(m)+D$. No inert prime may divide $W$. Thus every
prime $\ell\mid k$ belongs to the set
$$
 \mathcal P=\{\ell\text{ prime}:\ \chi(\ell)\ne-1,\quad
      \ell\not\equiv1\bmod r\text{ at every inert prime }r\},
$$
since $\ell-1\mid\varphi(k)$. Write $\mathcal B$ for the positive
integers supported on $\mathcal P$, including $1$.

### An Euler product for the inert primes

For $\sigma=1+\delta>1$ set
$Z(\sigma)=\prod_{\chi(r)=-1}(1-r^{-\sigma})^{-1}$.
The real Euler product gives $L(\sigma,\chi)>0$. Up to the period $8D$
the absolute sum is at most $1+\tfrac12\log(8D)$ by using odd integers.
Above it, periodic cancellation and partial summation give at most
$1/2$ since each partial period has at most $4D$ odd terms.
Thus $L(\sigma,\chi)\le C$. The product over primes dividing $2D$
of $(1-1/p)^{-1}$ is at most $1+\log(2D)/\log2\le1.5C$.
By comparing local factors in $\zeta(\sigma)/L(\sigma,\chi)$ we obtain
$$
 Z(\sigma)\ge \frac{\sqrt{\zeta(\sigma)}}{\sqrt{1.5}\,C}.
 \tag{4}
$$
At an inert prime, $(1+r^{-\sigma})/(1-r^{-\sigma})
\le(1-r^{-\sigma})^{-2}$.

We also have
$$
 \frac{-Z'(\sigma)}{Z(\sigma)}
 \le\sum_{p}\frac{\log p}{p-1}p^{-\delta}
 \le 1/\delta+5 . \tag{5}
$$
Indeed $p^{1+\delta}-1\ge(p-1)p^\delta$ and integrating the
last bound of (1) against $\delta x^{-1-\delta}\,dx$ on $[1,\infty)$
gives the second inequality.

### A numerical sieve estimate

For every $x>1$ we claim
$$
 \pi_{\mathcal P}(x)\le \frac{16 Cx}{(\log x)^{3/2}}. \tag{6}
$$
When $\log x\le50$ use $\pi(x)\le\sqrt x+2\theta(x)/\log x\le7x/\log x$.
For $50<\log x\le200$ use
$\pi(x)\le x^{4/5}+5\theta(x)/(4\log x)\le4x/\log x$.
Both imply (6) since $C>4$.

For $\log x>200$ put $R=x^{2/5}$. At each prime $r\le R$ exclude
zero modulo $r$ and additionally the class $1$ if $r$ is inert.
Write $E_r$ for these classes and $t_r$ for their number. Every prime
in $\mathcal P$ exceeding $R$ survives. Define
$$
 Y_r(a)=\frac{t_r-r\mathbf1_{a\bmod r\in E_r}}{r-t_r},
 \qquad g(r)=\frac{t_r}{r-t_r}.
$$
For squarefree $d$ put $Y_d=\prod_{r\mid d}Y_r$,
$g(d)=\prod_{r\mid d}g(r)$ and $G_0=\sum_{d\le R}g(d)$,
where sums over $d,e$ are restricted to squarefree integers.
Each survivor contributes $G_0^2$ to
$\sum_{a\le x}(\sum_{d\le R}Y_d(a))^2$.
The mean of $Y_r$ over a full period is zero and its mean square is
$g(r)$. By the Chinese remainder theorem the mean of $Y_dY_e$
is zero unless $d=e$, in which case it is $g(d)$.

For an explicit incomplete-period error, expand each local factor of
$Y_dY_e$ as a constant plus a multiple of the forbidden-set indicator.
At primes dividing just one of $d,e$, the sum of absolute coefficients
with the indicator coefficient weighted by $t_r$ is
$g(r)+rt_r/(r-t_r)$. At primes dividing both, this sum is
$g(r)^2+t_r|1-g(r)^2|$. Both are at most 4 except at $r=3$,
where they are at most 10. Here $r=2$ is never inert.
A simultaneous selection of indicators counts residue classes with
error at most one per class compared with $x$ times their density.
Therefore the error for each pair is at most
$10\cdot4^{\omega(d)+\omega(e)}$. Bounding $4^{\omega(d)}$ by
the number of ordered four-factor decompositions gives
$$
 \sum_{a\le x}\Big(\sum_{d\le R}Y_d(a)\Big)^2
 \le xG_0+10R^2(1+\log R)^6 \le xG_0+0.001x .
$$
The error ratio is at most $10e^{-u/5}(1+2u/5)^6$ at $u=\log x$,
decreasing for $u\ge200$.

To lower-bound $G_0$, call $b$ inert-supported when all its prime
factors are inert. Group pairs of positive integers $a,b$ by
$d=\operatorname{rad}(ab)$, the product of their distinct prime factors.
At an inert prime, the local weight of a positive combined exponent
in $1/(ab)$ totals $(1-1/r)^{-2}-1\le2/(r-2)=g(r)$.
At any other prime it totals $1/(r-1)=g(r)$. Consequently
$$
 G_0\ge \sum_{\substack{ab\le R\\b\ \mathrm{inert\text{-}supported}}}
             \frac1{ab}
 \ge \sum_{b\ \mathrm{inert\text{-}supported}}
             \frac{\log(R/b)}{b^{1+\delta}} .
$$
In the second inequality use the harmonic sum through $R/b$
and extend by nonpositive terms. With $\delta=3/\log R$, (4) and (5)
give
$$
 G_0\ge Z(1+\delta)(\tfrac23\log R-5)
     \ge\frac{(\log R)^{3/2}}{4 C}
$$
since $\log R\ge80$. Thus
$\pi_{\mathcal P}(x)\le R+1.001x/G_0$, which implies (6) because
$4.004/(2/5)^{3/2}<15.83$ and $x^{-3/5}(\log x)^{3/2}<0.01$.

### Counting integers with these prime factors

We claim
$$
 H=\sum_{b\in\mathcal B}1/b\le288 C^2. \tag{7}
$$
Choose $\log V=(32 C)^2$ and $\delta=1/(2\log V)$.
Since $\mathcal P$ excludes all inert primes, (2) and (4) imply
$$
 \prod_{\ell\le V,\ \ell\in\mathcal P}(1-1/\ell)^{-1}
 \le e^{\delta(\log V+5)}
          \frac{\zeta(1+\delta)}{Z(1+\delta)}
 \le 3 C\sqrt{\log V}.
$$
For the last step use $\log V>16000$ and
$\zeta(1+\delta)\le1+2\log V$. Above $V$, (6) and partial
summation give $\sum_{\ell>V,\ \ell\in\mathcal P}1/\ell
\le32 C/\sqrt{\log V}=1$. The logarithm of the remaining product
is at most $1+1/(V-1)<\log3$, proving (7).

Let $\lambda(a)=\log\ell$ when $a=\ell^i$ for a prime
$\ell\in\mathcal P$ and $i\ge1$, and zero otherwise.
Then $\psi(y)=\sum_{a\le y}\lambda(a)$ satisfies
$$
 \psi(y)\le4y,\qquad \psi(y)\le17 C y/\sqrt{\log y}\quad (y>1).
$$
Indeed the powers with exponent at least two contribute at most
$\sqrt y\log y$. Use (1) and (6), and
$(\log y)^{3/2}/\sqrt y\le(3/e)^{3/2}<2$.
For $y\ge2$, partial summation gives
$\sum_{a\le y}\lambda(a)/a\le4+34 C\sqrt{\log y}
\le36 C\sqrt{\log y}$.
Consequently
$$
 \sum_{ab\le y}\lambda(a)\lambda(b)
 \le 2\sum_{a\le\sqrt y}\lambda(a)\psi(y/a)
 \le1224 C^2 y .
$$
For $y<4$ the left side vanishes. Otherwise use the last reciprocal
sum at $\sqrt y$ and $\log(y/a)\ge\log(\sqrt y)$.

For $k\in\mathcal B$, expand one factor of $(\log k)^2$ as
$\sum_{a\mid k}\lambda(a)$ and the other as $\log a+\log(k/a)$.
Expanding the second term once more gives exactly
$$
 \sum_{k\in\mathcal B,\ k\le M}(\log k)^2
 =\sum_{d\in\mathcal B,\ d\le M}
 \left(\sum_{a\le M/d}\lambda(a)\log a+
             \sum_{ab\le M/d}\lambda(a)\lambda(b)\right)
 \le HM(17 C\sqrt T+1224 C^2).
$$
Here $1224 C\le\sqrt T$ since $C\le\log(32U^2)$ and $U\ge41$.
Splitting at $k=M^{0.95}$ and using (7), we conclude
$$
 \#\{k\in\mathcal B:k\le M\}
 \le M^{0.95}+\frac{18\cdot288 C^3M}{0.95^2 T^{3/2}}
 \le \frac{6000 C^3M}{T^{3/2}}. \tag{8}
$$

## Combining the shifts

For $k\ge2$ and $m\ge3$ we have $F\equiv3\bmod4$, excluding even
$h$. At most two indices are outside this range, because two
distinct positive squares cannot differ by one. Use (3) for $h=1$
and (8) for the at most $j/2$ remaining odd shifts. This gives
$$
 C_j\le 2+\frac M{T^2}
       +\frac{3000 Mj\,\log^3(32U^2)}{T^{3/2}} .
$$
Relative to $Mj/(LG)$ the last term is at most
$13500\,U\,\log^3(32U^2)e^{-U/2}$. This function decreases for
$U\ge41$, by logarithmic differentiation. At $T=10^{18}$, we have
$U<42$, $\log(32U^2)<11$, so the ratio is less than
$13500\cdot42\cdot11^3/10^9<0.76$.
The first two terms together contribute at most $3U/T<0.01$
in the same scale. This proves both assertions of the theorem.

## Comparing levels at the same threshold

Let $S_j$ count $F\ge2$ with $F<p(p+2j)$, where $p$ is its least
prime factor, and let $b_j=\lfloor Mj/(LG)\rfloor$. At the same
threshold $T\ge10^{18}$, for every $4\le j\le G$,

$$
 \max(S_j-S_3,C_j-C_3)< b_j-b_3.
$$

Both differences separately count subsets of the indices having some
representation $F+h^2=t^2$ with $3\le h<j$. For $S_j-S_3$ use that
all primes survive at level three, and a newly admitted composite
has odd factors $p\le F/p$ and $h=(F/p-p)/2$ in this range.
The subsets can be different.

There are at most $(j-2)/2$ odd shifts in this range. Thus for $j\ge7$
the contribution of odd shifts, divided by $(j-3)M/(LG)$, is at most
$0.76(j-2)/(j-3)\le0.95$ by the preceding estimate.
For $4\le j\le6$, each odd shift is at most 5 so
$C=\log(8(h^2-1))\le\log192<6$ in (8).
There are at most $j-3$ shifts. Their contribution in the same scale
is at most
$27000\cdot 6^3 U e^{-U/2}<0.25$.
The even shifts together cost at most two indices. Since $M/(LG)>100$,
the two indices and the loss of at most one from taking floors fit
inside the remaining margin. This proves the comparison.
In particular, finding any allowed level with $S_j>b_j$ is equivalent
to $S_3>b_3$ throughout this explicit range.
