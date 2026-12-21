# A first moment for actual signed divisor coefficients

Let $X<n\le 2X$, $M=\sqrt X$, $L=\log\log M$, and set
$$
 F_n(k)=k\varphi(k)\varphi(n-k^2)-1,\qquad
 \Lambda_D(v)=\sum_{\substack{d\mid v\\d\le D}}\mu(d)\log(D/d).
$$
Let $\mathcal K$ be **any** fixed subset of $[M/4,M/2]$ of size $\gg M$, independent of $n$, including either $k=pt$ family in [the sixth-moment argument](graph.md). For
$$
 Z=\exp(\sqrt{\log X}),\qquad D=Z^{1/10}
$$
we have unconditionally
$$
 \boxed{\quad
 \frac1{X|\mathcal K|}\sum_{k\in\mathcal K}\sum_{X<n\le2X}
       \Lambda_D(F_n(k))= e^\gamma\log L+O(\log\log L).
 \quad}
 \tag{1}
$$
The implied constant can depend on the lower density of $\mathcal K$ in the interval. This uses the specified signed Möbius coefficients on the actual outputs. The cutoff is a growing subpower of $X$. Extending the sum through every divisor would replace $\Lambda_D$ by the von Mangoldt function and requires a further estimate. The result is averaged over $n$ and supplies no uniform positive lower bound for the signed sum.

## Divisor calculation for a fixed coefficient

For even $2\le V\le X^{10}$ we have, uniformly for each fixed $J>0$,
$$
 \sum_{\substack{d\le D\\(d,V)=1}}\frac{\mu(d)}{\varphi(d)}\log(D/d)
 =\mathfrak S(V)+O_J((\log X)^{-J}),\qquad
 \mathfrak S(V)=\frac{V}{\varphi(V)}
       \prod_{r\nmid V}\left(1-\frac1{(r-1)^2}\right).
 \tag{2}
$$
Here and below $r$ in prime products denotes a prime. First,
$$
 T(v)=\sum_{d\le v}\frac{\mu(d)}d\log(v/d)=1+O_A((\log v)^{-A})
 \quad(v\ge2)
$$
for each fixed $A>0$. By [the prime number theorem for Möbius sums, Exercise 66 at modulus 1](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/), partial summation gives logarithmic savings of arbitrary order in the tails of $\sum\mu(d)/d$ and $\sum\mu(d)\log d/d$. Their full sums are $0$ and $-1$ by taking limits at $s=1$ in $1/\zeta(s)$ and its derivative.

Write the coefficients $\mu(d){\bf1}_{(d,V)=1}/\varphi(d)$ as the Dirichlet convolution of $\mu(d)/d$ with a multiplicative sequence $c_V$. Dividing the local series gives
$$
 c_V(r^j)=
 \begin{cases}
  r^{-j}&r\mid V,\\
  -1/(r^j(r-1))&r\nmid V
 \end{cases}
 \qquad(j\ge1).
$$
Consequently $\sum_b c_V(b)=\mathfrak S(V)$. With $\delta=1/\log\log X$,
$$
 \sum_b |c_V(b)|b^\delta\ll(\log\log X)^{O(1)}.
$$
The primes outside $V$ give a bounded product. At primes of $V$ through $\log X$ use $r^\delta\le e$ and Mertens' theorem, keeping the finitely many smallest primes separately. There are $O(\log X)$ prime divisors larger than $\log X$, each contributing a factor $1+O(1/\log X)$. Apply the estimate for $T(D/b)$ up to $b=\sqrt D$ and the absolute tail bound $D^{-\delta/2}(\log\log X)^{O(1)}$ thereafter, using $T(v)\ll1$ for $v\ge1$. This proves (2).

## Splitting off the largest prime factor

Set $m=n-k^2$. For each $k$, the integers $m\le2X$ with all prime factors at most $Z$ number $O(XZ^{-1}\log Z)$ by Rankin's inequality with exponent $1-1/\log Z$ and [the smooth Euler product bound (3)](https://github.com/PythonProgrammer77/open-math-agents/blob/c7b940b8ed129f9e7205ba983e772a122bdc1dc0/research/oeis-a233542/analysis/density.md). Those divisible by the square of a prime above $Z$ number $O(X/Z)$. The trivial bound $|\Lambda_D(v)|\le D\log D$ makes their total negligible even with arbitrary logarithmic savings. For the decomposition below it is enough to omit the smooth integers and those where the **largest** prime has exponent at least two.

For all remaining $m$ write
$$
 m=a q,\quad q>\max(Z,P^+(a))\ \text{prime},\qquad
 A=k\varphi(k)\varphi(a),\qquad F_n(k)=A(q-1)-1.
$$
Take $P^+(1)=1$. Given $k,a$, the variable $q$ is restricted to an interval with upper endpoint $Y=(2X-k^2)/a>Z$ and lower endpoint $\max(Z,P^+(a),(X-k^2)/a)\gg Y$. Denote the actual prime count there by $N_{k,a}$. For $d\le D<q$, divisibility of $F_n(k)$ by $d$ is impossible unless $(d,A(A+1))=1$. For such coprime $d$, it selects the reduced residue $1+A^{-1}\bmod d$.

The [Bombieri–Vinogradov theorem, Theorem 17](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/) gives total absolute error $O_J(Y/\log^J Y)$ on replacing these prime counts by $N_{k,a}/\varphi(d)$ for all $d\le D$. Here $D\le Y^{1/10}$, so partial summation on the interval is uniform and removing prime powers costs at most $O(D\sqrt Y\log^2 Y)$. The sum over $a$ costs $O(X\log X)$ before the logarithmic saving, since $\sum_a Y\ll X\log X$. As $\log Y\ge\sqrt{\log X}$, the additional weight $\log D$ is harmless. By (2) this proves the sharper intermediate formula
$$
 \sum_{X<n\le2X}\Lambda_D(F_n(k))
  =\sum_a N_{k,a}\mathfrak S(A(A+1))+O_J(X/\log^J X)
 \tag{3}
$$
for each such $k$, with the sum over nonempty prime intervals. The exponent in the input estimates may be chosen arbitrarily large.

## Controlling the extra factor $A+1$

Write $H(v)=v/\varphi(v)$. Although $H(A)\le H(k\varphi(k)\varphi(m))$, the factor $H(A+1)$ in (3) needs a separate average. We give the details since $A+1$ need not divide the original totient product.

For fixed $k$, discard from the right side those $m=aq$ with $P^+(a)\le Z$ or with $t^2\mid a$ for $t=P^+(a)>Z$. The latter case costs $O(X/Z)$ indices. In the former case, for $a\le\sqrt X$ use $\pi(2X/a)\ll X/(a\log X)$ and the harmonic mass of the $Z$-smooth integers, which is $O(\log Z)$. For larger $a$, the bound $2X/a$ and Rankin's inequality give $O(XZ^{-1/2}\log Z)$ indices. Thus at most $O(X/\sqrt{\log X})$ indices are discarded. Since $H(A(A+1))\ll L$, this costs $o(X)$ in (3). This deletion is made **after** the signed divisor sum has been evaluated.

On the remaining set write $a=bt$, $t>P^+(b)$ prime, $t>Z$. We claim that for each prime $r\le(\log X)^2$,
$$
 \#\{m\text{ remaining}\mid r\mid A+1\}\ll X/r .
 \tag{4}
$$
For fixed $k,b,q$ put $U=\min(q,2X/(bq))$. We need only consider $U>Z$ and $P^+(b)<U$. The congruence
$$
 k\varphi(k)\varphi(b)(t-1)\equiv-1\bmod r
$$
selects at most one class of $t$. The zero class is impossible for a prime $t>Z>r$. By [Brun–Titchmarsh](https://en.wikipedia.org/wiki/Brun%E2%80%93Titchmarsh_theorem) the number is $O(U/(r\log U))$ since $r\le\sqrt U$.

To sum over $b,q$, use $U/\log U\ll\#\{U/2<t'\le U\mid t'\ \text{prime}\}$ by the prime number theorem. Each resulting triple maps to $m'=bqt'\le2X$. Here $q$ is the largest prime factor and $t'$ lies within a factor two of the largest prime divisor of $m'/q$, since $P^+(b)<U<2t'$. The number of possible $t'$ for each $m'$ is bounded by 1 plus the number of pairs of distinct prime divisors $v<w\le2v$ of $m'$ with $v>Z/2$. This also handles $t'=q$. Summing the pair counts over $m'\le2X$ gives at most
$$
 2X\sum_{v>Z/2,\ v\ {\rm prime}}\frac1v
           \sum_{v<w\le2v,\ w\ {\rm prime}}\frac1w
 \ll X\sum_{v>Z/2,\ v\ {\rm prime}}\frac1{v\log v}\ll X
$$
by elementary prime upper bounds and partial summation. Thus $\sum_{b,q}U/\log U\ll X$, which proves (4).

## The main term

With at most $O(M/L^4)$ exceptions in $k$, every prime through $y=L/(10\log L)$ divides $k\varphi(k)$ by the primorial argument of [the fixed-input proof](local.md). These exceptional $k$ cost $O(XM/L^3)$ in (3). For all other $k$, $A+1$ has no prime factor through $y$. On averaging over remaining $m$ as in (4), with denominator $X$, we get
$$
 \frac1X\sum_{m\ {\rm remaining}}(H(A+1)-1)\ll 1/y .
 \tag{5}
$$
Indeed the product for $y<r\le L^4$ is bounded by a constant by Mertens' theorem, and its excess over 1 is at most that bound times the reciprocal sum of its divisors in this range. Apply (4) and $\sum_{j>y}j^{-2}\ll1/y$. Above $L^4$, bound the extra excess by $H(A+1)$ times the corresponding reciprocal sum. This costs at most $O(L(L^{-4}+1/\log X))$ by (4), the pointwise bound $H(A+1)\ll L$, and the fact that the reciprocal sum beyond $(\log X)^2$ is $O(1/\log X)$.

The lower bound on $\mathfrak S(A(A+1))$ is the Mertens product through $y$ times $1-O(1/y)$ on this set. For its upper bound use
$$
 \mathfrak S(A(A+1))
 \le H(k\varphi(k)\varphi(m))\,H(A+1).
$$
By [the uniform estimate (1)](local.md), the first factor is $e^\gamma\log L+O(\log\log L)$ apart from $O(XM/L^4)$ pairs, and each of the two factors is always $O(L)$. Use (5) for the second factor. Inserting these bounds into (3) and noting that the proportion of discarded pairs is $O(L^{-4}+1/\sqrt{\log X})$ proves (1).

The same argument evaluates the average of the short signed convolution $\sum_{d\le D,\ d\mid F}\mu(d)\log(F/d)$ up to the same error order. Indeed the added term is $\log(F/D)\sum_{d\le D,\ d\mid F}\mu(d)$. In the fixed $k,a$ prime interval this logarithmic weight is smooth and $O(\log X)$ with total variation $O(1)$, so the progression estimates apply by partial summation. The coefficient calculation in (2) without the logarithm is $O_J((\log X)^{-J})$ by the same convolution and the estimate on $\sum_{d\le v}\mu(d)/d$. The aggregate added term therefore has arbitrary logarithmic saving. The complementary large-divisor terms remain unestimated.
