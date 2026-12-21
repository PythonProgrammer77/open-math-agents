# Prime or semiprime outputs at the logarithmic scale

Let $\log_j$ denote iterated natural logarithms, and put
$$
 F_n(k)=\varphi(k^2)\varphi(n-k^2)-1,\qquad
 L=\log_2 X,\qquad H(u)=u/\varphi(u).
$$

## Theorem

There are absolute positive constants $c,\gamma$ such that, for all sufficiently large $X$ and any
$$
 \frac{\log X}{\log_3 X}\le K\le(\log X)^3,
$$
at least $cX$ integers $X/2<n\le X$ have at least
$$
 cK\,\frac{\log_3 X}{\log X}
$$
distinct positive $k\in[K,2K]$ satisfying $\gcd(k,n)=1$, $k^2<n$, and one of the following conditions.

* $F_n(k)$ is prime and exceeds $X^{0.12}$.
* $F_n(k)=PQ$ with primes $P,Q$ satisfying $P\ge X^{0.12}$ and $Q/P\ge X^\gamma$.

In particular, on a set of positive lower density the least index for a prime or a product of two large primes is $O(\log n/\log_3 n)$. The upper sieve in the [earlier density argument](https://github.com/PythonProgrammer77/open-math-agents/blob/c7b940b8ed129f9e7205ba983e772a122bdc1dc0/research/oeis-a233542/analysis/density.md) rules out prime outputs at any smaller order on a set of positive density. We explain at the end why the same obstruction holds for the indicated almost primes. The new conclusion leaves open whether a prime output must occur.

This note strengthens the two-prime rows of [the companion almost-prime proof](almost.md). It uses the normalization and weighted inequalities there. The new ingredients are an average over the changing totient modulus in Chen's switching argument, and the treatment of coincident roots in the second moment when the cofactor can be much larger than the index.

## Parameters

Fix $\theta=1/2-\delta$ with $\delta\in(0,0.01)$ sufficiently small for the strictly positive margin in equations (4)–(8) of the companion proof. Fix $\alpha=\delta/10$, $Z=X^\alpha$, and work with
$$
 \begin{gathered}
 K\le k\le 2K,\quad \sqrt Z<a\le Z,\quad T=X/a,\quad
 T/2<p\le3T/4,\quad p\text{ prime},\\
 n=k^2+ap,\quad A=\varphi(k^2)\varphi(a),\quad F=F_n(k)=A(p-1)-1,\\
 Y=AT,\quad D=Y^\theta,\quad z=D^{1/4},\quad w=Y^{1/3}.
 \end{gathered}
$$
Here $p>\max(k,a)$, so the cofactor $a$ is unique for fixed $n,k$. Since $H(u)\ll L$ uniformly through $X^{O(1)}$, we have
$$
 A/a\gg K^2/L^2\to\infty,\qquad
 X\le Y\le 4X K^2,\qquad A\le 4K^2X^\alpha.
$$
In particular $z>X^{0.12}>A+1$, $D\le T^{1/2-\delta/2}$ and $AD\le X^{1/2-\delta/2}$. These assertions hold for sufficiently large $X$ uniformly over the stated ranges. The dependence of $A$ on $a$ prevents a pointwise use of the ordinary convolution Bombieri–Vinogradov theorem with the needed error relative to $Y/A$. We will sum the switched errors in $k,a$.

## Which parameters to retain

Sample $k$ uniformly on its interval and $a$ with probability proportional to $1/a$ on $(\sqrt Z,Z]$, independently. Retain pairs with

1. $(k,a)=1$,
2. $\varphi(a)$ divisible by every prime $r\le L/(2\log L)$,
3. $\Omega(\varphi(a))\le L^3$,
4. $r_*\nmid A$, where $r_*$ is one possible omitted prime defined below. When there is no such prime the fourth condition is empty.

The retained probability is bounded below by a positive constant. For the first condition, when $r\le2K$ is prime, the harmonic mass of multiples of $r$ in the interval for $a$ divided by its full harmonic mass is $1/r+O(1/\sqrt Z)$ by harmonic summation. The proportion of $k$ divisible by $r$ is at most $1/r+O(1/K)$. Thus failure of the first condition has probability at most $\sum_{j\ge2}1/j^2+o(1)<1$.

The second condition fails with probability $o(1)$. Use [Pollack and Pomerance, Lemmas 3 and 4](https://math.dartmouth.edu/~carlp/ppp7.pdf#page=2) as in the companion proof, uniformly on dyadic intervals with upper endpoint between $\sqrt Z$ and $2Z$ where the second iterated logarithm is $L+O_\alpha(1)$. Bounding the harmonic weights on each such interval by twice the reciprocal of its upper endpoint proves the assertion. This condition gives $H(A)\gg \log L$.

For every integer $j$ we have $\Pr(j\mid a)\ll1/j$ by bounding the numerator by the harmonic mass through $Z$ divided by $j$. Thus
$$
 \mathbb E\,\Omega(\varphi(a))
 \ll \sum_{r^e\le Z}\frac1{r^e}
       +\sum_{r^e\le Z}\sum_{\substack{t\le Z\\t\equiv1\bmod r^e}}\frac1t
 \ll L^2.
$$
Here $r,t$ are primes, $e\ge1$, and the first inequality follows from $\Omega(\varphi(a))\le\Omega(a)+\sum_{t\mid a}\Omega(t-1)$ with $t$ prime. The inner sum is $\ll L/\varphi(r^e)$ by Brun–Titchmarsh on dyadic intervals above $2r^e$, with at most one contribution $O(1/r^e)$ below $2r^e$. The series over $e\ge2$ of $1/\varphi(r^e)$ sums to $O(1)$ over all $r$, and the $e=1$ terms contribute $O(L)$. Markov's inequality proves the third condition outside probability $o(1)$.

For any prime $r$, $\Pr(r\mid A)\ll L/r$, by the same reciprocal-prime estimate, since a factor $r$ is furnished by $r\mid ak$ or by a prime divisor of $ak$ congruent to $1\bmod r$. Also $\Pr(t\mid k)\ll1/t$ for prime $t$. We will have $r_*/L\to\infty$ whenever the omission occurs. This gives the fourth condition at a cost $o(1)$.

### Multiplicity of a switched modulus

For $q\le X$, the number of triples $(k,a,d)$ with retained $(k,a)$, $d\ge1$ and $Ad=q$ is at most
$$
 \exp(O(L^4)).
 \tag{1}
$$
Indeed $k$ has $O((\log X)^3)$ possibilities. For each such $k$, $v=\varphi(a)$ is a divisor of $q$ with at most $L^3$ prime factors counted with multiplicity. The prime factors of $q$ form a list of length $O(\log X)$, so the number of choices of $v$ is at most $\exp(O(L^4))$ by choosing at most $L^3$ entries. For fixed $v$ with $h=\Omega(v)$, write
$$
 v=\frac{a}{\operatorname{rad}(a)}\prod_{t\mid a,\ t\ {\rm prime}}(t-1).
$$
Group the $h$ labeled prime factors of $v$ into a distinguished group for $a/\operatorname{rad}(a)$ and at most $h$ other nonempty groups for the $t-1$ with odd $t$. At most $(h+1)^h$ assignments are needed, since one may label these other groups in order of $t$. The groups determine the odd $t$, and there are at most two choices for including 2. This bounds the number of $a$ by $2(h+1)^h$, also valid for $h=0$. Then $d$ is fixed. This proves (1).

## Distribution of products of three primes

We establish a bound stronger than arbitrary logarithmic savings outside one possible prime. Put
$$
 Q_0=\exp((\log X)^{1/4}),\qquad Q=X^{1/2-\delta/2}.
$$
Use the [Landau–Page zero-free region, Theorem 1.2](https://arxiv.org/pdf/2003.02201#page=2) with modulus and height cutoffs both $\exp(\sqrt{\log X})$. Apart from at most one primitive real character, for every primitive nonprincipal character $\chi$ of conductor $\le Q_0$ there are no zeros with real part $>1-c_0/\sqrt{\log X}$ up to this height, for some absolute $c_0>0$. If the exception occurs and has conductor $q_*\le Q_0$, let $r_*$ be its largest prime factor. Otherwise omit no prime.

By [the ineffective all-character form of Siegel's theorem stated immediately after Theorem 62(ii)](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/) an exceptional zero $\beta$ satisfies $1-\beta\gg_\eta q_*^{-\eta}$ for every fixed $\eta>0$. Thus $\log q_*/L\to\infty$ whenever such an exception occurs. The conductor of a primitive real character divides 8 times the product of its odd prime divisors. Indeed a real character is trivial on the odd-order kernel of reduction modulo an odd prime from any of its powers, and every unit congruent to 1 modulo 8 is a square modulo any higher power of 2, by lifting a square root one bit at a time. Chebyshev's bound $\sum_{r\le t}\log r\ll t$ now gives $r_*/L\to\infty$.

For the other primitive nonprincipal characters of conductor $\le Q_0$, uniformly for $X^{0.1}\le u\le X^2$,
$$
 \left|\sum_{t\le u,\ t\ {\rm prime}}\chi(t)\right|
 \ll u\exp(-c_1\sqrt{\log X}).
 \tag{2}
$$
To see this, use the [truncated explicit formula and local zero count, Exercise 45(i),(iv)](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/) with lower real-part cutoff $1/2$ and height $\exp(\sqrt{\log X})$. The sum of $1/|\rho|$ over the included zeros is $O(\log^2 X)$ by the unit-height counts, and each $u^{\Re \rho}$ is $\le u\exp(-c_0\sqrt{\log X}/10)$. The explicit-formula errors and prime powers are smaller after adjusting constants. This first gives the estimate with von Mangoldt weights, also with $0.1$ replaced by $0.05$ and a smaller $c_1$. Partial summation then gives (2).

### An averaged discrepancy bound

Consider any fixed box of three intervals of primes between $X^{0.11}$ and $X^2$, with product of their upper endpoints at most $4X(\log X)^6$. Write $b_h$ for the number of ordered triples in the box with product $h$, optionally multiplied by $1/2$. Excluding multiples of $r_*$ when it exists, we claim
$$
 \sum_{\substack{q\le Q\\r_*\nmid q}}\max_{(c,q)=1}
 \left|\sum_{h\equiv c\bmod q} b_h-\frac{\sum_h b_h}{\varphi(q)}\right|
 \ll X\exp(-c_2(\log X)^{1/4}).
 \tag{3}
$$
Throughout, the subscript involving $r_*$ is dropped if no prime was omitted. The upper endpoint product bound can be replaced by $O(X(\log X)^6)$.

Write $b=\lambda*\mu$ as the Dirichlet convolution of the first two interval indicators convolved together, and the third interval indicator, absorbing any constant weight. Here $\mu$ is simply the third sequence. The support bounds $M_1,M_2$ for $\lambda,\mu$ can be taken as the products of the relevant upper endpoints, so $M_i\ge X^{0.11}$, $M_1M_2\ll X(\log X)^6$, and both sequences are bounded by 2. By character orthogonality the discrepancy relative to the coprime mass is at most the sum of the nonprincipal character sums in absolute value divided by $\varphi(q)$. Decompose each character into a primitive character of conductor $r>1$ and the restriction of the argument to integers coprime to $s=q/r$. As $\varphi(rs)\ge\varphi(r)\varphi(s)$, the sum of these bounds is at most
$$
 \sum_{s\le Q}\frac1{\varphi(s)}
 \sum_{\substack{1<r\le Q/s\\r_*\nmid r}}\frac1{\varphi(r)}
 \sum_{\chi\bmod r}^{*}
    \left|\sum_{(j,s)=1}\lambda(j)\chi(j)\right|
    \left|\sum_{(j,s)=1}\mu(j)\chi(j)\right|,
 \tag{4}
$$
where the star means primitive. Restrictions to $(j,s)=1$ are retained for each fixed $s$. For $r\le Q_0$, the last factor is $\ll M_2\exp(-c_1\sqrt{\log X})+O(\log X)$ by (2), since discarding primes of $s$ loses at most $O(\log X)$ terms. Bound the first factor trivially and sum using $\sum_{s\le Q}1/\varphi(s)\ll(\log X)^2$ and at most $\varphi(r)$ characters per conductor. The factor $Q_0$ is absorbed by the exponential saving.

For $R<r\le 2R$, $R\ge Q_0$, Cauchy–Schwarz and the [large sieve for primitive characters, Proposition 10](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/) bound the inner two sums for each $s$ by
$$
 \ll \frac{\sqrt{(M_1+R^2)M_1(M_2+R^2)M_2}}{R}
 \ll M_1M_2\left(\frac1R+\frac1{\sqrt{M_1}}+\frac1{\sqrt{M_2}}\right)
       +R\sqrt{M_1M_2}.
$$
The first term saves at least a factor $\gg Q_0$, and the last is $\ll X^{1-\delta/2}(\log X)^3$ since $R\le Q$. The sum over dyadic $R$ and over $s$ costs only powers of $\log X$.

Finally $b_h\le6$ and every prime in its support as a factor of $h$ exceeds $X^{0.11}$. Hence replacing coprime mass by total mass costs at most
$$
 \ll X(\log X)^6
       \sum_{q\le Q}\frac1{\varphi(q)}
             \sum_{\substack{t\mid q\\ t\ge X^{0.11},\ t\ {\rm prime}}}\frac1t
 \ll X^{0.89}(\log X)^9.
$$
This proves (3).

## Switching on average

Apply the direct lower and upper linear sieves (4), (5) of [the companion proof](almost.md) for each retained pair. Their level condition and Mertens normalization hold by our parameter bounds. With the same definitions for $\sigma_A$, $S$, $S_r$, and $B$, we have
$$
 B=(1+o(1))\frac{2\sigma_A}{\theta}
          \frac{T/4}{(\log T)(\log Y)},\qquad
 S-\tfrac12\sum_{z\le r<w} S_r
 \ge B(\log3-\tfrac12\log6-O(\delta)-o(1)).
 \tag{5}
$$
The two logarithms in $B$ are kept separate since $a$ can be a fixed power of $X$. As before the square exceptions cost $O(T/z+w)=o(B)$. Write $C_{k,a}$ for the contribution in which
$$
 F=t_1t_2t_3,\qquad z\le t_1<w\le t_2\le t_3
$$
with primes $t_i$. We show
$$
 \sum_{k,a} C_{k,a}
 \le (I_\theta+o(1))\sum_{k,a} B,
 \qquad I_\theta=\int_{\theta/4}^{1/3}\int_{1/3}^{(1-u)/2}
                 \frac{dv\,du}{uv(1-u-v)},
 \tag{6}
$$
where the sums are over retained pairs. The contribution with $t_2=t_3$ costs $O(Y/w+\sqrt Y)=o(B)$ per pair, since $Y\ll X(\log X)^6$ and $T\ge X^{1-\alpha}$.

Use ordered large factors and weights $1/2$ as before. To reuse (3) despite varying $Y$, take a single geometric mesh of ratio $1+1/\log X$ from $X^{0.11}$ to $X^2$, with $O((\log X)^2)$ intervals. For each $(k,a)$ take every box meeting the specified factor ranges, with both large factors $\ge w$, and product interval
$$
 (Y/2-A-1,\ 3Y/4-A-1].
$$
These boxes have upper-endpoint product $O(X(\log X)^6)$ and are a subset of one fixed list of $O((\log X)^6)$ boxes. Their combined weight $b_h^{(k,a)}$ has total mass at most
$$
 (I_\theta+o(1))\frac{Y/4}{\log Y}.
$$
Indeed the product endpoints are enlarged by $O(Y/\log X)$ and the factor endpoints by a relative $O(1/\log X)$. The integral bound (9) of the companion proof applies with $o(1)$ shifts of the log-scaled endpoints. Throughout that integral the denominators are bounded away from zero.

Restrict to $h\equiv-1\bmod A$ and upper-sieve $(h+A+1)/A$ through $D^{1/2}$ at level $D$. If present, **omit $r_*$ from the primes used for this upper sieve**. The sifted set still includes all the needed primes, and the main term changes by at most a factor $(1-1/(r_*-1))^{-1}=1+o(1)$ at that prime. For all other primes the switched local densities and normalization are exactly as in the companion proof. In particular every active modulus $Ad$ is coprime to $r_*$ by the restriction on $A$ and the omitted sieve prime. The contribution of the main term is bounded for each pair by
$$
 (I_\theta+o(1))\,\frac{2\sigma_A}{\theta}
                          \frac{T/4}{(\log Y)^2}
 \le (I_\theta+o(1))B,
$$
since $T\le Y$. This use of the upper sieve does not need a pointwise error for the individual pair.

For the total remainders, sum in absolute value first over the box list. For each box, the progression discrepancy at modulus $q=Ad$ is bounded by the maximum in (3), and (1) bounds how often that modulus occurs. Including the independent marks of the companion proof, the total error is at most
$$
 \ll (\log X)^8\exp(O(L^4))\,X\exp(-c_2(\log X)^{1/4})
 =o(X).
$$
Here $(\log X)^{1/4}=\exp(L/4)$ dominates every power of $L$. Also the retained probability and the condition on $\varphi(a)$ give
$$
 \sum_{k,a} B \gg \frac{X K(\log Z)\log L}{(\log X)^2}
 \gg X M,\qquad M=\frac{K\log L}{\log X}\ge1.
$$
This proves (6).

Let $N(n)$ count the retained representations with $P^-(F)\ge z$ and $\Omega(F)\le2$, where each uses its own $z$. Since $F<Y=w^3$, the pointwise combinatorial inequality (7) of the companion proof, followed by (5) and (6), gives
$$
 \sum_{X/2<n\le X}N(n)\gg XM.
 \tag{7}
$$
Indeed $I_{1/2}<0.38<2\log3-\log6$ by the integral calculation there, so the margin is positive for our choice of $\delta$.

## Second moment for cofactors larger than the indices

We show
$$
 \sum_{X/2<n\le X}N(n)(N(n)-1)\ll X M^2.
 \tag{8}
$$
For distinct $k,l$ in the index interval and $a,b$ in the cofactor interval, put $\Delta=k^2-l^2$, $d=(a,b)$ and $B'=\varphi(l^2)\varphi(b)$. Require $d\mid\Delta$. As in the companion argument, write $n$ in a progression of step $ab/d$ so the two largest prime variables and the two outputs are integral affine forms. Their roots in the original $n$ coordinate are
$$
 k^2,\quad l^2,\quad k^2+a+a/A,\quad l^2+b+b/B'.
$$
Since $0<a/A,b/B'<1$, the only possible collision in this list is between the last two. We handle it separately.

### Distinct rational roots

Use (12) and (13) of the companion proof with
$$
 \begin{aligned}
 D_0&=ab\Delta,\\
 D_1&=A(A+1)B'(B'+1)
       [A(\Delta+a)+a][B'(-\Delta+b)+b]\\
    &\qquad{}\cdot[AB'(\Delta+a-b)+aB'-bA].
 \end{aligned}
$$
Both are nonzero, with absolute values at most $X^{O(1)}$. The progression length bound is $V=Xd/(ab)\ge X^{1-2\alpha}\ge X^{0.98}$. Put $B_0=L^{30}$ and $U=(\log X)^2$, using $L=\log_2 X$ throughout this note. As there the count per quadruple is bounded by
$$
 \ll \frac{V(\log L)^2}{(\log X)^4}
           H(|D_0|)^4 H_{>B_0}(|D_1|)^2,
$$
where the subscript restricts the product defining $H$ to primes above $B_0$. Use the independent distributions of $k,a$ defined before the four restrictions, with independent copies $l,b$. In moment bounds set integrands to zero when $k=l$ or the roots collide.

For every $j\ge1$ we have
$$
 \Pr(j\mid\Delta,\ k\ne l)\ll\tau(j)/j.
$$
In fact sum over $j_1j_2=j$ with $j_1\mid k-l,\ j_2\mid k+l$. In the range $0<|k-l|\le K$ there are $O(K/j_1)$ multiples of $j_1$, and there are $O(K/j_2)$ positive multiples of $j_2$ through $4K$. Each pair of values determines $k,l$. This dispenses with any requirement $Z\le K$. Combined with $\Pr(j\mid a),\Pr(j\mid b)\ll1/j$ it gives the first moment bound of (14) there. The same divisor probabilities for $a,b,|k-l|,k+l$ give the second bound of (14), on $\mathbb E H(|D_0|)^{24}$.

For the third bound of (14), the probability that either $a$ or $b$ has no prime factor $t>U$ occurring exactly once is $O(L/\log Z+1/U)$, again by harmonic summation. For $B_0<r\le U$ the probability that $r$ divides $abAB'$ is $O(L/r)$. On its complement, the polynomial argument in (15) there still applies. Writing $a=a't$, $A=C(t-1)$ with $C=\varphi(k^2)\varphi(a')$ gives leading coefficients $C,Ca',Ca'B'$ for the three factors treated using $t$. The corresponding reciprocal prime sums through $Z$ are $O(L/r)$ since $t>U\ge r$. Although $a'$ can be below $\sqrt Z$, its entire harmonic sum through $Z$ is $O(\log Z)$, comparable to the normalizer on $(\sqrt Z,Z]$. The other factors use $b$ identically. Hence $\mathbb E H_{>B_0}(|D_1|)^{12}$ is bounded by
$$
 O\left(1+L^{12}\left(\frac{\log X}U+\frac{L}{B_0}
             +\frac{L}{\log Z}+\frac1U\right)\right)=O(1).
$$
Hölder with exponents $3/2,6,6$ therefore bounds the entire contribution from distinct roots by
$$
 \ll \frac{X K^2(\log Z)^2(\log L)^2}{(\log X)^4}\ll XM^2.
$$

### Coincident rational roots

A collision implies $a-b=-\Delta$ by taking integer parts. Use just the two prime variables and the first output in the upper sieve. They have three distinct rational roots. Outside the divisors of
$$
 ab\Delta\,A(A+1)[A(\Delta+a)+a]
$$
these remain distinct, and this integer is nonzero and of size $X^{O(1)}$. Even bounding the local loss by $(1-1/r)^{-3}$ at each exceptional prime costs only $O(L^3)$ by the pointwise bound on $H$. Thus the count per quadruple is $O(XdL^3/(ab\log^3 X))$. For fixed $k,l$, using $d\le|\Delta|$,
$$
 \sum_{a-b=-\Delta}\frac{d}{ab}
 \le \sum_{j\ge1}\frac{|\Delta|}{j(j+|\Delta|)}
 \ll \log(2+|\Delta|)\ll L.
$$
The total is $O(XK^2 L^4/\log^3 X)=o(XM^2)$, proving (8).

## Separating the two factors and concluding

The [balanced-factor estimate (1)](balanced.md) with $\epsilon=1/10$ applies to all pairs considered here since $p>X^{2/3+1/10}$. It gives $O(\gamma XM)$ pairs with $F=PQ$ and $P\le Q<X^\gamma P$ for fixed $0<\gamma\le1/6$, with the implied constant independent of $\gamma$. Choose $\gamma$ small enough that deleting these leaves (7) valid. Bound (8) persists. Cauchy–Schwarz, exactly as at the end of the companion proof, gives at least $cX$ inputs with at least $cM$ remaining indices. This proves the theorem.

For the matching obstruction at smaller orders, in [the earlier density upper bound](https://github.com/PythonProgrammer77/open-math-agents/blob/c7b940b8ed129f9e7205ba983e772a122bdc1dc0/research/oeis-a233542/analysis/density.md) replace the primality requirement on the output by $F>1,\ P^-(F)\ge X^{0.12}$. The same sieve upper bound (5) applies because the output automatically survives the cutoff $V^{1/160}\le X^{1/160}$. All subsequent estimates are unchanged. Thus the proportion of inputs having even one such index $k\le K_0$ is $O(K_0\log_3 X/\log X)$, tending to zero whenever $K_0=o(\log X/\log_3 X)$. On dyadic intervals the same holds with $n^{0.12}$ in place of $X^{0.12}$.
