# Weighted prime detection for A233542

For each integer $n>5$ put $M=\lfloor\sqrt{n-1}\rfloor$, $m=n-k^2$, and
$$
 F_n(k)=k\varphi(k)\varphi(m)-1,\qquad 1\le k\le M .
$$
Since $\varphi(k^2)=k\varphi(k)$, [A233542, part (i)](https://oeis.org/A233542) is the assertion that at least one such output is prime. The positive factor before subtraction is at least one, so subtraction on natural numbers has the same result. At $n=5$ the two outputs are both $1$. At $n=6$ the choice $k=1$ gives $3$. All arguments below concern large $n$. They do not prove the existence of a prime.

## 1. Removing all proper powers

Write $x=M^4$, $L=\log\log M$. For large $M$ we have
$$
   F_n(k)\le k^2(n-k^2)-1<n^2/4\le (M+1)^4/4<x/2.
$$
Here is a uniform bound, independent of the factorization of $n$.

**Proposition.** At most $O(M L/\log M)$ indices have $F_n(k)=u^e$ with integers $u\ge2,\ e\ge2$. Except for $k\le 2$ and $m\le 2$, the potentially bad indices can be covered by a set depending only on $M$. With the additional restriction
$$
 Q\mid\varphi(k),\qquad Q=\prod_{r\le y} r,\qquad y=\frac{L}{2\log L},
 \tag{1}
$$
the bound is $O_B(M/((\log M)L^B))$ for every fixed $B>0$. Products indexed by $r$ in this formula are over primes.

### An elementary proof with a simpler error

For $k,m\ge 3$, $F_n(k)\equiv3\bmod4$, excluding even exponents. For all $e\ge5$ combined, there are $O(M^{4/5}\log M)$ possible pairs $(u,e)$. Each has $k\mid u^e+1$, giving $M^{4/5+o(1)}$ potentially bad indices in total. Throughout, $\tau(v)$ denotes the number of positive divisors. Uniformly for $v\le 2M^4$,
$$
 \tau(v)\le \exp(O(\log M/L)).
$$
Indeed primes up to $\sqrt{\log M}$ contribute at most $(1+O(\log M))^{\sqrt{\log M}}$ to the product. Larger primes have total multiplicity $O(\log M/L)$ and each exponent $a$ contributes $a+1\le 2^a$.

For cubes use a second divisor of $F_n(k)+1$. For every $d\mid k$,
$$
 d\varphi(d)\mid k\varphi(k)\mid u^3+1 .
 \tag{2}
$$
The first divisibility follows by prime powers. There are at most $3^{\omega(q)}$ cube roots of $-1$ modulo $q$, where $\omega$ counts distinct prime factors. Indeed the units at an odd prime power are cyclic, including powers of $3$, and cubing permutes the units at a power of $2$. The Chinese remainder theorem gives the claim. Also $d/\varphi(d)\le\tau(d)$. Consequently the number of indices with a divisor $D_1\le d\le D_2\le M$ and a possible cube $u^3\le x$ is at most
$$
 \exp(O(\log M/L))\left(M^{4/3}/D_1+D_2\right).
 \tag{3}
$$
Sum $3^{\omega(d\varphi(d))}(M^{4/3}/(d\varphi(d))+1)$ over $d$, then allow $\tau(u^3+1)$ choices for $k$.

For example, for indices having a divisor between $M^{2/5}$ and $M^{9/10}$, (3) gives a power saving $M^{14/15+o(1)}$. More generally take $D_1=M^{2/5}$ and $D_2=M^{1-C/L}$ with a sufficiently large absolute $C$. An integer $k\ge D_1$ with all prime factors $\le D_2$ has such a divisor. Either one prime is in this interval or multiplying the prime factors successively until crossing $D_1$ gives a divisor below $D_1^2\le D_2$. The number of $k\le M$ with a prime factor $>D_2$ is at most
$$
 M\sum_{D_2<p\le M}p^{-1}\ll M/L
$$
by the elementary estimate $\pi(t)\ll t/\log t$ and partial summation. Thus deleting a set of size $O(M/L)$ suffices even without (1). The next argument improves this error.

### A sharper count for the exceptional large prime

Use (3) with $D_2=M^{9/10}$. It remains to count $k=bp$ with $p>M^{9/10}$ prime and $b\le M^{1/10}$. Set $U=(\log M)^{10}$. For each such $p$,
$$
 p(p-1)\mid u^3+1
$$
leaves $\ll3^{\omega(p-1)}$ choices of $u$, since $p(p-1)>M^{4/3}$ for large $M$. If $b$ has a prime factor $t>U$, then $t\mid u^3+1$. There are $O(\log M)$ possibilities for $t$ and at most $M/(pt)$ multiples of each in the range of $b$. Summing, these indices number at most
$$
 \ll \frac{M\log M}{U}\sum_{p>M^{9/10},\ p\le M}\frac{3^{\omega(p-1)}}p
 \ll \frac{M(\log M)^4}{U}.
$$
The last step follows by majorizing $3^{\omega(v)}$ by the number of ordered triples of positive integers of product $v$, and summing harmonically.

For the remaining $b$, all prime factors are $\le U$. The harmonic mass of these integers is $\prod_{t\le U}(1-1/t)^{-1}\ll\log U\ll L$ by Mertens' theorem. Since $\pi(M/b)\ll M/(b\log M)$ throughout this range, the unweighted claim follows.

For (1), fix $J$ distinct primes in $(y/2,y]$ with $J$ a sufficiently large constant depending on $B$. These exist by the prime number theorem. Every one divides $\varphi(b)(p-1)$. Assign some subset $S$ to $\varphi(b)$ and the rest to $p-1$. Put $R_0$ equal to the product of the latter primes. Since $R_0\le y^J$ and $M/b\ge M^{9/10}$, the [Siegel–Walfisz theorem](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/) bounds the possible $p$ for each $b$ by $O_J(M/(bR_0\log M))$.

For completeness normalize the harmonic weights of all $U$-smooth integers to a probability measure. The probability that a collection of distinct primes $t\le U$ all divide $b$ is the product of their reciprocals. Each $r\in S$ must have a witness $t\mid b$ prime with $t=r$ or $t\equiv1\bmod r$. Group equal witnesses, giving a partition of $S$ into blocks. If a witness equals a member of its block, that block is a singleton, since distinct odd primes in $(y/2,y]$ cannot be $1$ modulo each other. Otherwise $t\equiv1\bmod R$, where $R$ is the product of the primes in the block. The harmonic sum over its possible values is
$$
 \sum_{\substack{t\le U\ {\rm prime}\\t\equiv1\bmod R}}\frac1t
 \ll_J\frac{\log\log U}{R}.
$$
To see this elementarily, use the one-form Selberg bound from [the earlier density argument, Section 2](https://github.com/PythonProgrammer77/open-math-agents/blob/c7b940b8ed129f9e7205ba983e772a122bdc1dc0/research/oeis-a233542/analysis/density.md) on $Rj+1$ for $1\le j\le V$. The omitted primes dividing $R$ cost $R/\varphi(R)\le 2^J$. Thus the count is $\ll_J V/\log(2V)$, and summing on dyadic intervals of $j$ gives the displayed inequality. Multiplying the bounds for distinct witnesses, then extending the sum of products of reciprocals to allow coincidences, gives an upper bound. Summing over the boundedly many partitions gives probability
$$
 \ll_J\frac{(\log\log U)^{|S|}}{\prod_{r\in S}r}.
$$
Multiply by the full harmonic mass and by the prime bound for $p$. Summing over $S$ costs at most
$$
 \ll_J\frac{ML}{\log M}\left(\frac{(\log L)^2}{L}\right)^J.
$$
Taking $J>B+2$ proves the proposition. The error $M(\log M)^{-6}$ from larger prime factors of $b$ also fits this estimate for every fixed $B$.

## 2. A prime sum and a signed comparison

Condition (1) discards $o(M)$ indices. Indeed [Pollack and Pomerance, Lemmas 3 and 4, pp. 2–3](https://math.dartmouth.edu/~carlp/ppp7.pdf#page=2) bound the proportion missing a specified $r\le y$ by $O(\exp(-L/(r-1)))$ on excluding prime factors $1\bmod r$. Sum over $r$. Let $s(v)=\sum_{p\mid v}1/p$. Retain indices with
$$
 M/3\le k\le 2M/3,\qquad Q\mid\varphi(k),\qquad s(k)+s(n-k^2)\le C_0
 \tag{4}
$$
for a sufficiently large fixed constant $C_0$. Uniformly in $n$, the sum of these two $s$-terms over $k\le M$ is $O(M)$. For $p\le M$ the congruence $k^2\equiv n\bmod p$ has at most two classes and $p\mid k$ has one. Larger primes contribute $O(1/M)$ per index since $n\le(M+1)^2$. Markov's inequality leaves $\gg M$ indices. Since $\varphi(v)/v\ge\exp(-2s(v))$, all retained outputs lie in $[cx,x/2]$ for an absolute $c>0$, and are $-1\bmod Q$.

Let $w_k$ be the indicator of (4), and set
$$
 a_t=\sum_{k:F_n(k)=t}w_k,\qquad A=\sum_{t\le x} a_t\asymp M.
$$
One has $a_t\le\tau(t+1)=x^{o(1)}$ by $k\mid t+1$. With the von Mangoldt function $\Lambda$, the proposition gives
$$
 \sum_{t\le x}a_t\Lambda(t)
 =\sum_{p\le x}a_p\log p+O_B(M/L^B)
 \tag{5}
$$
for any fixed $B$. One may further remove the indices in the covering set for powers from Section 1, preserving $A\asymp M$ and making (5) exact with zero error. Use this last version in what follows. This removal does not require recognizing primes among the outputs. Squarefreeness of all remaining outputs does not follow.

Here is one choice of a dense comparison $b$ that preserves the logarithmic moment. For each $t$ of positive weight take uniform probability measures on integers $v\equiv -1\bmod Q$ in $[t/2,t)$ and $(t,2t]$. Mix these two measures so that the mean of $\log v$ equals $\log t$. This is possible by the strict inequalities on either side. Both mixing coefficients are bounded away from zero uniformly, since a fixed positive fraction of each interval lies a fixed relative distance from $t$ and $Q=\exp(O(y))=(\log x)^{o(1)}$. Sum the resulting probabilities with weights $a_t$ to define $b_v$. Then
$$
 \sum b_v=A,\quad \sum b_v\log v=\sum a_t\log t,\quad
 b_v\ll QA/x,\quad
 \sum b_v\Lambda(v)= A H_Q+O_D(A/\log^D x),\quad H_Q=Q/\varphi(Q).
 \tag{6}
$$
The last estimate holds for every fixed $D>0$ by Siegel–Walfisz in these intervals of length $\asymp x$. In particular $H_Q\asymp\log y$ by Mertens' theorem.

Let $h=a-b$. The identity $\Lambda=\mu*\log$ gives
$$
 \mathcal E=\sum_{\substack{uv\le x\\u>y,\ v>y}}\mu(u)\log v\,h_{uv},
 \qquad \sum_{p\le x}a_p\log p=\sum b_t\Lambda(t)+\mathcal E .
 \tag{7}
$$
Indeed $u=1$ cancels by the matched logarithmic moment, $v=1$ contributes zero, and all other contributing factors exceed $y$. Thus only composite arguments enter $\mathcal E$. A sufficient one-sided bound for large $n$ is
$$
 \mathcal E\ge -A H_Q + A/(\log x)^D
 \tag{8}
$$
for any one fixed $D>0$, by using a larger exponent in (6). With the exact center, $\mathcal E>-\sum b_t\Lambda(t)$ is necessary and sufficient for a prime among the retained outputs. Equations (7) and (8) locate a signed cancellation problem. No such lower bound has been proved here.


## 3. What the asymptotic sieve requires

In [Friedlander–Iwaniec, *Asymptotic sieve for primes*, pp. 1041–44](https://arxiv.org/pdf/math/9811186#page=1), use $A(t)=\sum_{j\le t}a_j$ and $A_d(t)=\sum_{j\le t,\ d\mid j}a_j$. Theorem 1 takes nonnegative squarefree-supported weights. Here is the checklist for applying it to a fixed-input family with uniform constants.

* Equation (1.4) asks for $A(x)\gg A(\sqrt x)\log^2 x$. This holds since the weights in (4) are supported above $cx$. The squarefree-support condition (1.16) would require a further restriction.
* Equation (1.6) asks for $A_d(x)\ll\tau(d)^8A(x)/d$ for $d\le x^{1/3}$. No such estimate has been proved for these weights. With integer weights it would force $A_p(x)=0$ for primes $x^{0.27}<p\le x^{0.32}$.
* Equations (1.7)–(1.9) write $A_d(t)=g(d)A(t)+r_d(t)$ with multiplicative $g$, $0\le g(p)<1$, $g(p)\ll 1/p$, and $\sum_{p\le v}g(p)=\log\log v+c_g+O(\log^{-10}v)$. With $x^{2/3}<D<x$, (R) requires $\sum_{d\le D}\mu^2(d)|r_d(t)|\le A(x)(\log x)^{-2^{22}}$ for every $t\le x$.
* Condition (B), with (B1)–(B3), asks for
$$
 \sum_u\left|\sum_{\substack{N<v\le2N\\uv\le x}}
 \mu(uv)\left(\sum_{\substack{d\mid v\\d\le C}}\mu(d)\right)a_{uv}\right|
 \le A(x)(\log x)^{-2^{22}}
$$
for $1\le C\le x/D$ and $\sqrt D/\Delta<N<\sqrt x/\delta$, with $\delta,\Delta\ge2$. The conclusion (1.17) has relative error $O_g(\log\delta/\log\Delta)$ and main term $A(x)\prod_p (1-g(p))/(1-1/p)$. The absolute value surrounds the inner sum. This fixed Möbius coefficient is important. The estimate has not been established for the present sequence.

[Pages 1046–47](https://arxiv.org/pdf/math/9811186#page=6) give sufficient variants (R′), (B′) with additional $\tau_5$ weights on the outer sums and logarithmic saving of exponent 3. [Theorem 2, p. 1059](https://arxiv.org/pdf/math/9811186#page=19), handles general support, requiring (9.1) $0\le g(p^2)\le g(p)$, $g(p^2)\ll p^{-2}$, (9.2) $\sum a_j^2\le x^{-2/3} A(x)^2$, and (R3) $\sum_{d<DL_0^2,\ d\ {\rm cubefree}}|r_d(t)|\le A(x)L_0^{-2}$ for $L_0=(\log x)^{2^{24}}$, along with (1.4), (1.6), (1.8)–(1.9), (R1) and the bilinear hypotheses. [Theorem 3, p. 1063](https://arxiv.org/pdf/math/9811186#page=23), allows (B*) instead of (B), restricting $v$ to integers free of prime divisors below some $2\le P\le\Delta^{1/(2^{35}\log\log x)}$ and requiring saving of exponent $2^{26}$.

Two independent obstructions settle the direct applicability question.

1. The support has size at most $M=x^{1/4}$, so Cauchy gives $\sum a_j^2\ge A^2/M$. This contradicts both (9.2) and even the weaker sufficient (9.3) with right side $x^{-1}A^2\sqrt D$.
2. In $x^{0.27}<p\le x^{0.32}$ at most $3M$ primes can divide any supported output, since each output is $\le x$. The other primes together have $g$-mass $\log(0.32/0.27)+o(1)$ by (1.8)–(1.9) with uniform error, since the touched primes have mass $O(M x^{-0.27})$. Thus already at $t=x$ the absolute remainder sum is $\gg A$. This contradicts (R), (R′) and (R3), even for real weights and after any further restriction retaining positive total mass. For the weights in (4), each fixed prime is eventually excluded by $Q$, which also precludes a single fixed $g$ with (R) and (1.9).

The support obstruction does not depend on a conjectured density for the sequence. Nor does it assert that (B) by itself is false.

### How the polynomial application works

[Friedlander–Iwaniec, *The polynomial $X^2+Y^4$ captures its primes*, Theorem 1, p. 946](https://arxiv.org/pdf/math/9811185#page=2), uses two independent coordinates. The mass with signs in (3.18) is $4\kappa x^{3/4}+O(x^{1/2})$. The congruence analysis in [§3, pp. 955–62](https://arxiv.org/pdf/math/9811185#page=11) uses quadratic roots of $-1$ and large-sieve estimates in Lemmas 3.1–3.3. Proposition 3.5 proves an absolute cubefree remainder bound $\ll D^{1/4}x^{9/16+\epsilon}$, a power saving at $D=x^{3/4-\eta}$ when $0<\epsilon<\eta/4$. [Proposition 4.1, p. 963](https://arxiv.org/pdf/math/9811185#page=19), supplies the bilinear estimate with arbitrary logarithmic saving for $x^{1/4+\eta}<N<x^{1/2}\log^{-B}x$ and $C\le N^{1-\eta}$, taking $B$ sufficiently large.

In [§5, pp. 966–70](https://arxiv.org/pdf/math/9811185#page=22), factorization as a Gaussian norm converts a divisor into a Gaussian factor. The square-coordinate constraint becomes a bilinear expression in the two sets of coordinates. After Cauchy, a determinant controls the lattice problem, leading to the subsequent estimates with Jacobi symbols. For (4) every output is $3\bmod4$, precluding any representation as a sum of two squares. More generally, $n-k^2$ is prescribed once $k$ is fixed. No analogous two-coordinate factorization has been established. Squaring a divisor sum here gives correlations between outputs sharing a divisor. For example the exact dispersion identity for any real $h$ is
$$
 \sum_{d\le D}\left|\sum_{d\mid t}h_t\right|^2
 =\sum_{s,t}h_sh_t\sum_{\substack{d\le D\\d\mid(s,t)}}1 .
$$
For $h=a$ and $D\ge1$ the diagonal alone is at least $\sum a_t^2\ge A^2/M$. Recovering small signed errors would require control of off-diagonal and comparison terms as well.

## 4. Other decompositions and a bilinear obstruction

For a function $f$ write $f_{\le z}=f\,{\bf1}_{[1,z]}$ and $f_{>z}=f-f_{\le z}$. [Vaughan's identity, Tao, Lemma 18](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/) is
$$
 \Lambda=\mu_{\le U}*\log-\mu_{\le U}*1*\Lambda_{\le V}
       +\Lambda_{\le V}+\mu_{>U}*1*\Lambda_{>V}.
$$
At $U=V=y$, only the unit of $\mu_{\le U}$ contributes on the present support, and $\Lambda_{\le V}$ vanishes on all divisors. After comparison the first term cancels and the last is exactly (7). Larger cutoffs lead to restricted divisor sums and bilinear sums with specific coefficients. For the Heath-Brown identity, set $z=x^{1/J}$ and $G=\mu_{\le z}*1$. The $J$-fold convolution power of $\mathbf1_{\{1\}}-G$ vanishes through $x$. Expanding it and convolving with $\Lambda$ gives, for $t\le x$,
$$
 \Lambda(t)=\sum_{j=1}^J(-1)^{j-1}\binom Jj
   \big(\mu_{\le z}^{*j}*1^{*(j-1)}*\log\big)(t).
$$
Here $1^{*0}$ denotes the convolution identity. These identities produce structured coefficients. Arbitrary coefficients of the same size would impose an impossible condition, as follows.

[Ford–Maynard, *On the theory of prime-producing sieves*, pp. 1–2, (I) and (II)](https://arxiv.org/pdf/2407.14368#page=2), record a common form of the Type I and Type II inputs for comparison sieves, including the setting for Harman's sieve. On $X/2<uv\le X$, normalize weights to mass of order $X$. Type I sums absolute interval discrepancies over $u\le X^\gamma$ with divisor weights. Type II asks for a bound $X/\log^B X$ against **all** $\alpha_u\beta_v$ with $|\alpha_u|\le\tau(u)^B$, $|\beta_v|\le\tau(v)^B$, on $(X/2)^\theta<u\le X^{\theta+\nu}$, $0\le\theta<1/2$, $\nu>0$. For (6) and (7) this last input fails in every such fixed range, already for coefficients in $\{0,1\}$.

Indeed take $0<\eta<1/2$ strictly between $\theta$ and $\theta+\nu$. On $x^\eta<u\le2x^\eta$ take $\alpha_u=\mathbf1_{(u,Q)=1}$, zero elsewhere. In each interval used in (6), the proportion of the residue class divisible by such a $u$ is $1/u+O(Q/x)$ by the Chinese remainder theorem. Inclusion-exclusion gives
$$
 \sum_{u,v}\alpha_u b_{uv}\gg A/H_Q
$$
since the reciprocal sum of these $u$ is $(\log 2)/H_Q+O(\tau(Q)/x^\eta)$. Now let $\beta_v=0$ when any selected $u$ has $a_{uv}>0$, and let $\beta_v=1$ otherwise. At most $Mx^{o(1)}$ values are removed, by the divisor bound on each output. This removes all $a$-mass and $O(Mx^{o(1)}x^\eta QA/x)=o(A/H_Q)$ of the comparison sum. The discrepancy has size $\gg A/H_Q$. The support $[cx/2,x]$ is covered by boundedly many disjoint dyadic intervals up to endpoints, so the same lower bound up to a constant holds on one $X/2<uv\le X$, $X\asymp x$. The chosen $u$ lie inside the Type II range there. Scaling by $X/A$ contradicts any fixed positive logarithmic saving. The same argument with the selected $u$ restricted to primes in a fixed power interval strictly above $x^{1/4}$ and below $x^\gamma$, discarding the $O(M)$ touched primes, also rules out Type I for $\gamma>1/4$ by the absolute discrepancies at these moduli. In this last argument no $\beta$ is needed.

For Buchstab's identity let $P^-(1)=\infty$, $S_d(z)=\sum_{P^-(v)\ge z}a_{dv}$. Separating the least prime gives
$$
 S_d(w)=S_d(z)-\sum_{z\le p<w} S_{dp}(p)\qquad(z<w).
$$
At $d=1$ and $w=\sqrt x$, this counts exactly the primes in the support for large $x$. Harman-type lower bounds can drop nonnegative terms at suitable steps of an iterated expansion. This alone gives no estimate of the loss from the discarded regions. For instance after sifting to $x^{1/3}$ every composite survivor has exactly two prime factors, and prime detection requires separating their mass. The obstruction just proved concerns a particular uniform comparison hypothesis. It leaves open cancellation for specific arithmetic coefficients such as those in (7).

## 5. What distribution of totients supplies

[Pollack–Singha Roy, Theorem 1.2, p. 2](https://arxiv.org/pdf/2303.14600#page=2), gives weak equidistribution for $\varphi(j)$ over $j\le T$ in reduced classes modulo $q\le(\log T)^K$ coprime to $6$. [Their quantitative Theorem 1.3, p. 3](https://arxiv.org/pdf/2402.16266#page=3), centers the count at
$$
 \frac1{\varphi(q)}\#\{j\le T\mid(\varphi(j),q)=1\}.
$$
The restriction to reduced classes is essential since tiny primes divide most totients. For $d\mid F_n(k)$, the precise congruence requires $(k\varphi(k),d)=1$ and
$$
 \varphi(n-k^2)\equiv (k\varphi(k))^{-1}\pmod d.
$$
At fixed $n$ the arguments form a quadratic sequence of length $\asymp\sqrt n$, and the target class depends on the index. Neither theorem controls this sampling or gives the required signed large-divisor errors.

If $n$ is prime, $k^2$ and $m$ are coprime, so any successful output $p$ has $p+1=\varphi(k^2m)$. Thus prime values of the shifted totient are a necessary consequence already on these inputs. The [earlier argument](https://github.com/PythonProgrammer77/open-math-agents/blob/c7b940b8ed129f9e7205ba983e772a122bdc1dc0/research/oeis-a233542/analysis/shifted.md) quantifies the required number of distinct primes. A result counting shifted totients in aggregate would still need to address the constraint $k^2+m=n$. The [earlier density bound](https://github.com/PythonProgrammer77/open-math-agents/blob/c7b940b8ed129f9e7205ba983e772a122bdc1dc0/research/oeis-a233542/analysis/density.md) is an upper bound averaged over inputs. Neither supplies a uniform lower bound in (7).

