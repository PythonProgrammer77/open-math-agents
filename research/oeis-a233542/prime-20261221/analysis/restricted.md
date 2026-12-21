# An unconditional sixth moment with the actual arithmetic weights

Use the notation of [the sixth-moment reduction](graph.md), with $X<n\le2X$, $M=\sqrt X$, $L=\log\log M$. Fix $2/3<\beta<1$. The indices satisfy
$$
 M/4\le k=pt\le M/2,\qquad p>M^\beta,\qquad
 p\equiv5\bmod12,\qquad p\text{ prime}.
$$
The arguments also allow $p\equiv2\bmod3$. Let $m=n-k^2$, $F=k\varphi(k)\varphi(m)-1$. Fix $0<\alpha<1/6$. Restrict the indices here to
$$
 P^+(m)>X^{1-\alpha},
 \tag{1}
$$
where $P^+$ denotes the largest prime factor. Let $R(n)$ count the restricted indices with $P^-(F)\ge X^{0.12}$, and $R_5(n)$ count those also satisfying $\Omega(F)\le5$. Here $P^-$ is the least prime factor and $\Omega$ counts prime factors with multiplicity.

## Theorem

Put $\lambda=M\log L/\log X$. For every integer $1\le h\le6$,
$$
 X\lambda^h\ll_\beta\sum_n R_5(n)^h
 \le\sum_n R(n)^h\ll X\lambda^h.
 \tag{2}
$$
There are $\gg_\beta X$ inputs with $R_5(n)\gg_\beta\lambda$. All the lower bounds still hold when $M^a\le t\le M^b$ is required for any fixed $0<a<b<1-\beta$, with constants now also depending on $a,b$. Throughout this note implicit constants may depend on $\alpha$. The lower bounds can also impose $(k,n)=1$.

In particular the actual prime weights and von Mangoldt weights on the restricted set satisfy
$$
 \sum_n\left(\sum_{k\ {\rm restricted}}(\log F){\bf1}_{F\ {\rm prime}}\right)^6
 \le\sum_n\left(\sum_{k\ {\rm restricted}}\Lambda(F)\right)^6
 \ll X(M\log L)^6 .
 \tag{3}
$$
Indeed all prime powers with base at least $X^{0.12}$ are included in $R(n)$. For the others use $F\ll M^4$, so there are at most $O(X^{0.12}\log X)$ possible powers with such small base. Each value allows $M^{o(1)}$ possible $k$ by $k\mid F+1$. Their total weight per $n$ is $O(M^{0.24+o(1)})$.

The factor $X$ on the right of (3) is the length of the interval of inputs. To obtain uniformity via a centered sixth moment would require saving this entire factor and more after centering. Also (1) excludes every sufficiently large square input since then $m=(\sqrt n-k)(\sqrt n+k)$ has all prime factors below $2M$. Consequently (2) is a distribution result for actual outputs with a specified large factor in the argument of one totient. A uniform positive lower bound on this restricted family is false.

## Bounding the factorial moments

Set $Z=2X^\alpha$. Each restricted representation has
$$
 m=cq,\qquad c\le Z,\qquad q>X^{1-\alpha}\text{ prime},\qquad
 F=A(q-1)-1,\quad A=k\varphi(k)\varphi(c).
$$
The cofactor $c$ is uniquely determined and $q\nmid c$. For $h\le6$, count ordered distinct $k_1,\dots,k_h$ with cofactors $c_1,\dots,c_h$. For the upper bound allow every integer $k_i$ in the interval, setting aside the factorization $k_i=p_it_i$. The congruences
$$
 n\equiv k_i^2\bmod c_i
$$
require compatibility $k_i^2\equiv k_j^2\bmod (c_i,c_j)$ for all $i,j$. When compatible they give a single progression of step $d=[c_1,\ldots,c_h]$, the least common multiple. Its parameter ranges over an interval of length $V=X/d\ge 2^{-6}X^{1-6\alpha}$ for sufficiently large $X$.

Sieve the $2h$ integer affine forms in this parameter given by
$$
 Q_i=(n-k_i^2)/c_i,\qquad A_i(Q_i-1)-1,\qquad
 A_i=k_i\varphi(k_i)\varphi(c_i).
$$
All must avoid prime divisors through $z=V^{1/1280}$. Let $\nu(r)$ count the roots of their product modulo the prime $r$. If $\nu(r)=r$ through the cutoff there are no survivors. Otherwise the number of survivors is
$$
 \ll_h \frac{V}{(\log X)^{2h}}\,
 \mathfrak S,\qquad
 \mathfrak S=\prod_{r\le z}
    \frac{1-\nu(r)/r}{(1-1/r)^{2h}}.
 \tag{4}
$$
For details, use [the elementary Selberg proof, Section 2](https://github.com/PythonProgrammer77/open-math-agents/blob/c7b940b8ed129f9e7205ba983e772a122bdc1dc0/research/oeis-a233542/analysis/density.md) with divisor bound $R_0=V^{1/10}$ and $z=R_0^{1/128}$. Discard roots with $\nu(r)=0$ from the sieve. The count modulo each squarefree $f$ has error at most $\prod_{r\mid f}\nu(r)\le f$ by the Chinese remainder theorem, hence the same quadratic form error $O(R_0^6)$. The random divisor used to truncate that form has expected logarithm at most $2h\sum_{r\le z}(\log r)/r\le4h\log z<(\log R_0)/2$, so the bound is $O(V\prod_{r\le z}(1-\nu(r)/r)+V^{0.6})$. The nonzero product is $\gg_h(\log z)^{-2h}$ by comparison with $1-2h/r$ above $2h$ and Mertens' theorem, which absorbs the error.

Put $\Delta_{ij}=k_i^2-k_j^2$, and define
$$
 \begin{aligned}
 D_0 &=\prod_i c_i\prod_{i<j}\Delta_{ij},\\
 D_1 &=\prod_i A_i(A_i+1)
       \prod_{i\ne j}[A_i(\Delta_{ij}+c_i)+c_i]\\
     &\qquad{}\cdot\prod_{i<j}
       [A_iA_j(\Delta_{ij}+c_i-c_j)+c_iA_j-c_jA_i].
 \end{aligned}
$$
Each is nonzero and polynomially bounded in $X$. Indeed in the original $n$ coordinate the roots are $k_i^2$ and $k_i^2+c_i+c_i/A_i$, all distinct because $|\Delta_{ij}|\ge M/2$ and $2Z=o(M)$. When $r\nmid D_0D_1$ the progression step is invertible and all roots remain distinct. When $r\nmid D_0$ the $h$ roots from $Q_i$ remain distinct. For $r\mid D_0$ use the trivial loss $(1-1/r)^{-2h}$. The loss away from $D_0$ is at most $(1-1/r)^{-h}$ for $r\mid D_1$, and the other factors are at most 1. With $B_0=L^{60}$ and $H_{>B_0}(v)=\prod_{r\mid v,\ r>B_0}(1-1/r)^{-1}$,
$$
 \mathfrak S\ll_h (\log L)^h H(|D_0|)^{2h}H_{>B_0}(|D_1|)^h.
 \tag{5}
$$
Here the primes through $B_0$ outside $D_0$ cost $O((\log B_0)^h)$ by Mertens' theorem.

### The least common multiple and compatibility

Take independent uniform $k_i$ on the full central interval and independent $c_i\le Z$ with weights $1/(c_i h_Z)$, $h_Z=\sum_{j\le Z}1/j$. Set
$$
 G=\frac{\prod_i c_i}{[c_1,\ldots,c_h]},\qquad
 \mathcal C=\{\text{compatible congruences}\}.
$$
We claim
$$
 \mathbb E\big[{\bf1}_{\mathcal C}G^{4/3}\big]\ll_h1.
 \tag{6}
$$
For fixed cofactors, consider primes $r$ in at least two of the $c_i$. Write $e_i=v_r(c_i)$, $e=\max_i e_i$ and $g=\sum e_i-e\ge1$. The exponent of $r$ in $G$ is $g$. Choose a pivot $k_i$ having $e_i=e$. For uniform residues of the $k_j$ modulo $r^{e_j}$, the probability of compatibility at $r$ is at most $4^{h-1}r^{-g/2}$. In fact given the pivot, each other residue must be a root of its square, with at most $4r^{e_j/2}$ choices modulo $r^{e_j}$ by the local root argument in [the fixed-input estimate](local.md). Multiply these probabilities over shared primes by the Chinese remainder theorem. For actual interval sampling the whole product loses at most a constant factor depending on $h$, since each total coordinate modulus is at most $c_i\le Z=o(M)$ and every class has probability at most twice its uniform residue probability.

To sum over possible lists of shared primes and exponent vectors, the probability of the specified divisibilities in the $c_i$ is at most $\prod_r r^{-\sum_i e_i}$ by harmonic sampling. The exact exponent pattern has no larger probability. The resulting upper bound for (6) is at most a constant times
$$
 \prod_r\left(1+4^{h-1}
 \sum_{\substack{e_1,\ldots,e_h\ge0\\g=\sum e_i-\max e_i\ge1}}
 r^{-e-g/6}\right)<\infty.
$$
For fixed maximum $e\ge1$ the number of vectors is at most $(e+1)^h$, so the inner sum is $O_h(r^{-7/6})$. No coprimality condition on $k,n$ is needed in this upper bound.

### Averaging the other local factors

In the next estimates set the integrand to zero if any two $k_i$ agree. For every fixed $C>0$,
$$
 \mathbb E H(|D_0|)^C\ll_{C,h}1.
 \tag{7}
$$
Indeed $D_0$ is a product of the $c_i$ and the $k_i\pm k_j$. For any such factor $v$ the probability of $s\mid v$ with $v\ne0$ is $O(1/s)$ by harmonic sampling or by counting one coordinate in a residue class with $s\le M$. Expanding $H(|v|)^C$ over squarefree divisors gives a convergent majorant proportional to $\prod_r(1+((1-1/r)^{-C}-1)/r)$. Apply Hölder to all the factors, using larger fixed exponents.

We also have
$$
 \mathbb E H_{>B_0}(|D_1|)^{8h}\ll_h1 .
 \tag{8}
$$
Set $U=(\log X)^2$. With probability $1-O_h(L/\log Z+1/U)$ every $c_i$ has a prime $t>U$ occurring exactly once. The complementary event for a cofactor is bounded by the harmonic masses of the $U$-smooth integers and of multiples of prime squares above $U$, divided by $h_Z$. Denote the good event by $\mathcal G$. For $B_0<r\le U$,
$$
 \Pr(r\mid D_1,\ \mathcal G,\ k_i\text{ all distinct})\ll_h L/r .
$$
First, $r\mid\prod c_i A_i$ has probability $O_h(L/r)$ since $r\mid\varphi(v)$ requires $r\mid v$ or a prime divisor of $v$ in the class $1\bmod r$. Use the [reciprocal-prime estimate (6)](https://github.com/PythonProgrammer77/open-math-agents/blob/c7b940b8ed129f9e7205ba983e772a122bdc1dc0/research/oeis-a233542/analysis/density.md), valid for any residue and primes above $r$. Off that event write $c_i=c_i't$, $A_i=C_i(t-1)$ with $C_i=k_i\varphi(k_i)\varphi(c_i')$ and $t>U$ prime occurring exactly once in $c_i$. For fixed other variables, the factor $A_i+1$ is linear in $t$ with nonzero leading coefficient. The factor indexed by $i\ne j$ in the ordered product for $D_1$ is quadratic with leading coefficient $C_i c_i'$, and the factor indexed by $i<j$ is quadratic with leading coefficient $C_i c_i'A_j$. These are nonzero modulo $r$. At most two residue classes of $t$ per factor are needed, of total reciprocal weight $O(L/r)$. Sum over $c_i'\le Z$ with weight $1/(c_i'h_Z)$, allowing all possible choices of $t$.

Pointwise $H_*:=H_{>B_0}(|D_1|)\ll_h L$ since $|D_1|\le X^{O_h(1)}$. Using $1-H_*^{-8h}\le8h\sum_{r>B_0,\ r\mid D_1}1/r$, and the bound $O_h(\log X/U)$ for the part beyond $U$, gives
$$
 \mathbb E H_*^{8h}
 \ll_h 1+L^{8h}
  \left(\frac{\log X}{U}+\frac{L}{B_0}+\frac{L}{\log Z}+\frac1U\right)
 \ll_h1
$$
for $h\le6$. This proves (8).

Hölder with exponents $4/3,8,8$ applied to (5)–(8) yields $\mathbb E[{\bf1}_{\mathcal C}G\mathfrak S]\ll_h(\log L)^h$ on distinct $k_i$. Since $V=XG/\prod c_i$, multiplying (4) by the counting factors gives
$$
 \sum_n R(n)(R(n)-1)\cdots(R(n)-h+1)
 \ll_h \frac{XM^h h_Z^h(\log L)^h}{(\log X)^{2h}}\ll_h X\lambda^h.
$$
Summing factorial moments of orders through $h$ gives the same bound for the ordinary moment, as $\lambda\to\infty$.

## Producing enough almost primes in the same restricted family

Take $Z_0=X^{\min(0.01,\alpha)}$ and use $\sqrt{Z_0}\le c\le Z_0/2$, $T=X/c$, $T<q\le5T/4$. Then $X<n=k^2+cq<2X$, $q>X^{1-\alpha}$, and $q>k$. The direct linear sieve and Richert weighting give, uniformly for these $k,c$,
$$
 \#\{q\text{ prime in the interval}\mid P^-(F)\ge X^{0.12},\
                 \Omega(F)\le5\}\gg \frac{T H(A)}{\log^2 X}.
 \tag{9}
$$
Here are the parameters and normalization for this interval, to check the slight change in location. Use $D=X^{0.49}$, $z=D^{1/4}$, $y=D^{1/1.01}$ for the direct sieve, so $D\le T^{1/2-\epsilon}$ with fixed $\epsilon>0$ and $F<X^2$. For a prime $r$ the local density is $g(r)=1/(r-1)$ if $r\nmid A(A+1)$, and zero otherwise. Indeed $A(q-1)-1\equiv0\bmod r$ selects a reduced class precisely at active primes, for the sieve range below $q$. With $P=\int_T^{5T/4}du/\log u$ and $V(v)=\prod_{r<v}(1-g(r))$, the [Bombieri–Vinogradov theorem, Theorem 17](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/) makes the sum of absolute progression remainders through $D$ at most $O_J(T/\log^J X)$ for every fixed $J$, by partial summation and removing prime powers. Uniformly for $v$ between fixed powers of $X$, Mertens' theorem gives
$$
 V(v)=(1+o(1))\frac{e^{-\gamma}\mathfrak S(A(A+1))}{\log v}
$$
with $\mathfrak S$ as in [the local estimate](local.md). The active factor after normalization is $1-1/(r-1)^2$, and $2$ is inactive. The product is $\asymp H(A(A+1))/\log v$.

The [linear sieve, Theorem 2 and (10)–(11)](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/) applies uniformly if inactive primes are supplied with independent artificial bad events of probability $1/r$. Formally take a finite product with the corresponding Bernoulli spaces using their probability weights. For each squarefree divisor split into actual and artificial factors $d_1d_0$, the new remainder is $R_{d_1}/d_0$. Artificial primes below the sieve cutoff multiply the survivor count and the main term by the same product of $(1-1/r)$, which cancels. Unsifted primes through the level can likewise be given such marks if needed. The total error amplification is $O(\log^2 X)$ by Mertens' theorem.

For $B=P V(z)2e^\gamma/4$, the lower bound on the count with $P^-(F)\ge z$ is $(\log3-o(1))B$, by the lower sieve at parameter 4. For $z\le r<y$, bound the subcount with $r\mid F$ by the upper sieve at level $D/r$ with cutoff $(D/r)^{1/3}\le z$. Its main term is $(1+o(1))B g(r)/(1-\log r/\log D)$, since the parameter is 3. The remainders sum after weighting by $0\le w_r\le1$ within the preceding error bounds up to constants, as the moduli $rd\le D$ have bounded multiplicity with $r\ge z$.

Subtract the subcounts with weights $(1-\log r/\log y)/\xi$, where $\xi=6-2(1.01)/0.49>1.4$. Except for $r^2\mid F$ with $z\le r<y$, the resulting weight is at most zero when $\Omega(F)>5$ since $F<X^2$. Indeed the sum before division by $\xi$ is then at least $6-\log F/\log y$. The square exceptions cost $O(T/z+y)=o(B)$ by counting one residue modulo $r^2$ when $r\nmid A$. Each weight is at most 1. By Mertens' theorem, using $g(r)\le1/(r-1)$, the resulting lower bound divided by $B$ is at least
$$
 \log3-\frac1{\xi}\int_{1/4}^{1/1.01}
         \frac{1-1.01u}{u(1-u)}\,du-o(1)
 \ge\log3-\frac{\log4}{\xi}-o(1)>0.
$$
This proves (9).

Choose $t$ in the indicated shorter range and choose $k$ uniformly from the resulting $pt$ indices. Independently choose $c$ with weights proportional to $1/c$ in the stated interval. Since $p>Z_0$, $(c,k)=1$ is equivalent to $(c,t)=1$. A positive proportion of this product measure satisfies the latter condition. Indeed for each fixed prime $r$, the probability of $r\mid c$ tends to $1/r$ by harmonic summation. The same holds for $r\mid t$ by summing the uniform progression asymptotic in [the graph argument](graph.md) over multiples of $r$ in place of all $t$. The two probabilities are $O_{a,b}(1/r)$ uniformly in $r$, by comparison with harmonic mass. Thus the union bound for a common prime is at most $\sum_{r\ {\rm prime}}1/r^2+o(1)<1$, by dominated convergence.

Also $H(\varphi(c))\gg\log L$ except on $o(1)$ harmonic mass. Apply [Pollack and Pomerance, Lemmas 3 and 4](https://math.dartmouth.edu/~carlp/ppp7.pdf#page=2) on dyadic intervals between $\sqrt{Z_0}$ and $Z_0$ to show all primes through $L/(2\log L)$ divide $\varphi(c)$ with these exceptions. Hence $H(A)\gg\log L$ on the retained part. Summing (9) with the coprimality condition and using the harmonic mass $\asymp\log X$ of the cofactor interval gives $\sum_n R_5(n)\gg X\lambda$. Hölder implies the lower moment bounds in (2). The upper second moment and Cauchy–Schwarz applied on $R_5(n)\ge c\lambda$ for small $c>0$ give $\gg X$ inputs there.

Thus the large-prime-factor restriction allows genuine averaged estimates, including a sixth moment on the scale of the local benchmark per input. It leaves both the signed cancellation and the exceptionally structured inputs of the original question unresolved.
