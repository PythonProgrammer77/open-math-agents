# Positive proportions for almost-prime variants of A233542

Write $F_n(k)=\varphi(k^2)\varphi(n-k^2)-1$ for $0<k^2<n$. We count $k>0$ with $F_n(k)>1$, at most $R$ prime factors counted with multiplicity, and no prime factor below $X^{0.12}$. For $R=2$ this permits primes and products of two large primes. Whether every $n>5$ has a prime output remains open.

## Theorem

Use iterated natural logarithms $\log_j$. For each row, for every sufficiently large $X$, at least $cX$ integers $X/2<n\le X$ have at least $cM$ such indices in $[K,2K]$, for some absolute $c>0$. Each row is a separate assertion.

| $R$ | $K$ | $M$ |
|---|---|---|
| 2 | $(\log X)^2/(\log_2 X\log_4 X)$ | $1$ |
| 2 | $(\log X)^3$ | $\log X\log_2 X\log_4 X$ |
| 3 | $X^{1/8}/4$ | $K\log_3 X/\log X$ |
| 5 | $\sqrt X/4$ | $K\log_3 X/\log X$ |

In particular a set of positive lower density has an index $k\ll(\log n)^2/(\log_2 n\log_4 n)$ with $F_n(k)$ prime or semiprime and least prime factor at least $n^{0.12}$. These conclusions persist if we also require $\gcd(k,n)=1$, so $F_n(k)+1$ is a single totient $\varphi(k^2(n-k^2))$.

The argument combines a one-dimensional weighted sieve in a large prime variable with an upper sieve on pairs of distinct indices. The two-prime bound uses [Chen's switching argument as presented by Tao](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/). The changing coefficient and the averaging over pairs of indices need separate estimates here.

## Setup and first moment

Let $Z=(\log X)^{1/2}$ in the first two rows and $Z=X^{1/100}$ in the last two. Write $L=\log_2 K$. Thus in every row
$$
 M\asymp K(\log Z)(\log L)/(\log X)^2,\qquad M\ge 1.
$$
Consider integers $K\le k\le2K$ and $1\le a\le Z$. Put
$$
 T=X/a,\quad A=\varphi(k^2)\varphi(a),\quad
 T/2<p\le3T/4,\quad n=k^2+ap,\quad F=A(p-1)-1,
$$
where $p$ is prime. We have $X/2<n\le X$ and $p>\max(a,k)$. In particular $F=F_n(k)$, and for fixed $n,k$ there is at most one such $(a,p)$ since $p$ is the largest prime divisor of $n-k^2$.

Write $H(b)=b/\varphi(b)$ for positive integers $b$. The first ingredient, proved below, is the uniform lower bound
$$
 \#\{p\text{ in the stated interval}\mid
     \Omega(F)\le R,\ P^-(F)\ge X^{0.12}\}
 \gg \frac{T H(A)}{(\log X)^2}.
 \tag{1}
$$
Here $\Omega$ counts prime factors with multiplicity and $P^-$ denotes the least prime divisor.

For all but $o(K)$ of these $k$, every prime $r\le L/(2\log L)$ divides $\varphi(k)$. Indeed [Pollack and Pomerance, Lemmas 3 and 4](https://math.dartmouth.edu/~carlp/ppp7.pdf#page=2) bound the proportion up to $2K$ missing a given $r$ by $O(\exp(-L/(r-1)))$, by excluding prime divisors $1\bmod r$. Sum over $r$ in this range. The product of $(1-1/r)^{-1}$ through this cutoff dominates the corresponding harmonic sum, so $H(A)\gg\log L$ for these $k$.

We can retain only pairs with $(a,k)=1$. Indeed the harmonic weight $\sum_{a\le Z}1/a$ times the number of $k$ loses a proportion at most
$$
 \sum_{r\le Z,\ r\ \mathrm{prime}}\left(\frac1r+O(K^{-1})\right)\frac1r
 \le \sum_{j\ge2}1/j^2+o(1)<1
$$
by excluding any common prime divisor. Discarding the exceptional $k$ costs a further $o(1)$ proportion. With this restriction let $N(n)$ count the indicated indices coming from our construction. Then
$$
 \sum_{X/2<n\le X} N(n)\gg XM.
 \tag{2}
$$

## A uniform linear sieve with primorial factors

We give details on the normalization. Use [Tao's linear sieve, Theorem 2 and formulas (10)–(11)](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/). Here the weights are nonnegative, the count in each intersection of bad events for squarefree $d\le D$ is $P g(d)+R_d$, and $g$ is multiplicative. At cutoff $z=D^{1/s}$ and fixed $s>1$ the lower or upper main term is
$$
 P\prod_{r<z}(1-g(r))
$$
times $f(s)-o(1)$ or $F_{\rm up}(s)+o(1)$ respectively, with additive error $O(\sum |R_d|)$ over squarefree divisors of the sieving product through level $D$. The formulas we use are $f(4)=2e^\gamma(\log 3)/4$ and $F_{\rm up}(s)=2e^\gamma/s$ for $s=2,3$.

The stated version assumes $g(r)=1/r+O(1/r^2)$ and $g(r)\le1-c_0$ uniformly. In our applications $g(r)$ is either $1/r$ or $1/(r-1)$ at active primes, always at most $1/2$, and $0$ at inactive primes. Here is a way to invoke exactly that version. For each inactive prime below the cutoff replace its empty event by an independent mark of probability $1/r$. If intersections for every squarefree $d\le D$ are required, also assign such marks to every prime between the cutoff and $D$. These extra marks are never sifted. Formally, take the product of the weighted sample space with a finite product of Bernoulli spaces and enumerate the resulting points, retaining their weights. For $d=d_1d_0$ split into actual and marked factors the new remainder is $R_{d_1}/d_0$. The sifted count and main term both acquire precisely the same factor $\prod_{r\text{ inactive},\,r<z}(1-1/r)$. Dividing it out and summing over $d_0$ costs at most $O((\log X)^2)$ on the remainders by Mertens' theorem. This proves uniformity even for coefficients divisible by many small primes.

In the direct sieve $P=\int_{T/2}^{3T/4}dt/\log t$. For $r\nmid A(A+1)$ take $g(r)=1/(r-1)$. For the other primes take $g(r)=0$. All primes under consideration here are below $p$ so the equation $r\mid F$ is impossible at inactive primes and specifies a single reduced class of $p$ at active ones. The same assertion with density $1/\varphi(d)$ holds for squarefree active $d$ by the Chinese remainder theorem. For our choices $D\le T^{1/2-\epsilon}$ with some fixed $\epsilon>0$. The [Bombieri–Vinogradov theorem, Theorem 17](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/) gives
$$
 \sum_{d\le D\text{ active, squarefree}} |R_d|
 \ll_J T(\log X)^{-J}
$$
for any fixed $J$, uniformly in $A$. The unweighted prime-counting form follows by partial summation, removing prime powers at cost $O(D\sqrt T\log^2 T)$. Put
$$
 \sigma_A=\prod_{r\mid A(A+1)}(1-1/r)^{-1}
            \prod_{r\nmid A(A+1)}\left(1-\frac{1}{(r-1)^2}\right)
 \asymp H(A(A+1)).
$$
The second product is bounded away from zero because $2$ is inactive. For $v$ between fixed positive powers of $X$,
$$
 V_A(v)=\prod_{r<v}(1-g(r))
    =(1+o(1))\frac{e^{-\gamma}\sigma_A}{\log v}.
 \tag{3}
$$
This follows by factoring out the ordinary Mertens product. The omitted primes dividing $A(A+1)$ above $v$ number $O(1)$ since $A\le X^2$.

Set $z=D^{1/4}$ and $B=P V_A(z)\,2e^\gamma/4$. Thus $B\asymp T\sigma_A/(\log X)^2$. Let $S$ count primes $p$ in the interval with $P^-(F)\ge z$, and let $S_r$ additionally require $r\mid F$. The lower sieve gives
$$
 S\ge(\log 3-o(1))B.
 \tag{4}
$$
For $z\le r<D^\rho$ with fixed $\rho<1$, the upper sieve applied to $r\mid F$ has level $D/r$. Use the smaller cutoff $v_r=(D/r)^{1/3}\le z$, so $s=3$ is fixed. From (3) and $F_{\rm up}(3)=2e^\gamma/3$,
$$
 \sum_{z\le r< D^\rho} w_r S_r
 \le B\left(\sum_{z\le r< D^\rho}\frac{w_r g(r)}{1-\log r/\log D}+o(1)\right)
 \qquad(0\le w_r\le1).
 \tag{5}
$$
Here and below $r$ runs through primes. All cutoffs exceed fixed powers of $X$. The sieve errors after summing use $R_{rd}$ with $rd\le D$ and $d$ composed of primes below $v_r\le r$. Such $rd$ have bounded multiplicity even if we only use $r\ge D^{1/4}$. The logarithmic cost of the independent marks is absorbed by taking $J$ large. Mertens' theorem gives $\sum_{z\le r<D^\rho}g(r)=O(1)$, so the total relative $o(1)$ is uniform.

## Richert weights for the polynomial ranges

For $K=X^\kappa/4$ put $\beta=1+2\kappa$, $\theta=0.49$, $\eta=1.01$, $D=X^\theta$ and $y=D^{1/\eta}$. These parameters give $D\le T^{1/2-\epsilon}$, $z>X^{0.12}$, and $F\le X^\beta$. Set
$$
 \lambda=R+1-\beta\eta/\theta.
$$
For both $(R,\kappa)=(3,1/8),(5,1/2)$ we have $\lambda>1.4$. On the primes counted in $S$ use weight
$$
 1-\lambda^{-1}\sum_{\substack{z\le r<y\\r\mid F}}
                       (1-\log r/\log y).
$$
The only square exceptions needed are $r^2\mid F$ with $z\le r<y$. Their number is $O(T/z+y)=o(B)$ by counting a single residue modulo each $r^2$ when $r\nmid A$. Away from these exceptions the sum subtracted before division by $\lambda$ is at least $\Omega(F)-\log F/\log y$ because each omitted larger prime contributes a nonpositive term. The weight is always at most 1 and is nonpositive for $\Omega(F)>R$ outside the exceptions.

By (4), (5) and Mertens' theorem the weighted lower bound divided by $B$ is at least
$$
 \log 3-\frac1\lambda\int_{1/4}^{1/\eta}
                 \frac{1-\eta t}{t(1-t)}\,dt-o(1)
 \ \ge\ \log 3-\frac{\log 4}{\lambda}-o(1)>0.
$$
This proves (1) for the last two rows.

## Chen switching for the polylogarithmic ranges

Now $A\le(\log X)^8$. Put $Y=AT$, $\theta=1/2-\delta$ for a sufficiently small fixed $\delta>0$, $D=Y^\theta$, $z=D^{1/4}$ and $w=Y^{1/3}$. Since $\log Y\sim\log T\sim\log X$, the required level condition holds with $\epsilon=\delta/2$ and $z>X^{0.12}$ for $\delta<0.01$. Here
$$
 B=(1+o(1))\frac{2\sigma_A}{\theta}\frac{T/4}{(\log Y)^2}.
 \tag{6}
$$
Among the primes in $S$, let $C$ count those for which $F=q_1q_2q_3$ with primes $z\le q_1<w\le q_2\le q_3$. Since $F<Y=w^3$, each output with $\Omega(F)>2$ either has at least two prime factors below $w$ or is of the type counted by $C$. Repetitions below $w$ cost $O(T/z+w)=o(B)$ as before. The desired count is therefore at least
$$
 S-\tfrac12\sum_{z\le r<w} S_r-\tfrac12 C-o(B).
 \tag{7}
$$
The middle sum before multiplication by $1/2$ is bounded by (5) and Mertens' theorem by
$$
 B\left(\int_{1/4}^{1/(3\theta)}\frac{dt}{t(1-t)}+o(1)\right)
 =B(\log 6+O(\delta)+o(1)).
$$
We show that
$$
 C\le B(I_\theta+o(1)),\qquad
 I_\theta=\int_{\theta/4}^{1/3}\int_{1/3}^{(1-u)/2}
             \frac{dv\,du}{uv(1-u-v)}.
 \tag{8}
$$

### The triple sequence and its distribution

We switch from prime $p$ to $h=q_1q_2q_3$ and sieve $(h+A+1)/A$. First construct a nonnegative sequence $b_h$ majorizing the triple count, with a negligible error for repetitions. Discard $q_2=q_3$ at cost $O(Y/w+\sqrt Y)=o(B)$ by counting multiples of squares in $[1,Y]$. Allow both orders of the two large primes, with weight $1/2$. The product lies in
$$
 J=(Y/2-A-1,3Y/4-A-1].
$$
Partition the ranges $[z,w)$ and $[w,Y]$ into geometric intervals with ratio $1+1/\log Y$, truncating the final interval as necessary. Include all boxes of three such intervals whose product range meets $J$, with the first prime from $[z,w)$ and both others from $[w,Y]$. Count ordered prime triples in these boxes at $h$ with weight $1/2$, obtaining $b_h$. Its support lies in $[Y/2-O(Y/\log Y),3Y/4+O(Y/\log Y)]$, and $b_h\le 1$ by unique factorization. Its total mass $T_b$ obeys
$$
 T_b\le(I_\theta+o(1))\,\frac{Y/4}{\log Y}.
 \tag{9}
$$
Indeed for fixed $q_1,q_2$ write $u=\log q_1/\log Y$ and $v=\log q_2/\log Y$. The upper endpoint forces $v\le 2/3-u$. The prime number theorem bounds the number of possible $q_3$ in the enlarged interval by
$$
 \frac{(1+o(1))Y/4}{q_1 q_2(1-u-v)\log Y},
$$
uniformly since $Y/(q_1q_2)\ge Y^{1/3}$. Two applications of Mertens' theorem give half the integral over $\theta/4\le u\le1/3$, $1/3\le v\le2/3-u$. Symmetry $v\leftrightarrow1-u-v$ gives (9).

For every fixed $J_0>0$ we have
$$
 \sum_{q\le AD}\ \max_{(c,q)=1}
 \left|\sum_{h\equiv c\bmod q} b_h-\frac{T_b}{\varphi(q)}\right|
 \ll_{J_0}Y(\log Y)^{-J_0}.
 \tag{10}
$$
To check this use [the general Bombieri–Vinogradov theorem, Theorem 16](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/), box by box. Each box is a convolution of a two-prime product sequence and one prime interval. Their support bounds multiply to $O(Y)$ and each exceeds a fixed power of $Y$. The two-prime weights are bounded by 2, so both squared norms satisfy the required bounds. The prime interval has the Siegel–Walfisz property by subtraction of the usual prime estimates at its endpoints for moduli up to any fixed power of $\log Y$. Imposing coprimality to an auxiliary integer $\le Y$ removes at most $O(\log Y)$ primes. Beyond a sufficiently large logarithmic power, the trivial count in a residue class and $q/\varphi(q)\ll\log(2q)$ suffice for this property. The level $AD\le Y^{1/2-\delta/2}$ is allowed, and there are only $O((\log Y)^6)$ boxes. We use an arbitrarily large logarithmic saving for each.

The theorem centers the progression count by $\sum_{(h,q)=1}b_h/\varphi(q)$. Removing this coprimality restriction costs in total
$$
 \ll Y\sum_{q\le AD}\frac1{\varphi(q)}
             \sum_{\substack{r\mid q\\r\ge z}}\frac1r
 \ll Y(\log Y)^2/z,
$$
since every prime factor of $h$ is at least $z$. This proves (10), including moduli with repeated prime factors.

### The switched sieve and the constant

Restrict $h$ to $-1\bmod A$. The event $d\mid(h+A+1)/A$ selects the single residue $-A-1\bmod Ad$, which is reduced exactly when $(d,A+1)=1$. At $r\mid A+1$ the event is empty since all primes of $h$ exceed $A+1$. Thus for squarefree $d$ the switched sieve has mass $T_b/\varphi(A)$ and local densities
$$
 g_*(r)=
 \begin{cases}
  1/r & r\mid A,\\
  0 & r\mid A+1,\\
  1/(r-1) & r\nmid A(A+1).
 \end{cases}
$$
In particular $1/r$ arises from $\varphi(A)/\varphi(Ar)$ at $r\mid A$, including powers dividing $A$. For active $d$ the remainder is one of those in (10) at $q=Ad$ with no multiplicity. Since $A$ is polylogarithmic, this error stays $o(B)$ after the independent marks. Use the upper sieve at level $D$ and cutoff $v=D^{1/2}$, which is below every desired prime $p$. The switched product is
$$
 \prod_{r<v}(1-g_*(r))=V_A(v)\frac{\varphi(A)}A.
$$
Consequently (3), $F_{\rm up}(2)=e^\gamma$ and (9) give
$$
 C\le(1+o(1))\frac{2\sigma_A}{\theta\log Y}\,\frac{T_b}{A}+o(B)
 \le (I_\theta+o(1))B.
$$
This proves (8).

The integral is continuous at $\theta=1/2$. Integrating first in $v$ there gives
$$
 I_{1/2}=\int_{1/8}^{1/3}\frac{\log(2-3u)}{u(1-u)}\,du
 \le \frac56\log(8/3)+\frac{20}3\log(16/21)
    +\frac92(1/3+1/9-1/8-1/64)<0.38.
$$
The inequality uses $\log(1+t)\le t-t^2/2+t^3/3$ at $t=1-3u$. For instance the numerical comparison follows by the first six terms of $\log x=2\sum_{j\ge0}v^{2j+1}/(2j+1)$, $v=(x-1)/(x+1)$, with tail at most $2|v|^{13}/(13(1-v^2))$. Since $2\log3-\log6=\log(3/2)>0.4$, equations (4), (7), (8) give a positive constant times $B$ when $\delta$ is sufficiently small and fixed, then $X$ sufficiently large. This proves (1).

## Upper bound on pairs of distinct indices

It remains to show
$$
 \sum_{X/2<n\le X} N(n)(N(n)-1)\ll X M^2.
 \tag{11}
$$
Take distinct $k,l$ in $[K,2K]$, cofactors $a,b\le Z$, and write
$$
 \Delta=k^2-l^2,\quad d=(a,b),\quad
 A=\varphi(k^2)\varphi(a),\quad B'=\varphi(l^2)\varphi(b).
$$
We must have $d\mid\Delta$. Then $n\equiv k^2\bmod a$ and $n\equiv l^2\bmod b$ specify one progression of step $ab/d$. The parameter $t$ in $n=n_0+(ab/d)t$ ranges over an interval of length at most $V=Xd/(ab)\ge X^{0.98}$. All four integer linear forms
$$
 P=(n-k^2)/a,\quad Q=(n-l^2)/b,\quad
 A(P-1)-1,\quad B'(Q-1)-1
$$
avoid prime divisors below $X^{0.12}$. Let $\nu(r)$ count roots of their product in $t$ modulo $r$. If $\nu(r)=r$ for any $r\le V^{1/320}$ there are no such pairs. Otherwise the number for these fixed parameters is
$$
 \ll \frac{V}{(\log X)^4}\,
 \mathfrak S,\qquad
 \mathfrak S=\prod_{r\le V^{1/320}}
      \frac{1-\nu(r)/r}{(1-1/r)^4}.
 \tag{12}
$$
For details use the [elementary Selberg bound in Section 2 of the earlier density argument](https://github.com/PythonProgrammer77/open-math-agents/blob/c7b940b8ed129f9e7205ba983e772a122bdc1dc0/research/oeis-a233542/analysis/density.md). Omit primes with $\nu(r)=0$. The same divisor weights with $R_0=V^{1/10}$ and cutoff $R_0^{1/32}$ give the identical quadratic form and error $O(R_0^6)$, since a residue class count in any interval has error at most one. The random divisor used to truncate the form has expected logarithm at most $8\log(R_0^{1/32})=(\log R_0)/4$ by $\nu(r)\le4$. Thus the bound before Mertens' theorem is $O(V\prod(1-\nu(r)/r)+V^{0.6})$. The product is $\gg(\log V)^{-4}$ whenever nonzero, by comparing with $\prod_{r>4}(1-4/r)$ up to the cutoff and treating $r=2,3$ separately. This absorbs the error.

Define nonzero integers
$$
 \begin{aligned}
 D_0&=ab\Delta,\\
 D_1&=A(A+1)B'(B'+1)
       [A(\Delta+a)+a]\,[B'(-\Delta+b)+b]\\
    &\qquad{}\cdot [AB'(\Delta+a-b)+aB'-bA].
 \end{aligned}
$$
Indeed the four roots in $n$ over the rationals are $k^2,l^2,k^2+a+a/A,l^2+b+b/B'$ and $|\Delta|>2Z$ for large $X$. All quantities in $D_0,D_1$ are bounded by fixed powers of $K$, since $Z<K$. For $r\nmid D_0D_1$ the four roots remain distinct and the change from $t$ to $n$ is invertible. For $r\nmid D_0$ the first two roots remain distinct regardless of the others. Hence the local loss in (12) is at most $(1-1/r)^{-2}$ for $r\mid D_1$, $r\nmid D_0$, and at most $(1-1/r)^{-4}$ for $r\mid D_0$. All remaining factors are at most 1.

Write $B_0=L^{30}$ and $H_{>B_0}(u)=\prod_{r\mid u,\,r>B_0}(1-1/r)^{-1}$. Since the primes through $B_0$ contribute $O((\log L)^2)$ to the two possible losses away from $D_0$, we get
$$
 \mathfrak S\ll (\log L)^2 H(|D_0|)^4 H_{>B_0}(|D_1|)^2.
 \tag{13}
$$

### Averaging the losses

Choose $k,l$ independently and uniformly in the interval and $a,b$ independently with probabilities $1/(a h_Z),1/(b h_Z)$, where $h_Z=\sum_{j\le Z}1/j$. In the next three moments set the integrand to zero on $k=l$. We show
$$
 \mathbb E (d{\bf1}_{d\mid\Delta})^{3/2}\ll1,\qquad
 \mathbb E H(|D_0|)^{24}\ll1,\qquad
 \mathbb E H_{>B_0}(|D_1|)^{12}\ll1.
 \tag{14}
$$
The first uses $\Pr(j\mid a)\le1/j$ and $\Pr(j\mid\Delta)\ll\tau(j)/j$ for $j\le Z$. Indeed $j\mid\Delta$ implies there are factors $j_1j_2=j$ with $j_1\mid k-l$ and $j_2\mid k+l$. For each pair of factors the map $(k,l)\mapsto(k-l,k+l)\bmod j$ has kernel of size at most 2 and there are $j$ possible target pairs. Since $j\le K$ this gives the claimed probability. The first moment in (14) is at most a constant times $\sum_{j\ge1}\tau(j)/j^{3/2}$.

For $u=a,b,|k-l|,k+l$, with the diagonal omitted, the probability $j\mid u$ is $O(1/j)$. For the last two this follows by counting $l$ for fixed $k$ and using $j\le4K$ whenever divisibility holds. For any fixed positive $C$, expansion over squarefree divisors gives
$$
 \mathbb E H(u)^C\ll
 \prod_r\left(1+\frac{(1-1/r)^{-C}-1}{r}\right)<\infty.
$$
Hölder's inequality applied to these four variables proves the middle estimate in (14).

For the last estimate, $H(|D_1|)\ll L$ pointwise by splitting at $\log K$, because $|D_1|\le K^{O(1)}$. Put $U=(\log K)^2$. Except on an event of probability $O(L/\log Z+1/U)$, each of $a,b$ has a prime divisor $t>U$ occurring to exponent exactly one. Indeed the $U$-smooth integers have harmonic mass at most $\prod_{r\le U}(1-1/r)^{-1}\ll\log U$, and the probability of a square of a prime $>U$ is at most $\sum_{j>U}j^{-2}$. Denote the good event by $\mathcal G$.

For $B_0<r\le U$ we claim
$$
 \Pr(r\mid D_1,\ \mathcal G,\ k\ne l)\ll L/r.
 \tag{15}
$$
We use the bound $\sum_{r<t\le 2K,\ t\equiv c\bmod r,\ t\ \mathrm{prime}}1/t\ll L/r$ for any residue, proved in equation (6) of the [earlier density argument](https://github.com/PythonProgrammer77/open-math-agents/blob/c7b940b8ed129f9e7205ba983e772a122bdc1dc0/research/oeis-a233542/analysis/density.md). First $r\mid abAB'$ has this probability bound. In fact $r\mid\varphi(k^2)$ requires $r\mid k$ or a prime divisor of $k$ in the class $1\bmod r$. Each prime $t\le 2K$ divides $k$ with probability $O(1/t)$, and similarly for $l,a,b$.

Off $r\mid abAB'$, write $a=a't$ with $t>U$ prime and $t\nmid a'$, so $A=C(t-1)$ with $C=\varphi(k^2)\varphi(a')$. For fixed $k,l,b,a'$ the factors
$$
 A+1,\quad A(\Delta+a)+a,\quad
 AB'(\Delta+a-b)+aB'-bA
$$
are a linear polynomial and two quadratics in $t$, with respective leading coefficients $C,Ca',Ca'B'$ nonzero modulo $r$. Thus they select at most five classes. The sum of $1/t$ over those classes is $O(L/r)$ since $t>U\ge r$. Summing $1/(a'h_Z)$ over $a'\le Z$ bounds the total, even allowing multiple choices of $t$. The two remaining factors use the same argument with $b$. This proves (15).

Finally for $H_*=H_{>B_0}(|D_1|)$ we have
$$
 H_*^{12}\le1+12 H_*^{12}\sum_{r>B_0,\,r\mid D_1}1/r.
$$
The tail above $U$ is $O(\log K/U)$ pointwise. Using (15) below $U$ on $\mathcal G$ and the pointwise bound on its complement gives
$$
 \mathbb E H_*^{12}
 \ll 1+L^{12}\left(\frac{\log K}{U}
           +\frac{L}{B_0}+\frac{L}{\log Z}+\frac1U\right)\ll1.
$$
Here $\log Z\asymp\log K$ in every row. This completes (14).

Hölder with exponents $3/2,6,6$ applied to (13)–(14) yields
$\mathbb E[d{\bf1}_{d\mid\Delta}{\bf1}_{k\ne l}\mathfrak S]\ll(\log L)^2$.
Pairs with a vanishing sieve product or incompatible progression are given weight zero. Multiplying (12) by the counting factors gives
$$
 \sum_n N(n)(N(n)-1)
 \ll \frac{X K^2 h_Z^2(\log L)^2}{(\log X)^4}\ll X M^2,
$$
as claimed.

By Cauchy–Schwarz, if $S_1=\sum_n N(n)$ then $S_1^2\le X(S_1+O(XM^2))$, whence $S_1\ll XM$ and $\sum_n N(n)^2\ll XM^2$ since $M\ge1$. Equation (2) still contributes $\gg XM$ on $N(n)\ge cM$ for sufficiently small $c$. A second application of Cauchy–Schwarz gives $\gg X$ such inputs, proving the theorem.
