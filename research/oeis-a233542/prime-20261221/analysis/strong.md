# Distribution to level $M^{0.332}$ and outputs with at most fourteen prime factors

Let $X=M^2$, $X<n\le2X$, $L=\log M$, $\delta=0.332$ and $D=M^\delta$. Choose $t=1,6,3,2,3,6$ for $n\equiv0,1,2,3,4,5\pmod6$ respectively. Put
$$
 I=[M/(3t),M/(2t)],\qquad J=[X/2,2X],\qquad
 G(p)=t\varphi(t)p(p-1)(n-t^2p^2-1)-1 .
$$
For primes $p\in I$ with $r=n-t^2p^2$ prime, one has $r\in J$ and
$G(p)=\varphi(k^2)\varphi(n-k^2)-1$ at $k=tp$.
Write $A_d(n)$ for the sum of $\log p\log r$ over these pairs satisfying $d\mid G(p)$.
Among the classes $a\bmod d$ with $(a(n-t^2a^2),d)=1$, let $g_n(d)$ be the proportion satisfying $G(a)\equiv0\bmod d$. Write $\rho_\ell$ for the number of admissible classes at a prime $\ell$ before imposing the condition on $G$, and $\mathfrak S_1(n)=\prod_\ell \ell\rho_\ell/(\ell-1)^2$ in increasing prime order.

**Theorem.** For every fixed $H>0$,
$$
 \sum_{X<n\le2X}\ \sum_{\substack{d\le D\\d\ {\rm squarefree}}}
 \left|A_d(n)-|I|\mathfrak S_1(n)g_n(d)\right|\ll_H XM L^{-H}. \tag{1}
$$
Here $|I|$ is the length of $I$. For every fixed $B_0>0$, apart from $O_{B_0}(X/L^{B_0})$ inputs $n$, there are
$$
 \gg_{B_0}\frac{M}{L^3(\log L)^4}
$$
distinct such $k$ with $G(p)>1$, least prime factor at least $M^{83/2750}$, and $\Omega(G(p))\le14$, counting factors with multiplicity. This allows exceptional inputs and gives no guarantee of a prime output. The constants may be ineffective.

The proof uses the progression expansion and Parts 3 and 4 of the [distribution argument](bv.md), the [singular series estimates](sing.md), and the [local sieve](localprime.md). We give a different proof of the needed cancellation in the quadratic prime sum. It replaces Parts 1 and 2 of the distribution argument and permits the larger $D$. All parameters and changes in the other parts are given below.

## 1. Quadratic phases

Write $e(x)=\exp(2\pi i x)$ and $\|x\|$ for distance to the nearest integer. In the two elementary estimates below, $T\ge L^2$ is a fixed power of $L$, $T^{100}\le N\le M$, and the indices lie in an interval of integers contained in $[-10N,10N]$. All estimates hold for sufficiently large $M$.

**Large sums.** If $P(i)=\alpha i^2+\beta i+c$ is real and $|\sum_i e(P(i))|\ge N/T$, there exists an integer $1\le s\le T^4$ with
$$
 \|s\alpha\|\le T^5/N^2,\qquad \|s\beta\|\le T^7/N. \tag{2}
$$
For this estimate alone $N\ge T^{20}$ suffices. Use Dirichlet approximation with parameter $\lceil N^2/T^4\rceil$ to get coprime $a,s$ with $s$ at most that parameter, $|s\alpha-a|\le T^4/N^2$, and $|\alpha-a/s|\le1/s^2$. Squaring the sum and grouping by shifts $h$ gives
$$
 \left|\sum_i e(P(i))\right|^2
 \ll N+\sum_{1\le h\le20N}\min(N,1/\|2\alpha h\|)
 \ll N+L(N/s+1)(N+s).
$$
For $s\ge4$ the points $2\alpha h$ within a block of $\lfloor s/4\rfloor$ consecutive shifts are separated modulo one by at least $1/(2s)$, by comparison with $2ah/s$. Each block costs $O(N+s\log(2s))$. Bounded $s$ is also covered by the trivial bound. Thus $s>T^4$ would contradict the assumed size since $T\ge L^2$. To see the second estimate in (2), split $i$ into classes modulo $s$. On each one $e(ai^2/s)$ is constant and $e((\alpha-a/s)i^2)$ has total variation $O(T^4/s)$. Partial summation against $e(\beta i)$ bounds the original sum by
$O((s+T^4)\min(N/s+1,1/\|s\beta\|))$. This proves (2).

**Many near-integer values.** Suppose $0\le\epsilon\le T^{-10}$ and at least $N/T$ indices in the interval satisfy $\|P(i)\|\le\epsilon$. Then some integer $1\le m\le T^{10}$ satisfies
$$
 \|m\alpha\|\le T^{50}\epsilon/N^2,\qquad
 \|m\beta\|\le T^{50}\epsilon/N . \tag{3}
$$

Indeed, for $F=\lfloor T^2\rfloor$ the nonnegative Fejér kernel
$$
 F^{-1}\left|\sum_{j=0}^{F-1} e(jx)\right|^2
 =\sum_{|h|<F}(1-|h|/F)e(hx)
$$
is at least $F/2$ when $\|x\|\le\epsilon$, since all summands in the geometric sum are within $2\pi F\epsilon$ of 1. Summing over the whole interval, the lower bound $NF/(2T)$ exceeds the constant term $O(N)$ by $\gg NT$. Thus for some $1\le h<F$ the sum with phase $hP$ has absolute value at least $N/T^2$. Apply (2) with parameter $T^2$ and set $m=sh$. This gives $m\le T^{10}$, $\|m\alpha\|\le T^{10}/N^2$ and $\|m\beta\|\le T^{14}/N$.

Subtract from $mP$ the polynomial obtained by rounding each coefficient to the nearest integer. The remainder $R(i)$ has $|R(i)|\ll T^{14}$ throughout the interval. Every good index satisfies $|R(i)-j|\le T^{10}\epsilon$ for some integer $j$ among at most $T^{15}$ possibilities. At least $N/T^{16}$ distinct indices share one $j$. From them choose three with pairwise distances at least $N/T^{17}$, using the first, middle and last in increasing order. Interpolating $R-j$ at those points bounds its quadratic coefficient by $O(T^{44}\epsilon/N^2)$ and its linear coefficient by $O(T^{44}\epsilon/N)$, since the Lagrange denominators are at least $N^2/T^{34}$ and the nodes have size $O(N)$. This proves (3).

## 2. Arcs and the prime sum

Fix one of the four $t$ and a squarefree $d\le D$. Use the progression expansion of [the distribution argument](bv.md). In particular, for each admissible pair of unit classes $c,b\bmod d$ with $d\mid t\varphi(t)c(c-1)(b-1)-1$, the prime sums are
$$
 P_c(\theta)=\sum_{p\in I,\ p\equiv c(d)}\log p\ e(\theta t^2(p^2-c^2)/d),\qquad
 R_b(\theta)=\sum_{r\in J,\ r\equiv b(d)}\log r\ e(\theta(r-b)/d).
$$
The coefficient of $P_cR_b$ at $(n-t^2c^2-b)/d$ counts this pair when the index is integral. We take
$$
 K=H+20,\quad V=L^{10(K+100)},\quad Y=V^{2000},\quad W=Y^{100}.
$$
For a reduced rational $a/q$ put $Q=q/(q,d^2)$ and $Z=|\theta-a/q|X/d$, using distance on the circle. Take as arcs all
$$
 Z\le Y,\qquad q\le W\ \text{or}\ Q\le Y, \tag{4}
$$
where $Z\le Y$ is required in both cases. They are disjoint for each fixed $d$, since $q\le Wd^2$ and $2YW^2d^5/X=o(1)$. We claim that off (4),
$$
 |P_c(\theta)|\ll_H M/(dL^K). \tag{5}
$$

Use Vaughan's identity as given in Part 1 of [the distribution argument](bv.md), with $U=M^{0.333}$. Replacing primes by von Mangoldt weights costs $O(M^{1/2}L^2)$, which is admissible here. Split the products into $O(L^2)$ dyadic boxes $u\asymp B$, $v\asymp C$, $BC\asymp M$, with $uv\in I$ and $uv\equiv c\bmod d$. All intervals may be cut at $U$. In Type I the first factor has $u\le U^2$ and the inner coefficient is $1$ or $\log v$. Transfer $u>U$ to Type II, since then $v\gg M/U^2>U$. In the remaining Type I boxes $B\ll M^{0.333}$, $C\gg M^{0.667}$. In Type II both scales are $\gg M^{0.333}$, and by exchanging the two variables in each box we may take $C\gg M^{1/2}$. The squared norms of the coefficients are $\ll BL^5,CL^5$ by the divisor estimate in Part 1.

For each fixed unit class of $u$ the variable $v$ is in a forced unit class. Write $v=v_0+dj$ with $0\le v_0<d$ and put $N'=C/d\gg M^{0.168}$. The $j$ intervals lie in $[-10N',10N']$ on using dyadic boxes $[B,2B),[C,2C)$. Type I uses $E=u^2$. In Type II, Cauchy in $v$ removes its coefficient, then expansion introduces a second variable $u'$ in the same class as $u$ and $E=u^2-u'^2$. In both cases the inner sum is an unweighted quadratic sum in $j$ with leading coefficient $t^2d\theta E$. The product constraints, including their intersections for $u,u'$, restrict $j$ to intervals. In Type I we can take a supremum over all subintervals to allow partial summation for $\log v$.

Call a choice of $u$, or a pair $u,u'$, large if an inner sum on some such interval reaches $N'/V$ in absolute value. By (2) every large choice has some $1\le s\le V^4$ with
$$
 \|s t^2 d\theta E\|\le V^5/(N')^2. \tag{6}
$$
The remaining task is to show that many large choices force (4).

## 3. Forcing a common denominator

**Type I.** Suppose first $B<V^{600}$. Even one large $u$ gives by (6) a rational with denominator dividing $s t^2d u^2$ and error at most $V^5/(s t^2d u^2(N')^2)$. Here and below a rational with denominator dividing $d^2 f$ has reduced denominator $q$ with $Q\mid f$, as follows directly from prime valuations. Hence $Q\le s t^2u^2\ll V^{1204}$, while
$$
 Z\ll \frac{V^5 X}{d^2 B^2(N')^2}\ll V^5 .
$$
This yields (4). For $B\ge V^{600}$, if there are at least $B/V$ large choices then one $s$ in (6) works for at least $B/V^5$ of them. Apply (3) on $[B,2B)$ with $N=B$, $T=V^6$, $\epsilon=V^5/(N')^2$ and polynomial $s t^2d\theta u^2$. The size conditions hold since $N'\gg M^{0.168}$. It follows that
$$
 \|m s t^2 d\theta\|\le V^{305}/(B^2(N')^2),\qquad m\le V^{60}.
$$
This again yields (4), with $Q\le mst^2\ll V^{64}$ and $Z\ll V^{305}$.

**Type II.** Put $N=B/d\gg M^{0.001}$ and write $u=u_0+di$, $0\le u_0<d$, $(u_0,d)=1$. Suppose there are at least $N^2/V$ large ordered pairs in this class. As there are $O(N)$ choices of $u'$ and at most $V^4$ choices of $s$, some fixed $u',s$ work for at least $N/V^6$ indices $i$ in (6). Apply (3) to the polynomial
$$
 P(i)=s t^2d\theta\big((u_0+di)^2-(u')^2\big),
 \qquad T=V^6,\qquad \epsilon=V^5/(N')^2 .
$$
All indices lie in $[-10N,10N]$ and $N\ge T^{100}$ for large $M$. There is a **single** $m\le V^{60}$ such that, writing $\xi=mst^2d^2\theta$, we have integers $a_1,a_2$ with
$$
 |d\xi-a_1|\le\frac{V^{305}}{N^2(N')^2},\qquad
 |2u_0\xi-a_2|\le\frac{V^{305}}{N(N')^2}. \tag{7}
$$

The second approximation controls divisibility of the first numerator. Indeed
$$
 |2u_0 a_1-d a_2|\ll\frac{V^{305}d}{N(N')^2}=o(1),
 \qquad
 \frac d{N(N')^2}=\frac{d^4}{BC^2}\ll M^{4\delta-3/2}=M^{-0.172}.
$$
Here $BC\asymp M$ and $C\gg M^{1/2}$. Thus $2u_0a_1=d a_2$. Put $g=(2u_0,d)\le2$. It follows that $a_1=(d/g)a_0$ for an integer $a_0$, also when $d=1$. Using the first bound in (7) after this exact division gives
$$
 \left|\theta-\frac{a_0}{gmst^2d^2}\right|
 \le \frac{V^{305}}{mst^2d^3N^2(N')^2}
 \ll \frac{V^{305}d}{X},
$$
because $N^2(N')^2\asymp X/d^4$. The reduced denominator of the displayed rational satisfies $Q\le gmst^2\ll V^{64}$, and $Z\ll V^{305}$. This proves (4).

**Summation.** Off (4) there are consequently fewer than $B/V$ large choices in a Type I box, and fewer than $N^2/V$ large pairs in each matched pair of classes in a Type II box. The absolute inner bounds divided by $N'$ are always $O(1)$ and are $\le1/V$ elsewhere. For Type I their squared sum over $u$ is $O(B/V)$. Cauchy with the coefficient norm and partial summation for any inner logarithm bound the box by $O((M/d)L^{7/2}V^{-1/2})$.

For a matched pair of classes in Type II let $U_i,V_i$ denote the sums of squared coefficients of $u,v$ respectively, where $i$ now labels the class pair. After Cauchy in $v$, the outer multiplier is $V_i$. The squared norm of the pair coefficients $a_u\overline{a_{u'}}$ is $U_i^2$, and the absolute inner bounds divided by $N'$ have squared sum $O(N^2/V)$. By Cauchy over the pairs the square of the box sum in these classes is
$O(V_i U_i N'N V^{-1/2})$. Summing square roots by Cauchy over the classes gives
$$
 \ll (NN')^{1/2} V^{-1/4} (BL^5)^{1/2}(CL^5)^{1/2}
 \ll (M/d)L^5 V^{-1/4},
$$
since the matching $u_0\mapsto c\overline{u_0}\bmod d$ is bijective on units. Summing the boxes proves (5).

## 4. Completion of the distribution estimate

For clarity we specify how the remaining bounds of [the distribution argument](bv.md) apply to (4).

* **Complement of the arcs.** Bessel and Cauchy give a sum of absolute coefficient errors per class pair at most
$$
 \ll (X/d)^{1/2}\frac{M}{dL^K}\|R_b\|_2
 \ll XM/(d^2 L^{K-1}).
$$
There are at most $d$ pairs for each $d$. Summing uses $\sum_{d\le D}1/d\ll L$.

* **Arcs with $q>W$.** Here $Q,Z\le Y$, precisely the case of Part 3. The restriction $Q\le Y$ gives $q\le Y d^2$. Thus $dq\le YD^3\le M^{0.997}$ for large $M$, so every prime $r\in J$ exceeds $dq$. All the conductors in the character projection are at most $M^{0.997}$. The multiplicative large sieve in Part 3 costs $O((X+M^{1.994})XL^2)=O(X^2L^2)$. The multiplicity estimate there only needs $d$ squarefree, $Q\le Y$ and $(d,q)>\sqrt{W/Y}$. Consequently the bound for its quantity $\mathcal T$ remains
$$
 \mathcal T\ll XL^5Y^3(W/Y)^{-1/4}\ll X L^{-2H-10}.
$$
Part 3 hence bounds the total error by $O_H(XML^{-H})$.

* **Arcs with $q\le W$.** The full interval $|\theta-a/q|\le Yd/X$ is included for each reduced numerator. In Part 4 the moduli $dq$ are at most $DW\le M^{0.34}$, within Bombieri–Vinogradov for both $N=M,X$, including at positive grid points $\gg N/L^{J_0}$ for any fixed $J_0$. Removing higher prime powers in the modulus sum costs $O(M^{0.34}N^{1/2} L^2)$, smaller than $N$ times any fixed negative power of $L$. The losses from $Y,W$ are fixed powers of $L$, so the same main-term approximation is valid with the needed savings. The Fourier integral tail $O(M/Y)$ per normalized main term and the denominator cutoff $W$ in (4) of the [singular series estimates](sing.md) give the required savings since $D\le X$ and $Y,W$ are sufficiently large fixed powers of $L$. In detail, the singular series discrepancy contributes at most $O_H(XM L^{10} W^{-1/8})$ by that bound with divisor exponent 2 and Cauchy over inputs. The normalization after summing compatible pairs is unchanged. If $\nu_n(d)$ is the number of admissible roots of $G$ modulo $d$ and $\mathfrak S_d$ omits primes dividing $d$, then
$$
 \nu_n(d)\frac d{\varphi(d)^2}\mathfrak S_d(n)=g_n(d)\mathfrak S_1(n).
$$

This proves (1).

## 5. Sieve parameters and multiplicity

Apply (1) with $H>B_0+500$. Except for $O_{B_0}(X/L^{B_0})$ inputs, the sum of absolute remainders over $d\le D$ is at most $M L^{-500}$. Use Section 5 of the [local sieve](localprime.md) with
$$
 z=D^{1/11}=M^{83/2750},\qquad
 \eta=1+1/20000,\qquad y=D^{1/\eta},\qquad
 \lambda=15-4\eta/\delta>2.8 .
$$
The local second moment there costs $O(X/w+D^2)$ for $w=L^{B_0+6}$. Here $D^2=M^{0.664}$, so the same exclusions give the required uniform local means. The minimum additional cutoff $(D/y)^{1/11}$ is a fixed positive power of $M$, as required by the uniform upper and lower weights. All supported squarefree moduli are at most $D$, and $p,r>D$.

Put $V_0(z)=\prod_{\ell<z}(1-g_n(\ell))$, the product over primes. The weighted lower bound in that section is at least
$$
 |I|\mathfrak S_1(n)V_0(z)
 \left(0.95-\frac{1.01\log11}{\lambda}-o(1)\right)
 \gg |I|\mathfrak S_1(n)V_0(z).
$$
The number of $p$ with $\ell^2\mid G(p)$ for some prime $z\le\ell<y$ is $O(M/z+y)$ by the same discriminant and lifting argument. Even after multiplication by $O(L^2)$ this is negligible. Outside these exceptions the sieve weight among outputs surviving to $z$ is at most 1, and is nonpositive if $\Omega(G(p))\ge15$, since $G(p)<M^4$ and $\lambda=15-4\log M/\log y$. Thus the lower bound comes from outputs with at most fourteen factors counted with multiplicity. Outside the indicated exceptional sets the local sieve gives $\mathfrak S_1(n)\gg_{B_0}1/\log L$ and $V_0(z)\gg_{B_0}1/(L(\log L)^3)$. Dividing by the maximum prime weight $O(L^2)$ proves the count asserted in the theorem.

## 6. An elementary refinement to thirteen prime factors

We improve the conclusion of Section 5 to $\Omega(G(p))\le13$ with the same least prime factor and the same lower bound for the number of indices. This argument uses the local estimates of Sections 2, 3 and 5 of the [local sieve](localprime.md) and elementary inclusion-exclusion. We give the weights and estimates in full.

Retain $D,z,y,w,\eta$ and the exceptional sets from Section 5. Abbreviate $g=g_n$, $J_0=|I|\mathfrak S_1(n)$. Let $R_d=A_d(n)-J_0 g(d)$, so $\sum_{d\le D}^{\rm sf}|R_d|\le ML^{-500}$, where the superscript restricts to squarefree $d$. In particular a linear combination of the divisibility indicators $\mathbf 1_{d\mid G(p)}$ with squarefree $d\le D$ and coefficients $O(\log L)$ can be evaluated under the prime weights with error $O(ML^{-500}\log L)$. Its main term equals $J_0$ times its expectation in the model in which prime divisibility events are independent with probabilities $g(\ell)$. This follows by multiplicativity of $g$.

### Lower and upper weights of different lengths

For a sieve cutoff $v$ satisfying
$$
 (D/y)^{1/6.6}\le v\le z
$$
split the primes below $v$ into blocks
$$
 \mathcal B_j=[v^{3^{-j-1}},v^{3^{-j}}),\qquad j=0,1,2,\dots ,
$$
keeping those with lower endpoint at least a sufficiently large absolute constant $v_0$. Sieve all remaining primes below $v$ exactly by the indicator $I_0$ of their avoidance. Those primes are below $v_0^3$. Let $N_j$ count the distinct prime divisors of the integer being sifted in block $j$, and write
$$
 U_j=\sum_{i=0}^{e_j}(-1)^i\binom{N_j}{i},\qquad T_j=\binom{N_j}{e_j}
$$
for even orders $e_j$. Take $e_j=6+2j$ for the lower weight and $e_j=\max(4,2+2j)$ for the upper weight. By the two consecutive Bonferroni bounds on each block,
$$
 0\le\mathbf 1_{N_j=0}\le U_j,\qquad
 0\le U_j-\mathbf 1_{N_j=0}\le\min\left(T_j,\binom{N_j}{e_j+1}\right).
$$
Thus a lower weight for the event of avoiding all primes below $v$ is
$I_0(\prod_j U_j-\sum_j T_j\prod_{i\ne j}U_i)$, by telescoping the difference of products. An upper weight is $I_0\prod_j U_j$, using its own orders.

Expansion yields squarefree divisibility indicators with coefficients bounded by one plus the number of blocks, hence $O(\log L)$. Apart from the fixed factor $\prod_{\ell<v_0^3}\ell$, the support is bounded by $v^{\sum e_j3^{-j}}$. The two infinite sums of exponents are
$$
 \sum_{j\ge0}(6+2j)3^{-j}=10.5,\qquad
 \sum_{j\ge0}\max(4,2+2j)3^{-j}=6.5 .
$$
The lower and upper supports are therefore at most $v^{11}$ and $v^{6.6}$ respectively, since even the smallest allowed $v$ is a fixed positive power of $M$.

Put $\mu_j=\sum_{\ell\in\mathcal B_j}-\log(1-g(\ell))$. The uniform local mean (13) of the local sieve gives $\mu_j\le1.1$ when the lower endpoint is at least $w$, since $\log3<1.1$. For every block $\mu_j\le5$ by choosing $v_0$ large, using $-\log(1-g(\ell))\le4/\ell+O(1/\ell^2)$ and $4\log3<5$. The indices of blocks starting below $w$ tend uniformly to infinity because $v$ is at least a fixed power of $M$.

In the independent model,
$$
 \mathbb E U_j\ge e^{-\mu_j},\qquad
 \mathbb E\binom{N_j}i\le\mu_j^i/i!,
$$
the latter by expanding subsets and using $\sum g(\ell)\le\mu_j$ on each block. By independence, the relative subtraction from the product in the lower weight is at most
$$
 \sum_j\frac{\mathbb E T_j}{\mathbb E U_j}
 \le e^{1.1}\frac{1.1^6}{6!}\left(1-\frac{1.1^2}{56}\right)^{-1}+o(1)<0.01 .
$$
For the upper weight the logarithm of its expected value divided by $V_0(v)$ is at most
$$
 e^{1.1}\left(2\frac{1.1^5}{5!}
       +\frac{1.1^7}{7!}\left(1-\frac{1.1^2}{72}\right)^{-1}\right)+o(1)
 <\log(1.09)
$$
by the bound with $\binom{N_j}{e_j+1}$ and $\log(1+x)\le x$. Both tails coming from blocks below $w$ are $o(1)$ by convergence of the analogous factorial series with 5 in place of 1.1. Consequently the expected lower weight is at least $0.99 V_0(v)$ and the expected upper weight at most $1.09 V_0(v)$.

### The weighted count

For prime pairs satisfying $P^-(G(p))\ge z$ use the additional weight
$$
 1-\frac1\lambda
 \sum_{\substack{z\le\ell<y\\\ell\mid G(p)}}(1-\log\ell/\log y),
 \qquad \lambda=14-4\eta/\delta>1.95,
$$
where $P^-$ is the least prime factor and the sum runs over primes. Bound the positive term from below by the lower weight at $z$, and each subtracted term from above using the upper weight at
$$
 v_\ell=\min\left(z,(D/\ell)^{1/6.6}\right).
$$
Every modulus in the first expansion is at most $z^{11}=D$. In the second it has the form $\ell d'$ with $d'\le v_\ell^{6.6}\le D/\ell$ and all primes of $d'$ strictly below $\ell$. Thus $\ell$ is the unique largest prime of the modulus and the total error remains $O(ML^{-500}\log L)$. The expected upper weight in the second term factors from the probability $g(\ell)$ of divisibility by $\ell$.

Write $u_\ell=\log\ell/\log D$. By the same uniform local mean applied between $v_\ell$ and $z$,
$$
 \frac{V_0(v_\ell)}{V_0(z)}
 =(1+o(1))\max\left(1,\frac{0.6}{1-u_\ell}\right).
$$
Since $1-\eta u_\ell\le1-u_\ell$, the sum of losses before the factors $1.09/\lambda$ is bounded as follows.
$$
 \begin{aligned}
 \sum_{z\le\ell<y}(1-\eta u_\ell)g(\ell)\frac{V_0(v_\ell)}{V_0(z)}
 &\le(1+o(1))\sum_{z\le\ell<D}g(\ell)\max(1-u_\ell,0.6)\\
 &=\int_{1/11}^1 \max(1-u,0.6)\frac{du}u+o(1)\\
 &=\log(4.4)-0.4+1/11-0.6\log(0.4)+o(1)<1.73.
 \end{aligned}
$$
The integral follows by partial summation, since the local estimate for $g$ gives $\sum_{z\le\ell<D^x}g(\ell)=\log(11x)+o(1)$ uniformly on $1/11\le x\le1$.

The lower bound for the weighted sum is therefore at least
$$
 J_0 V_0(z)\left(0.99-\frac{1.09\cdot1.73}{1.95}-o(1)\right)\gg J_0 V_0(z).
$$
The same $O(M/z+y)$ exceptions for repeated prime factors in $[z,y)$ as in Section 5 cost at most $O((M/z+y)L^2)$ in a lower bound, because the weight is at most one. Otherwise the sum before division by $\lambda$ is at least $\Omega(G(p))-\log G(p)/\log y$, so the weight is nonpositive for $\Omega(G(p))\ge14$. This proves the stated refinement.
