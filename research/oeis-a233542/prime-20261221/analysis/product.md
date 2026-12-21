# Two prime factors in the index and twelve prime factors in the output

Let $X=M^2$, $N=M^{1/2}$, $L=\log M$, $X<n\le2X$. Choose $t=1,6,3,2,3,6$ when $n\equiv0,1,2,3,4,5\pmod6$ respectively, and put $A=t\varphi(t)$. Take the intervals
$$
 I_1=[N/5,N/4],\qquad I_2=[5N/(3t),2N/t],\qquad J_r=[X/2,2X].
$$
They give $|I_1||I_2|=M/(60t)$ and $\inf I_2\ge 5N/18>\sup I_1$.
We use primes $a\in I_1$, $b\in I_2$ and $r=n-t^2a^2b^2$ prime. Thus
$$
 k=tab\in[M/3,M/2],\qquad r\in J_r,\qquad
 F=A a(a-1)b(b-1)(r-1)-1=\varphi(k^2)\varphi(r)-1.
$$
For large $M$, the primes $a,b$ are distinct and coprime to $t$, and $r>k$. Therefore $F=\varphi(k^2r)-1$. Also $1<F<k^2r\le n^2/4\le M^4$ and $F\asymp M^4$. For fixed $n$, different pairs $a,b$ give different indices $k$ by unique factorization and the separation of the intervals.

**Theorem.** For every fixed $B>0$, apart from $O_B(X/L^B)$ inputs in $(X,2X]$, there are
$$
 \gg_B \frac{M}{L^4(\log L)^4}
$$
such indices with $F$ squarefree, $P^-(F)\ge M^{0.123}$ and $\Omega(F)\le12$. Here $P^-$ is the least prime divisor and $\Omega$ counts prime factors with multiplicity. The constants may be ineffective. No primality conclusion for $F$ follows.

The proof uses an averaged distribution estimate with
$$
 D=M^{0.370}.
$$
The two prime variables in $k$ allow direct use of a bilinear sum. For the principal arcs we will use mean squares summed over the progression classes of both variables.

## 1. Local normalization

Let $\rho_\ell$ count unit classes $u\bmod\ell$ with $n-t^2u^2\not\equiv0\bmod\ell$, for each prime $\ell$. Put $\rho(d)=\prod_{\ell\mid d}\rho_\ell$ on squarefree arguments. Write
$$
 \mathfrak S_d(n)=\prod_{\ell\nmid d}\frac{\ell\rho_\ell}{(\ell-1)^2}
$$
in increasing prime order, as in the [singular series estimates](sing.md). In particular $\rho_2=1$, $\rho_3=2$ and $\rho_\ell\ge\ell-3$ for larger primes.

For squarefree $d$, call a pair $c_1,c_2\bmod d$ admissible when $c_1,c_2,c_3=n-t^2c_1^2c_2^2$ are units modulo $d$. The number of admissible pairs is $\varphi(d)\rho(d)$ by using the product $u=c_1c_2$. Let $\nu_n(d)$ be the number also satisfying
$$
 A c_1(c_1-1)c_2(c_2-1)(c_3-1)\equiv1\pmod d .
 \tag{1}
$$
Put $g_n(d)=\nu_n(d)/(\varphi(d)\rho(d))$. These functions $\nu_n,g_n$ are multiplicative on squarefree integers, with value 1 at $d=1$.

For $\ell\mid A$ or $\ell=2$ there are no roots of (1). At an odd prime, keeping $c_1$ fixed and replacing $c_2$ by $-c_2$ preserves admissibility. The two left sides in (1) differ by $-2A c_1(c_1-1)c_2(c_3-1)$, so equality between them would make both zero. This gives $g_n(\ell)\le1/2$. For $\ell>3$, fixing $c_1\ne0,1$ gives a quartic in $c_2$ of unit leading coefficient. Hence
$$
 \nu_n(d)\le 4^{\omega(d)}\varphi(d),\qquad
 g_n(\ell)\le 4/(\ell-3)\quad(\ell>3)
$$
where $\omega$ counts distinct prime factors. The bound for $\nu_n$ includes 3 by trivial estimation.

For fixed $n\bmod6$ the mean of $g_n(\ell)$ over a period in $n$ is $1/\ell+O(1/\ell^2)$ for $\ell>3$. Indeed each $c_1,c_2\ne0,1$ accounts for one residue of $n\bmod\ell$ unless $A c_1(c_1-1)c_2(c_2-1)=-1\bmod\ell$, which would force $c_3=0$. At most $2(\ell-2)$ pairs are so excluded, by a quadratic equation. Thus the mean of $\nu_n(\ell)$ is $\ell+O(1)$ and the denominator in $g_n(\ell)$ is $\ell^2+O(\ell)$ uniformly. The same mean estimate holds for $-\log(1-g_n(\ell))$.

## 2. Distribution statement and arcs

Put $J=|I_1||I_2|\mathfrak S_1(n)$. Write $A_d(n)$ for the sum of $\log a\log b\log r$ over the indicated prime triples with $d\mid F$. We will prove, for every fixed $H>0$,
$$
 \sum_{X<n\le2X}\sum_{d\le D}^{\rm sf}|A_d(n)-Jg_n(d)|
 \ll_H XM L^{-H}, \tag{2}
$$
where the inner sum is restricted to squarefree $d$. Fix $t$ during the proof and restrict the final sum to its inputs.

For each $d$ take all triples of units $c_1,c_2,c_3\bmod d$ satisfying (1), before restricting $n$. For given $c_1,c_2$ there is at most one $c_3$ since its coefficient must be a unit. There are at most $d^2$ triples. For fixed $c_3$ there are at most $d\,2^{\omega(d)}$ triples by the quadratic equation in $c_2$ at each prime for each $c_1$. For $d=1$ use the single triple. All prime variables exceed $D$ for sufficiently large $M$.

Write $e(x)=\exp(2\pi i x)$. Form the sums with prime indices
$$
 \begin{aligned}
 P_{c_1,c_2}(\theta)&=
 \sum_{\substack{a\in I_1,\ b\in I_2\\a\equiv c_1(d),\ b\equiv c_2(d)}}
 \log a\log b\ e\left(\theta t^2(a^2b^2-c_1^2c_2^2)/d\right),\\
 R_{c_3}(\theta)&=
 \sum_{\substack{r\in J_r\\ r\equiv c_3(d)}}\log r\ e(\theta(r-c_3)/d).
 \end{aligned}
$$
The contribution of this class triple is the coefficient of $P_{c_1,c_2}R_{c_3}$ at $(n-t^2c_1^2c_2^2-c_3)/d$ when this is an integer, and zero otherwise. There are $O(X/d)$ compatible inputs per triple.

Use
$$
 K=H+20,\quad V=L^{10(K+100)},\quad Y=V^{2000},\quad W=Y^{100},\quad U=N/d.
$$
For reduced $a_0/q$ on the circle, put $\beta=\theta-a_0/q$, with the nearest representative for the difference, $Z=|\beta|X/d$ and $Q=q/(q,d^2)$. The arcs are
$$
 Z\le Y,\qquad \big(q\le W\ \text{or}\ Q\le Y\big). \tag{3}
$$
They are disjoint for fixed $d$, since $q\le Wd^2$ and $2YW^2d^5/X=o(1)$. Those with $q\le W$ are called inner arcs.

## 3. Complement of the arcs

We claim that off (3)
$$
 |P_{c_1,c_2}(\theta)|\ll M/(d^2L^K). \tag{4}
$$
Use representatives $0\le c_1,c_2<d$. Write $a=c_1+di$ and $b=c_2+dj$, so $i,j$ lie in intervals inside $[-10U,10U]$ with $U\ge M^{0.130}$. Apply Cauchy in $b$ to remove its coefficient (including primality), then expand the square in $a,a'$. The unweighted $j$ sum for each pair has quadratic coefficient $t^2d\theta(a^2-(a')^2)$. Call an ordered pair large if this sum has absolute value at least $U/V$. By (2) of the [quadratic phase argument](strong.md), every large pair has some integer $1\le s\le V^4$ with
$$
 \|s t^2 d\theta (a^2-(a')^2)\|\le V^5/U^2,
$$
where $\|\cdot\|$ is distance to the nearest integer.

Suppose there are at least $U^2/V$ large pairs. Fixing one $a'$ and $s$ by pigeonholing gives at least $U/V^6$ distinct $i$ satisfying this inequality. Use the many near-integer values lemma (3) of [the same argument](strong.md) with parameter $V^6$, tolerance $V^5/U^2$, length scale $U$ and polynomial
$$
 s t^2d\theta\big((c_1+di)^2-(a')^2\big).
$$
The size conditions hold since $U$ exceeds every fixed power of $L$. With a single $m\le V^{60}$ and $\xi=mst^2d^2\theta$, we obtain integers $a_1,a_2$ satisfying
$$
 |d\xi-a_1|\le V^{305}/U^4,\qquad
 |2c_1\xi-a_2|\le V^{305}/U^3 . \tag{5}
$$
Then $|2c_1a_1-d a_2|\ll V^{305}d/U^3=o(1)$ because $d/U^3=d^4/N^3\le M^{-0.020}$. Thus $a_1=(d/g)a_*$ for $g=(2c_1,d)\le2$ and an integer $a_*$. The first estimate in (5) gives
$$
 \left|\theta-\frac{a_*}{gmst^2d^2}\right|
 \le\frac{V^{305}}{mst^2d^3 U^4}\ll V^{305}d/X .
$$
The reduced denominator $q$ satisfies $Q\mid gmst^2$, so (3) holds.

Consequently off (3) the sum of absolute inner bounds over all pairs is $O(U^3/V)$, using the trivial $O(U)$ bound on the large pairs. The squared norm of the $b$ coefficients is $O(UL^2)$, and the coefficient of any pair $a,a'$ is $O(L^2)$. This gives $|P_{c_1,c_2}|^2\ll U^4 L^4/V$, proving (4). By Bessel and Cauchy the sum of absolute errors per triple over its compatible inputs is at most
$$
 \ll (X/d)^{1/2}\frac{M}{d^2L^K}\|R_{c_3}\|_2
 \ll XM/(d^3L^{K-1}),
$$
since the squared norm on the circle is $O((X/d)L^2)$. Summation over triples and $d$ suffices for (2).

## 4. Arcs with a large common divisor

For (3) with $q>W$, use Part 3 of the [distribution argument](bv.md) with an extra dyadic split. Write $\mathcal E_d$ for these arcs. By Bessel, Cauchy over the triples, $|P_{c_1,c_2}|\ll ML^2/d^2$, and the multiplicity of $c_3$, the total error for one $d$ is at most
$$
 \begin{aligned}
 &\ll (X/d)^{1/2}(ML^2/d^2)\,d
 \left(d\,2^{\omega(d)}\sum_{c_3\bmod d}^{*}\int_{\mathcal E_d}|R_{c_3}|^2\right)^{1/2}\\
 &=\frac{ML^2\sqrt X}d
 \left(2^{\omega(d)}\sum_{c_3\bmod d}^{*}\int_{\mathcal E_d}|R_{c_3}|^2\right)^{1/2}.
 \end{aligned}
$$
Here a star means unit classes. Cauchy over $d$ reduces the task to
$$
 \mathcal T=\sum_{d\le D}^{\rm sf}\frac{2^{\omega(d)}}d
  \sum_{c_3\bmod d}^{*}\int_{\mathcal E_d}|R_{c_3}|^2\ll XL^{-2H-10}.
$$

Set $h=(q,d)$, so $q\mid h^2Q$, $Q\le Y$ and $h>\sqrt{W/Y}$. Group by $T\le h<2T$ dyadically, starting at $T=\sqrt{W/Y}$. In this group all $dq\le 4DYT^2\le 4YD^3<X/2$. Thus $r>dq$ and we may use the same character projection as in Part 3. In detail, the vector of sums of $\log r\ e(\beta r/d)$ on classes modulo $dq$ is supported on units. For reduced $a_0/q$, the Fourier sum over the classes $c_3+dj$ with phase $e(a_0j/q)$ gives $R_{c_3}$ up to a unit phase. Every character whose conductor lacks the full $\ell$-part of $dq$ for any $\ell\mid h$ disappears by shifting $j$ by $q/\ell$. Projecting these out before Parseval over all numerators and using character orthogonality gives
$$
 \sum_{a_0\bmod q}^{*}\sum_{c_3\bmod d}^{*}|R_{c_3}(a_0/q+\beta)|^2
 \le \frac q{\varphi(dq)}
 \sum_{\substack{f\mid dq,\ h\mid h_f\\h_f/h\le Y}}
 \sum_{\chi\bmod f}^{\rm prim}
 \left|\sum_{r\in J_r}\log r\ \chi(r)e(\beta r/d)\right|^2 ,
$$
where $h_f=\prod_{\ell^2\mid f}\ell$ over primes, the innermost $r$ sum is over primes, and $h_f/h\mid Q$ for retained characters. Indeed every squared prime in $f$ outside $h$ must come from $q$ alone.

Use $q/\varphi(dq)\ll L/d$ and integrate with $\gamma=\beta/d$, $|\gamma|\le Y/X$, absorbing the Jacobian $d$. For each conductor $f$ there are at most $Y$ choices of $h$ and then at most $Y\tau(h^2)$ choices of $q$, where $\tau$ counts divisors. Since
$$
 \sum_{d\le D,\ h\mid d}\frac{2^{\omega(d)}}d\ll \frac{\tau(h)L^2}h,
 \qquad \tau(h)\tau(h^2)\ll h^{0.1},
$$
the total multiplier per conductor inside the integral is $O(L^3Y^2T^{-0.9})$. For each $\gamma$ the [multiplicative large sieve](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/) up to conductor $4DYT^2$ gives a bound $O((X+D^2Y^2T^4)XL^2)$ for the sum of squared character sums. Thus the contribution to $\mathcal T$ of the group is
$$
 \ll L^5Y^3\left(XT^{-0.9}+D^2Y^2T^{3.1}\right).
$$
The first terms sum to $O(L^5Y^3 X(W/Y)^{-0.45})$. The second sum is $O(L^5Y^5D^{5.1})$, admissible since $D^{5.1}=M^{1.887}$. This proves the required bound even though the maximum conductor may exceed $M$.

## 5. Mean squares in the progression classes

For $P=N$ or $X$, and unit $u\bmod j$, put
$$
 \Delta_P(j,u)=\sup_{I\subset[P/6,2P]}
 \left|\sum_{p\in I,\ p\equiv u(j)}\log p-\frac{|I|}{\varphi(j)}\right|
$$
with the supremum over intervals and the sum over primes. For every fixed $A_0>0$ we have
$$
 \sum_{j\le DW}\sum_{u\bmod j}^{*}\Delta_P(j,u)^2
 \ll_{A_0,H} P^2 L^{-A_0}. \tag{6}
$$
We give the proof, since $DW$ can exceed $\sqrt N$.

First fix one interval. All primes counted exceed $DW\le M^{0.38}$ for sufficiently large $M$. By orthogonality the contribution for one $j$ is $1/\varphi(j)$ times the sum over characters of the squared prime sums, subtracting the interval length inside the principal sum. The principal terms are admissible by the prime number theorem with arbitrary log savings and $\sum_{j\le DW}1/\varphi(j)\ll L^2$. A primitive character of conductor $f>1$ enters with multiplier at most
$$
 \sum_{j\le DW,\ f\mid j}1/\varphi(j)\ll L^2/f .
$$
The prime sums agree with those for the inducing characters since every prime in the interval exceeds $j$. For $f\le L^{B_1}$, with $B_1$ fixed, use Siegel–Walfisz with arbitrarily large fixed log savings, summing over the at most $f$ unit classes in each character sum. Equivalently the small-modulus bound follows from Bombieri–Vinogradov with arbitrarily large log savings at each of the two endpoints. All losses here are fixed powers of $L$.

For $T<f\le2T$ with $L^{B_1}\le T\le DW$, the multiplicative large sieve and the multiplier bound give
$$
 \ll (L^2/T)(P+T^2)P L^2\ll P^2 L^4(L^{-B_1}+M^{-0.12}).
$$
Taking $B_1$ sufficiently large allows any fixed log saving for the fixed interval, even summed over the dyadic groups. For the interval supremum use a grid of spacing at most $P/L^{B_2}$ in $[P/6,2P]$ with $O(L^{B_2})$ points including the endpoints. By monotonicity, the discrepancy of any prefix is bounded by the largest absolute grid prefix discrepancy plus $O(P/(\varphi(j)L^{B_2}))$. Interval discrepancies follow by subtraction, taking one-sided limits for any endpoint convention. The squared interpolation errors sum to $O(P^2 L^{2-2B_2})$. Choose $B_2$ large enough first, then use a larger fixed-interval saving to pay for the grid. This proves (6).

For fixed $q\le W$ and unit $c\bmod d$ write
$$
 E_P(d,q,c)=\sum_{\substack{u\bmod dq\\u\equiv c(d)}}^{*}\Delta_P(dq,u).
$$
For any $A_1>0$, uniformly for these $q$,
$$
 \sum_{d\le D}\frac{2^{\omega(d)}}d\sum_{c\bmod d}^{*} E_P(d,q,c)
 \ll_{A_1,H} P L^{-A_1}. \tag{7}
$$
Indeed the lifts over all $c$ enumerate unit classes modulo $dq$ once. By Cauchy the square of the left side is bounded by the left side of (6) times
$$
 \sum_{d\le D}\frac{4^{\omega(d)}\varphi(dq)}{d^2}\ll q L^4,
$$
since the moduli $dq$ are distinct and $4^{\omega(d)}\le\tau_4(d)$, the fourfold divisor function. The power $A_0$ may absorb this factor as $W$ is a fixed power of $L$.

## 6. Inner arcs

For $q\le W$ and $|\beta|\le Yd/X$, replace each of the three prime measures in its progression by Lebesgue measure divided by $\varphi(dq)$ for each unit lift to $dq$, keeping the phase at $a_0/q$ on the lift. The absolute error in the product $P_{c_1,c_2}R_{c_3}$ is
$$
 \ll L^{O_H(1)}
 \left(\frac{NX}{d^2}\big(E_N(d,q,c_1)+E_N(d,q,c_2)\big)
       +\frac{M}{d^2} E_X(d,q,c_3)\right).
$$
Indeed replace the three measures one at a time. With the other two variables fixed the $\beta$ phase has total variation $O(Y)$ on the variable interval, so partial summation on each lift costs $O((1+Y)\Delta_P(dq,u))$. The remaining measures have total masses $O(PL/d)$ each, for their corresponding scales $P=N,X$, by counting progression terms or using $dq/\varphi(dq)\ll L$. This argument allows the two variables of the product phase to be coupled.

Integrating over arc width $2Yd/X$, summing over the $O(X/d)$ compatible inputs per triple, then summing over triples gives an error for fixed $q$ bounded by
$$
 L^{O_H(1)}
 \sum_{d\le D}\left(
 \frac{XN}d\sum_{c\bmod d}^{*} E_N(d,q,c)
 +\frac{M\,2^{\omega(d)}}d\sum_{c\bmod d}^{*}E_X(d,q,c)
 \right).
$$
The count of triples for fixed $c_1$ or $c_2$ is at most $d$, and the bound for fixed $c_3$ was proved in Section 2. The logarithmic loss includes all reduced numerators for the given $q$. By (7) and $N^2=M$ this gives $O_H(XM L^{-H})$ even after the sum over $q$.

The rational complete means are computed as in the [singular series estimates](sing.md). When $(q,d)>1$, summing the linear phase on the lifts of $c_3$ gives zero by the shift used in Section 4. When $(q,d)=1$, each class contributes density $1/\varphi(d)$ and a uniform unit class modulo $q$. In particular the product of the two independent unit variables is itself uniform on the units. After the shifts in the phases cancel with the coefficient index, the rational mean summed over numerators is therefore the same as for one squared prime and one prime, with progression factor $1/\varphi(d)^3$. Explicitly write
$$
 T_d(n,W)=\sum_{\substack{q\le W\\(q,d)=1}}
 \frac{\mu(q)}{\varphi(q)^2}
 \sum_{h\bmod q}^{*}\sum_{u\bmod q}^{*}
 e\left(\frac{h(t^2 u^2-n)}q\right).
$$
The main term per compatible triple, with $\gamma=\beta/d$, is
$$
 \frac{d}{\varphi(d)^3}T_d(n,W)
 \int_{|\gamma|\le Y/X}
 \left(\int_{I_1}\int_{I_2} e(\gamma t^2 x^2y^2)\,dy\,dx\right)
 \left(\int_{J_r}e(\gamma v)\,dv\right)e(-\gamma n)\,d\gamma .
$$
For fixed $x\in I_1$ the derivative of $t^2x^2y^2$ in $y$ is monotone and $\asymp X/N$ on $I_2$. Thus the double integral is $O(M/(1+X|\gamma|))$, and the linear integral is $O(X/(1+X|\gamma|))$. Extending to the line costs $O(M/Y)$ in the frequency integral and gives $|I_1||I_2|$ by Fourier inversion, since $n-t^2x^2y^2$ is interior to $J_r$ throughout the rectangle.

The tail error is acceptable because $|T_d(n,W)|\ll(\log(2W))^2$, the total number of compatible input-triple pairs per $d$ is $O(Xd)$ and $\sum_{d\le D}d^2/\varphi(d)^3\ll L^4$. For each input there are exactly $\nu_n(d)$ compatible triples. By Section 1,
$$
 \nu_n(d)d/\varphi(d)^3\le 4^{\omega(d)}d/\varphi(d)^2
 \ll L^2\tau(d)^2/d .
$$
Thus (4) of the [singular series estimates](sing.md) with divisor exponent 2 and cutoff $W$, followed by Cauchy over inputs, replaces $T_d$ by $\mathfrak S_d$ at total cost $O_H(XM L^{10}W^{-1/8})$. The fixed rescaling from $\log X$ to $L$ in the cutoff has no effect on this estimate. Finally, prime by prime,
$$
 \nu_n(d)\frac d{\varphi(d)^3}\mathfrak S_d(n)
 =\frac{\nu_n(d)}{\varphi(d)\rho(d)}\mathfrak S_1(n)
 =g_n(d)\mathfrak S_1(n).
$$
This completes (2).

## 7. Sieve and squarefree restriction

Apply (2) with $H>B+500$. Outside $O_B(X/L^B)$ inputs we may assume
$$
 \sum_{d\le D}^{\rm sf}|A_d(n)-Jg_n(d)|\le ML^{-500}.
$$
Let $V_0(v)=\prod_{\ell<v}(1-g_n(\ell))$ over primes. The local estimates in [the linear sieve argument](sharp.md) carry over. We spell out the exceptional sets. By the [singular series estimates](sing.md), (5), $J\gg_B M/\log L$ outside an admissible exceptional set. Put $w_0=L^{1/2}$ and $w=L^{B+6}$. For fixed $n\bmod6$, the centered variables from $-\log(1-g_n(\ell))$ are $O(1/\ell)$ with period $\ell$ in the progression for $\ell>3$, by Section 1. For sums over primes in any subinterval of $[w,D]$ the second moment over inputs is $O(X/w+D^2)$, since distinct primes have mean-zero product over complete periods and cost $O(1)$ per pair on incomplete periods. On any subinterval of $[w_0,w]$ the $2h$-th moment is $O_h(X w_0^{-h}+w^{2h})$. In the expansion a nonzero complete-period average requires each prime to occur at least twice, and each multiplicity $j\ge2$ contributes $O_h(w_0^{1-j})$ after summing over the prime. Again an incomplete period costs $O_h(1)$ per tuple.

Choose integer $h>2B+10$. Use a mesh of endpoints whose logarithms increase by factors $1+1/\log L$, including $w_0,w,D$, and apply Markov at $1/\log L$ for centered prefix sums. There are $O((\log L)^2)$ endpoints and $D^2=M^{0.740}$. The two moment bounds give at most $O_B(X/L^B)$ exclusions. By monotonicity, the means in Section 1, and Mertens' estimates, we then have uniformly for $w_0\le u\le v\le D$
$$
 V_0(u)/V_0(v)=(1+o(1))\log v/\log u,\qquad
 \sum_{u\le\ell<v}g_n(\ell)=\log(\log v/\log u)+o(1).
$$
Below $w_0$ the bound $g_n(\ell)\le4/(\ell-3)$ and $g_n(\ell)\le1/2$ give $V_0(w_0)\gg(\log w_0)^{-4}$. Hence $V_0(v)\gg_B 1/(L(\log L)^3)$ above $w_0$ through $D$.

Now use the Jurkat–Richert weights as justified in [the linear sieve argument](sharp.md). Take
$$
 D_0=M^{0.369},\qquad z=M^{0.123},\qquad
 s_0=\log D_0/\log z=3,\qquad
 \eta=1.00005,\qquad y=D_0^{1/\eta}.
$$
Primes with $g_n(\ell)=0$ may be omitted up to $D$ since all three prime variables exceed $D$. Exact exclusion of primes below $w_0$ costs a support multiplier $\le w_0^{w_0}=M^{o(1)}$, absorbed by $D/D_0$. The uniform product estimate above is the required dimension-one hypothesis for the remaining primes.

Write $C=JV_0(z)2e^\gamma/s_0$, where $\gamma$ here is Euler's constant. The lower sieve at level $D_0$ for $P^-(F)\ge z$ has main term at least $C(\log(s_0-1)-o(1))$. For each prime $z\le\ell<y$ upper-bound the survivors also having $\ell\mid F$ by sieving to $v_\ell=(D_0/\ell)^{1/3}\le z$ at level $D_0/\ell$. This is still a cutoff above a fixed positive power of $M$. By the upper function at 3 and the uniform product estimate its main term is at most
$$
 (1+o(1))Jg_n(\ell)V_0(v_\ell)2e^\gamma/3
 =(1+o(1))C g_n(\ell)/(1-u_\ell),
 \qquad u_\ell=\log\ell/\log D_0 .
$$
The combined remainders cost $O(ML^{-500})$ because the upper and lower coefficients are bounded by one and squarefree, and the marked prime $\ell$ is uniquely the largest prime divisor of the combined upper modulus.

Insert the weight
$$
 1-\lambda^{-1}\sum_{\substack{z\le\ell<y\\\ell\mid F}}(1-\eta u_\ell),
 \qquad \lambda=13-4\eta/0.369>2.15
$$
on the initial survivors. The weighted sum is bounded below by
$$
 C\left(\log(s_0-1)-\frac{\log s_0}{\lambda}-o(1)\right)\gg C ,
$$
using $(1-\eta u)/(1-u)\le1$ and $\sum_{z\le\ell<y}g_n(\ell)\le\log s_0+o(1)$.

Lastly, fix $t,a,b$ and put $C_{a,b}=A a(a-1)b(b-1)\asymp M^2$. For $F=C_{a,b}(r-1)-1$ with $r\in J_r$ and $1<F<M^4$, a square divisor $\ell^2$ with prime $z\le\ell\le M^{3/2}$ restricts $r$ to one class modulo $\ell^2$ or none. Summing over these primes costs $O(M^2/z+M^{3/2})$ integers $r$. For larger $\ell$, write $F=j\ell^2$ with $j\le M$. Then $j\ell^2\equiv-1\bmod C_{a,b}$ has at most $4^{\omega(C_{a,b})}$ classes for $\ell$ by counting square roots of units at prime powers. Since $\ell\le M^2$, each class contributes $O(1)$ choices, and $j,\ell$ determine $r$. This costs $M^{1+o(1)}$ choices. Summing over $O(M)$ triples $t,a,b$ gives $O(M^3/z)$ exceptions, each determining its input. Thus outside $O(X/\sqrt z)$ inputs the discarded count is $O(M/\sqrt z)$, negligible against $C$ even with the logarithmic weight $O(L^3)$, since the inserted weight is at most one.

For the remaining squarefree survivors the marked sum before division by $\lambda$ is at least $\Omega(F)-\log F/\log y$, so the inserted weight is nonpositive for $\Omega(F)\ge13$. Dividing by the maximum prime weight $O(L^3)$ and using the lower bounds on $J$ and $V_0(z)$ proves the theorem.

## 8. Uniform local estimates and the stronger count

In the two-prime product in the index, a character sum yields a stronger estimate than the local averaging in Section 7. Uniformly in $n$ and primes $\ell>3$,
$$
 \nu_n(\ell)=\ell+O(\sqrt\ell),\qquad
 g_n(\ell)=\frac1\ell+O(\ell^{-3/2}). \tag{8}
$$
In particular the theorem holds with the improved lower bound
$$
 \gg_B \frac{M}{L^4\log L}.
$$

To prove (8), work in $\mathbb F_\ell$ and set
$$
 u=c_1c_2,\qquad P(u)=Au(n-1-t^2u^2).
$$
Exclude $u$ with $P(u)=0$ or $n-t^2u^2=0$, at most five classes. The first exclusion includes $u=0$. On all remaining classes (1) is equivalent to
$$
 c_1+c_2=u+1-1/P(u),\qquad c_1c_2=u .
$$
Indeed $(c_1-1)(c_2-1)=u+1-(c_1+c_2)$. The first coordinate may be any root of the monic quadratic with the indicated sum and product, the second then being determined. If $\chi$ is the quadratic character extended by zero, the number of ordered pairs is $1+\chi(\Delta(u))$, where the discriminant has been multiplied by the nonzero square $P(u)^2$.
$$
 \Delta(u)=[P(u)(u+1)-1]^2-4uP(u)^2
          =[P(u)(u-1)-1]^2-4P(u).
$$
The polynomial $P$ has degree 3 since $\ell>3$. Put $B(u)=P(u)(u-1)-1$ of degree 4. If $\Delta=H^2$ over the algebraic closure, then $(B-H)(B+H)=4P$. Both factors are nonzero, and at least one has degree at least 4 because their sum is $2B$. This contradicts degree 3 on the right. Thus $\Delta$ is not even a constant multiple of a square.

The [multiplicative Weil bound, Theorem A.1](https://link.springer.com/article/10.1007/s40879-021-00521-5) uses the number of **distinct** roots in a splitting field and allows repeated roots. Since the degree of $\Delta$ is 8, it gives
$$
 \left|\sum_{u\in\mathbb F_\ell}\chi(\Delta(u))\right|\le7\sqrt\ell .
$$
Removing the excluded classes costs $O(1)$. This proves the first estimate of (8), and dividing by $(\ell-1)\rho_\ell=\ell^2+O(\ell)$ gives the second.

It follows that $\prod_\ell (1-g_n(\ell))/(1-1/\ell)$ converges absolutely, uniformly in $n$, to a value bounded above and below by positive absolute constants. Here $g_n(\ell)\le1/2$ handles small primes. Mertens' estimates now yield $V_0(v)\asymp 1/\log v$ for $v\ge2$ and the uniform interval-product and sum estimates of Section 7 for every input. Thus the local-density exclusions can be dropped. At $v=z$ the stronger bound $V_0(z)\gg1/L$ proves the improved count. The exceptions for distribution, singular series size and repeated prime factors remain.

For the signed calculation in [the polynomial cutoff argument](polynomial.md), the same estimate simplifies the convolution in this product family. With $c(\ell^j)=(1-\ell g_n(\ell))/\ell^j$ for $j\ge1$ and $c(1)=1$, the multiplicative extension satisfies
$$
 \sum_{i\ge1}i^{1/4}|c(i)|\ll1
$$
uniformly in $n$. Indeed each large prime contributes a nonconstant local sum $O(\ell^{-1/2}\sum_{j\ge1}\ell^{-3j/4})=O(\ell^{-5/4})$. Hence the sum of absolute values over $i>W_0$ is $O(W_0^{-1/4})$. For any $W_0\le D$, truncating the expansion of $\prod_{\ell\le D}(1-g_n(\ell))/(1-1/\ell)$ to $i\le W_0$ has the same error. This controls the local coefficients only. Passing to actual prime triples still needs the distribution estimate.
