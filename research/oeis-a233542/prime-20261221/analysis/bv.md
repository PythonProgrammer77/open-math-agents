# A level of distribution for the quartic on prime pairs, averaged in the input

This is a written proof. See [the singular series](sing.md) and [the sieve](localprime.md) for the adjoining arguments. We use $X=M^2$, $X<n\le2X$, $L=\log M$, $D=M^{.249}$. Choose $t=1,2,3,6$ as in the table in the sieve note, so that $(n-t^2,6)=1$. Write $I=[M/(3t),M/(2t)]$, $J=[X/2,2X]$, $A=t\varphi(t)$. We count primes $p\in I,\ r=n-t^2p^2\in J$ with
$$d\mid A p(p-1)(r-1)-1=G(p)$$
with weight $\log p\log r$, writing the count as $A_d(n)$. Then for each fixed $H>0$,
$$
 \sum_{X<n\le2X}\sum_{d\le D}^{\rm sf}
 \left| A_d(n)-|I|\mathfrak S_1(n) g_n(d)\right|
 \ll_H XM L^{-H}. \tag{1}
$$
The superscript means squarefree, $|I|$ denotes length, $g_n(d)$ is as in the sieve note, and $\mathfrak S_1$ is the full product in the singular series note. In particular (3) of the sieve note holds for all but $O_B(X/L^B)$ inputs for each fixed $B$, by taking $H>B+500$. This bound leaves room for exceptional inputs. The constants are ineffective.

## Splitting into progressions

Fix $t$ throughout the proof and restrict the final estimate to its inputs. If $(A,d)>1$ both terms vanish. For the other $d$, use classes $c,b\bmod d$ with
$$
 (c(c-1),d)=1,\quad b=1+\overline{Ac(c-1)}\bmod d,\quad(b,d)=1.
$$
The bar denotes multiplicative inversion. At $d=1$ use the sole pair. There are at most $d$ pairs, and for every $b$ at most $2^{\omega(d)}$ possible $c$, by the quadratic equation at each prime. When $d$ is even there are no pairs. All primes being counted exceed $D$. For each pair use only $n\equiv t^2c^2+b\bmod d$ and let $j=(n-t^2c^2-b)/d$. Write $e(s)=\exp(2\pi i s)$,
$$
 P_c(\theta)=\sum_{p\in I,\ p\equiv c(d)}\log p\, e(\theta t^2(p^2-c^2)/d),
 \qquad
 R_b(\theta)=\sum_{r\in J,\ r\equiv b(d)}\log r\,e(\theta(r-b)/d)
$$
with prime indices. The exact count for the pair is the $j$-th Fourier coefficient of $P_c R_b$. We estimate errors in absolute value even before adding pairs.

Let $K=H+20$, $Y=L^{100(K+100)}$, $W=Y^{100}$. Use disjoint outer arcs about reduced $a/q$ on the circle,
$$
  q\le M^{.499},\qquad |q\theta-a|\le d^2M^{-2+.250}.
$$
On them put $\beta=\theta-a/q,\ Z=|\beta|X/d,\ Q=q/(q,d^2)$. The inner arcs have $q\le W,\ Z\le Y$ and are contained in the outer arcs for large $M$. On the complement of the inner arcs the following three cases suffice.

## 1. Away from the outer arcs

Uniformly here $|P_c|\ll M/(dL^K)$. Retain the progression in both parts of the argument. For $i=1,2$ Dirichlet approximation with parameter $\lceil M^{1.75025}/d^2\rceil$ supplies reduced approximations $a'/s$ to $\alpha=t^2d^i\theta$ with
$$M^{.2495-(i-1) .249}<s\le 2M^{1.75025}/d^2,\qquad |\alpha-a'/s|\le1/s^2.$$
Indeed $s\le M^{.2495-(i-1) .249}$ would give $|st^2d^i\theta-a'|\le d^2M^{-1.75025}$ with $st^2d^i\le36 M^{.4985}$ and hence an outer arc, after reduction.

We use [Vaughan's identity, the multiplicative large sieve and Bombieri–Vinogradov](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/). Prime powers beyond primes cost $O(M^{1/2}L^2)$ on replacing prime weights by $\Lambda$. For clarity the identity here is
$$
 \Lambda=\mu_{\le U}*\log-\mu_{\le U}*1*\Lambda_{\le U}
 +\Lambda_{\le U}+\mu_{>U}*1*\Lambda_{>U}.
$$
This follows from $\log=1*\Lambda$ and $\mu*1$ being the convolution identity. Take $U=M^{.24925}$. The third term has empty support on $I$. Split the remaining terms into dyadic boxes $u\asymp B,v\asymp C,BC\asymp M$ with $uv\in I$. Type I from the first two terms has $u\le U^2$ and inner coefficient $1$ or $\log v$. Whenever $u>U$ in this type use the Type II estimate below, since then $v\gg M/U^2>U$. The last term directly gives Type II, with $u,v>U$, grouping $\mu_{>U}*1$ together. All coefficients at $j$ are $\ll L\tau(j)$, with squared sums $\ll BL^5$ on a dyadic interval of scale $B$ since $\tau^2\le\tau_4$ and the elementary 4-fold divisor sum is $\ll BL^3$.

For Type I with $u\le U$, write $v=v_0+dj$ in the forced class. Use $i=1$ so the quadratic coefficient in $j$ is $\alpha u^2$. Cauchy and squaring the inner sum give a squared bound
$$
 M^{o(1)} B \{M/d+(MB/(ds)+1)(C/d+s)\}.
$$
Indeed the off-diagonal shifts $h\ll C/d$ give geometric sums bounded by $O(\min(C/d,1/\|2\alpha h u^2\|))$, with $\|\cdot\|$ distance to an integer. The multiplicity of $hu^2=j'$ is at most $\tau(j')$ and $j'\ll MB/d$. In any block of length $\lfloor s/4\rfloor$ the points $2\alpha j'$ are separated modulo one by $\ge1/(2s)$ by comparison with $2a'/s$. This proves the bound, including arbitrary interval ends from partial summation for the logarithm. After division by $(M/d)^2$ it is
$\ll M^{o(1)}(dB/M+B/s+dB^2/M+d^2s B/M^2)$
by expansion. In fact the $B/s$ term here follows from $BC\asymp M$. All exponents save a fixed power since $B\ll M^{.24925}$.

For a Type II box sum $S$, Cauchy in $u$, then expansion in $v,v'$ and another Cauchy over the $O(C^2/d)$ pairs with $v\equiv v'\bmod d$ give
$$
 |S|^4\ll M^{o(1)} B^2 (C^2/d)
 \{CB^2/d^2+C^2B/d^2+(BC^2/(d^2 s)+1)(B/d+s)\}. \tag{2}
$$
The braces bound the sum of squares of the unweighted inner sums in $u$ over pairs. Equal $v,v'$ cost $O(CB^2/d^2)$. For the others write $u=u_0+dj$ in the forced class. Now use $i=2$, so the coefficient of $j^2$ is $\alpha(v^2-v'^2)/d$. The length term costs $O(C^2 B/d^2)$ and the shifts give $j'=h|v^2-v'^2|/d\ll BC^2/d^2$ with multiplicity $\ll\tau(dj')^2$ by factoring the difference of squares. All intersections of product constraints remain intervals. Applying the same spacing estimate proves (2). After dividing by $(M/d)^4$ the result is
$$
 \ll M^{o(1)}(d/C+d/B+1/s+d^3s/M^2)
$$
where the expanded terms $d/B$ and $d^2/(BC^2)$ are absorbed. The saving is a fixed power since both variables are $\gg M^{.24925}$. The same calculation at $d=1$ works for any divisor-bounded coefficients and any $s\gg1$ satisfying the indicated approximation accuracy.

## 2. Outer arcs with $Q>Y$ or $Z>Y$

Again we show $|P_c|\ll M/(dL^K)$. Take $U=M^{.333}$. Transfer Type I boxes with $u>U$ to Type II as before. For the Type II bounds we can swap variables in a box to have $C\gg M^{1/2}$, and we have $B,C\gg M^{.333}$. In the remaining Type I boxes $B\ll M^{.333}$ so $C\gg M^{.667}$. All variables are units modulo $d$.

Within a fixed unit class of $u\bmod d$, write $v=v_0+dj$ in the forced class. For Type I the phase is $\theta t^2 E v^2/d$ up to a constant, $E=u^2$. For Type II apply Cauchy to remove the $v$ coefficient and open $u,u'$ in that class, so $E=u^2-u'^2$. In both cases the quadratic coefficient in $j$ is $\alpha=t^2d E\theta$. Put $N'=C/d\gg M^{.251}$ and $R=10(K+100)$.

Here is the inverse estimate used for the sum in $j$ on any subinterval of length $O(N')$. If its absolute value exceeds $N'/L^R$, then
$$
 \frac q{(q,t^2 dE)}\le L^{4R+10},\qquad Z|E|/B^2\ll L^{4R+10}. \tag{3}
$$
In fact approximate $\alpha$ by reduced $a'/s$ by Dirichlet with parameter $\lceil (N')^2/L^{4R+10}\rceil$. Differencing once and using the same spacing bound as above gives a squared bound
$$
 \ll N'+L(N'/s+1)(N'+s),
$$
also for bounded $s$ by trivial estimation. This forces $s\le L^{4R+10}$, and $|s\alpha-a'|\le L^{4R+10}/(N')^2$. Now
$$
 |st^2dEa-qa'|
 \ll \frac{L^{4R+10}}{(N')^2}(q+qZ)=o(1),
$$
since $|E|\ll B^2$, $q\le M^{.499}$, $qZ\le dM^{.250}\le M^{.499}$ and $(N')^2\gg M^{.502}$. The integer on the left vanishes, so $q/(q,t^2dE)\mid s$ and $s t^2 d |E\beta|\le L^{4R+10}/(N')^2$. These give (3).

For Type I, if $Z>Y$ the second condition fails. If $Q>Y$, the mean of $\sqrt{(q,t^2d u^2)/q}$ over $1\le u\ll B$ is $\ll_t \tau(Q)/\sqrt Q$. Indeed remove $(q,d^2)$, bound $\sqrt{(Q,u^2)}\le(Q,u)$, and sum by divisors. The proportion meeting the first condition is therefore $\ll_t L^{2R+5}\tau(Q)/\sqrt Q$. In either case the average normalized absolute inner bound is $\ll L^{-R}$, using $\tau(Q)\ll Q^{1/10}$ and the trivial bound on the exceptional set. Cauchy with the coefficient squared norm and partial summation for an inner logarithm now suffice.

In Type II put $N=B/d\gg M^{.084}$ and write $u=u_0+di,\ u'=u_0+di'$. If $Z>Y$ the second condition of (3) restricts the fraction of pairs to $\ll 1/N+L^{4R+10}/Y$, since $|E|\gg Bd|i-i'|$. If $Q>Y$ use
$$
 \sqrt{(q,t^2d E)/q}\ll_t Q^{-1/2}\sqrt{(Q,(i-i')(2u_0+d(i+i')))}.
$$
Its average over the box of pairs is $\ll_t\tau(Q)^2(Q^{-1/2}+1/N)$. For each $w\mid Q$ dividing the product split $w=w_1w_2$ with $w_1\mid i-i'$, $w_2\mid 2u_0+d(i+i')$. The latter congruence requires $(d,w_2)\mid2u_0$, so $(d,w_2)\le2$. Counting the two coordinates $i-i'$ and $i+i'$ gives
$\ll(N/w_1+1)(2N/w_2+1)\ll N^2/w+N$ pairs. Summing with weight $\sqrt{w/Q}$ proves the assertion, even if $Q>N$. Multiply the average by $L^{2R+5}$ to bound the fraction meeting the first condition of (3). Using $\tau(Q)^2\ll Q^{1/10}$ for the first term and $\tau(Q)^2\le M^{o(1)}$ for the second, the average normalized absolute inner bound is again $\ll L^{-R}$.

For precision about coefficient losses, let $U_i,V_i$ denote the sums of squared coefficients of $u,v$ in a matched pair of classes (here $i$ labels the classes). The squared sum of this Type II box in those classes is
$$
 \ll V_i U_i N' N L^{-R/2}.
$$
Indeed after the first Cauchy apply Cauchy to the weighted pairs and use the trivial normalized supremum bound along with the average just proved. Summing square roots over the classes by Cauchy costs at most $\ll (M/d)L^5 L^{-R/4}$. This gives the required saving even after the $O(L^2)$ boxes.

For cases 1 and 2 together, Bessel and Cauchy bound the sum of absolute errors per pair by
$$
 \ll (X/d)^{1/2}\frac{M}{d L^K}\|R_b\|_2
 \ll \frac{XM}{d^2 L^{K-1}},
$$
where the norm is on the circle and the trivial squared norm is $\ll (X/d)L^2$. Summation over pairs and $d$ suffices for (1).

## 3. Large common factors of the two moduli

It remains outside the inner arcs to handle $q>W,\ Q\le Y,\ Z\le Y$. Call this set $\mathcal E_d$. Put $h=(d,q)$, so $h>\sqrt{W/Y}$ and $q\mid h^2 Q$ by squarefreeness of $d$. Use the trivial $P_c\ll ML/d$. Bessel for each pair and Cauchy over $c$, using the multiplicity bound on $b$, give total error at $d$ at most
$$
 \ll \frac{ML\sqrt X}{d}
 \left(2^{\omega(d)}\sum_{b\bmod d}^{*}\int_{\mathcal E_d}|R_b|^2\right)^{1/2}.
$$
It suffices by Cauchy over $d$ to bound
$$
 \mathcal T=\sum_{d\le D}^{\rm sf}\frac{2^{\omega(d)}}d
   \sum_{b\bmod d}^{*}\int_{\mathcal E_d}|R_b|^2
 \ll X L^{-2H-10}.
$$

Fix $q,\beta$. Form the progression vector on residues modulo $dq$ with entries the sums of $\log r\,e(\beta r/d)$ in that class. It is supported on units since $r>dq$. For each unit $b$ sum the entries on $b+dj$ against $e(aj/q)$, $j\bmod q$. This gives $R_b$ up to a unit phase. Expand the vector in Dirichlet characters modulo $dq$. If $\ell\mid h$ and the conductor lacks the full $\ell$-part of $dq$, the character vanishes from the sum at every reduced $a$. Indeed the shift $j\mapsto j+q/\ell$ preserves the character including its zero set since $\ell^2\mid dq$, and changes the phase by $e(a/\ell)$. Project out all these terms first.

For conductor $s$ put $h_s=\prod_{\ell^2\mid s}\ell$. The retained characters have $h\mid h_s$ and $h_s/h\mid Q$, since every additional squared prime comes from $q$ alone. Applying Parseval over **all** $a$ to the projected vector and then character orthogonality gives
$$
 \sum_{a\bmod q}^{*}\sum_{b\bmod d}^{*}|R_b(a/q+\beta)|^2
 \le \frac q{\varphi(dq)}
 \sum_{\substack{s\mid dq,\ h\mid h_s\\h_s/h\le Y}}
 \sum_{\chi\bmod s}^{\rm prim}
 \left|\sum_{r\in J}\log r\,\chi(r)e(\beta r/d)\right|^2 .
$$
Here $r$ is still prime and a primitive character induces only one character for this modulus. Use $q/\varphi(dq)\ll L/d$ and integrate in $\gamma=\beta/d$ over $|\gamma|\le Y/X$, with Jacobian $d$.

For fixed $s$ there are at most $Y$ possible $h$ by the quotient condition. For each $h$ there are $\le Y\tau(h^2)$ choices of $q$, and
$$
 \sum_{d\le D,\ h\mid d}2^{\omega(d)}/d\ll\tau(h)L^2/h.
$$
Consequently the total multiplier of any fixed conductor in the integral is $\ll L^3Y^2(W/Y)^{-1/4}$ using $\tau(h)\tau(h^2)\ll h^{1/2}$. All conductors are $\le M^{.748}$. For each $\gamma$, the multiplicative large sieve bounds the sum of squares over all these primitive characters by
$\ll (X+M^{1.496})XL^2$, since the coefficient sequence has length $O(X)$ and squared norm $\ll XL^2$. This proves
$$\mathcal T\ll XL^5 Y^3(W/Y)^{-1/4},$$
as required.

## 4. Inner arcs

On $q\le W,\ Z\le Y$, approximate both sums by the corresponding integrals times the complete prime means. For $P_c$ these are
$$
 \int_I e(\beta t^2(u^2-c^2)/d)\,du,\qquad
 \frac1{\varphi(dq)}\sum_{v\bmod dq,\ v\equiv c(d)}^{*}
 e(a t^2(v^2-c^2)/(dq)).
$$
Use the analogous linear formula for $R_b$. Let $\Delta_N(j)$ be the maximum discrepancy of the log-weighted prime count from length divided by $\varphi(j)$ over unit classes mod $j$ and intervals in $[1,2N]$. Partial summation bounds the respective errors by $O(q(1+Y)\Delta_N(dq))$ with $N=M,X$. Each original sum and each approximation is $\ll NL/d$ by the count of lifts and $dq/\varphi(dq)\ll L$. The product error integrated over arcs of width $2dY/X$, including all numerators, is therefore bounded per coefficient by
$$
 L^{O_H(1)}\sum_{q\le W}\left(\Delta_M(dq)+(M/X)\Delta_X(dq)\right).
$$
For each $d$ there are $O(X)$ pairs of an input and a compatible class. For fixed $q$ the moduli $dq$ are distinct and $\le DW\le M^{.26}$. Bombieri–Vinogradov with arbitrarily large fixed log saving therefore gives a total $\ll_H XM L^{-H}$. For the interval maximum use subtraction and a grid of step $N/L^J$ for a sufficiently large fixed $J$. At each positive grid point the fixed-endpoint theorem covers all these moduli. Sum over $O(L^J)$ endpoints with a correspondingly larger saving. Between grid points monotonicity bounds the error by adjacent discrepancies plus $O(N/(\varphi(dq)L^J))$, also using the zero endpoint. Summation of this last term costs at most $O(NL^{2-J})$ for each $q$. The coprime-weight center in the cited version can be replaced by length over $\varphi$ by the usual prime number theorem with arbitrary log savings and the $O(L^2)$ discarded weight of prime powers supported on prime divisors of the modulus. Removing higher prime powers in that theorem costs $\ll M^{.26}N^{1/2}L^2$ in the modulus sum.

After summing over reduced numerators first, the coefficient is
$$
 \frac{d}{\varphi(d)^2}T_d(n,W)
 \int_{|\gamma|\le Y/X}
   \int_I e(\gamma t^2 u^2)\,du
   \int_J e(\gamma v)\,dv\ e(-\gamma n)\,d\gamma .
$$
Here $T_d$ is derived in the singular series note, including the zero mean at $(q,d)>1$. The two integrals are $O(M/(1+X|\gamma|))$ and $O(X/(1+X|\gamma|))$. Fourier inversion on extending to the line gives $|I|$ since $n-t^2u^2$ is interior to $J$ throughout. The tail costs $O(M/Y)$, and $|T_d|\ll(\log(2W))^2$ by its Euler factors. Summing the error over classes, inputs and $d$ is acceptable since $\sum_{d\le D}d/\varphi(d)^2\ll L^3$ and the compatible pair count per $d$ is $O(X)$.

For a fixed input there are exactly $\nu_n(d)\le4^{\omega(d)}$ compatible pairs. Hence (4) in the singular series note, with divisor weight exponent 2 and $W$ in place of its cutoff (a constant rescaling of the log), replaces $T_d$ by $\mathfrak S_d$ with total cost $\ll_H XM L^{-H}$, using Cauchy over inputs and $d/\varphi(d)^2\ll L^2/d$. Finally
$$
 \nu_n(d)\frac{d}{\varphi(d)^2}\mathfrak S_d(n)=g_n(d)\mathfrak S_1(n)
$$
prime by prime. This proves (1). The theorem gives no lower bound for the contribution of primes among the sifted outputs.
