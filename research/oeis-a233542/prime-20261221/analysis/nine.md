# Nine factors for almost all inputs

Use the three primes $a,b,r$ of [the product argument](product.md), with $X=M^2$, $N=\sqrt M$, $L=\log M$, $X<n\le2X$. The prime intervals are $I_1=[N/5,N/4]$ and $I_2=[5N/(3t),2N/t]$ for $a,b$ respectively, with $t=1,6,3,2,3,6$ according as $n\equiv0,1,2,3,4,5\bmod6$. Set $k=tab$ and $r=n-k^2$. Then $M/3\le k\le M/2$ and $a,b$ are distinct. We write
$$
 F=t\varphi(t)a(a-1)b(b-1)(r-1)-1.
$$

**Theorem.** For every fixed $B>0$ and all sufficiently large $X$, except for $O_B(X/L^B)$ integers $X<n\le2X$, there are
$$
 \gg_B M/(L^4\log L)
$$
distinct indices of this form with $r$ prime and
$$
 \begin{gathered}
 F=\varphi(k^2)\varphi(r)-1=\varphi(k^2r)-1>1,\qquad
 P^-(F)\ge M^{.16},\\
 F\ \text{squarefree},\qquad \Omega(F)\le 9 .
 \end{gathered}
$$
The two equalities follow from multiplicativity, since $r>k$ and $a,b>t$. Here $P^-$ denotes the least prime divisor and $\Omega$ counts prime factors with multiplicity. These conclusions are unconditional written claims with possibly ineffective constants. Neither primality nor absence of exceptional inputs follows.

## 1. Extension of the level of distribution

We prove the distribution estimate of the product argument with $D=M^{.495}$. In particular the maximal sieve modulus is smaller by a fixed power than the prime variables $a,b$ individually. The level here refers to $M$, not to the size $M^4$ of the output. Put $K=H+20$ for desired log saving $H>0$, $V=L^{10(K+100)}$, $Y=V^{2000}$, $W=Y^{100}$. For a fixed squarefree modulus $d\le D$ put $U=N/d\ge M^{.005}$. In place of the arcs there take
$$
 Z=|\theta-h/q|X/d\le Y,\qquad
 q\le W\ \text{or}\ q/(q,d)\le Y, \tag{1}
$$
for reduced $h/q$ on the circle, requiring the $Z$ bound in both cases. The arcs are disjoint, as $q\le Wd$ and $2YW^2d^3/X=o(1)$.

We use $c_1,c_2,c_3$ for the three unit residue classes modulo $d$. Admissibility means
$$
 t\varphi(t)c_1(c_1-1)c_2(c_2-1)(c_3-1)\equiv1\bmod d .
$$
All sums below use just these triples. There are at most $d^2$ triples. For fixed $c_3$ and fixed $c_1$ there are at most $2^{\omega(d)}$ choices of $c_2$. **The same bound holds for fixed $c_3$ and fixed product $c_1 c_2$.** Indeed
$$
 c_1(c_1-1)c_2(c_2-1)=(c_1c_2)(c_1c_2+1-(c_1+c_2)).
$$
Thus the sum is determined and the two roots of the resulting quadratic give at most two ordered pairs at each prime. These bounds include the convention at $d=1$.

### The simultaneous inverse estimate

Write $P_{c_1,c_2}$ for the quadratic sum with weights $\log a\log b$ and $R_{c_3}$ for the linear prime sum at the divided frequency, as in the product argument. Off (1), we claim that at each $\theta$ and for **each** fixed $c_3$,
$$
 \sum_{c_1,c_2}|P_{c_1,c_2}(\theta)|^2
 \ll 2^{\omega(d)} d\, U^4 L^{-2K}. \tag{2}
$$
The exceptions among the class pairs are allowed to depend on $\theta$.

Take representatives $0\le c_i<d$ and write $a=c_1+di,\ b=c_2+dj$. Apply Cauchy in $b$ to remove its prime weight and open the pairs $a,a'$ in its complementary sum, so $a'=c_1+di'$. Apart from a constant phase, the inner sum over $j$ has phase
$$
 t^2\theta E (d j^2+2 c_2 j),\qquad E=(c_1+di)^2-(c_1+di')^2.
$$
Both indices range over intervals within $[-10U,10U]$. Prime indicators are retained only on the two outer variables after this Cauchy step. Call a pair $i,i'$ large if the unweighted sum over $j$ has absolute value at least $U/V$. Unless there are at least $U^2/V$ large pairs, one has $|P|^2\ll U^4 L^4/V$ by the trivial bound $O(U)$ for the large pairs and Cauchy as above.

For any class pair exceeding this exception threshold, (2) of [the quadratic inverse argument](strong.md) gives for each large pair a single $1\le s\le V^4$ such that
$$
 \|s t^2 d\theta E\|\le V^5/U^2,\qquad
 \|2s t^2 c_2\theta E\|\le V^7/U.
$$
Here $\|\cdot\|$ denotes distance to an integer. Fix $i',s$ working for at least $U/V^6$ values of $i$. Apply (3) there to each of these two polynomials in $i$ with $T=V^6$, $N$ there equal to $U$. The minimum size and maximum tolerance hypotheses hold since $U\ge M^{.005}$. Multiply the two resulting multipliers, each at most $V^{60}$, to obtain the same $m\le V^{120}$ for both. Put $f=mst^2\le V^{125}$, $\xi=f d^3\theta$. Using the quadratic and linear coefficients of the first and the linear coefficient of the second gives
$$
 \|\xi\|\le V^{400}/U^4,\quad
 \|2c_1\xi/d\|\le V^{400}/U^3,\quad
 \|4c_1c_2\xi/d^2\|\le V^{400}/U^2.
$$
The exponent 400 covers $50\cdot6+7+60$ and absolute constants. For a fixed $\theta,d,f$, let $A$ be the unique nearest integer in the first inequality, when it holds. Replacing $\xi$ by $A$ in the other two bounds costs at most a factor five. Thus the candidate numerator is common to all exceptional pairs with that $f$.

Let $g=(A,d)$, $l=d/g$ and $A'=A/g$. First suppose $l>V^{300}$. Then the first-coordinate restriction $\|2c_1 A'/l\|\le5V^{400}/U^3$ leaves
$$
 O\big(d(V^{400}/U^3+1/l)\big)
$$
possible $c_1$, since $(A',l)=1$ and $l\mid d$. This works because multiplication by 2 has at most two preimages modulo $l$. If $l\le V^{300}$, multiply the last restriction by $l$ to get
$$
 \|4(c_1c_2)A'/d\|\le5V^{700}/U^2.
$$
Set $l'=d/(d,A')$. If $l'>V^{300}$ this leaves $O(d(V^{700}/U^2+1/l'))$ possible product classes, by the same reasoning with 4 in place of 2.

If both $l,l'\le V^{300}$, then the rational
$$
 A/(fd^3)=A'/(fld^2)
$$
has reduced denominator dividing $fll'd$, since $(A',d)=d/l'$. Moreover its distance from $\theta$ is at most $V^{400}/(fd^3U^4)=V^{400}d/(fX)$. This forces (1), a contradiction. Thus for each $c_3$, by the two multiplicity bounds and summing over $f\le V^{125}$, there are
$$
 \ll 2^{\omega(d)}d V^{-175}
$$
exceptional class pairs, for large $M$. Bounding these trivially by $|P|\ll U^2 L^2$ and using the earlier saving on every other pair proves (2).

### Integrating before discarding exceptional classes

Bessel and Cauchy over at most $O(X/d)$ inputs per triple, then Cauchy over at most $d^2$ triples, bound the total error off (1) for this $d$ by
$$
 \ll d\sqrt{X/d}\left(\int_{\theta\ \mathrm{off}\ (1)}
     \sum_{c_3}|R_{c_3}(\theta)|^2
             \sum_{c_1,c_2}|P_{c_1,c_2}(\theta)|^2\,d\theta\right)^{1/2}
 \ll \frac{XM}{d}\, 2^{\omega(d)/2} L^{1-K}.
$$
Indeed $\sum_{c_3}\|R_{c_3}\|_2^2\ll XL^2$ and $U^2=M/d^2$. Summing in $d$ costs at most $O(L^2)$ beyond the factor $XM L^{1-K}$. This integration uses a pointwise bound on the sum in (2). A fixed exceptional set valid at all frequencies is unnecessary.

### Remaining arcs and the main term

For $q>W$ put $h_0=(q,d)$, so $h_0>W/Y$ and $q\mid h_0 j$ for $j=q/(q,d)\le Y$. In particular $q/(q,d^2)\le Y$ as well. The character projection and multiplicity bounds in [Part 3](bv.md) apply verbatim to the $r$ sum. Indeed $dq\le YD^2\le M^{.991}$, and the multiplicative large sieve costs $O((X+M^{1.982})XL^2)$ uniformly in the twist. The new arc union is a subset of the earlier denominator conditions, with this smaller conductor limit. The reduction to that integral is unchanged for the three-prime case by the trivial $|P|\ll U^2 L^2$ and at most $d 2^{\omega(d)}$ pairs per $c_3$, exactly as in the product argument. The extra log factor is absorbed by $W=Y^{100}$.

On $q\le W$ the main-term calculation, normalization and truncation in [the product argument](product.md) still apply. Specifically $d q\le DW\le M^{.496}<N$ with a fixed power margin. Its mean-square progression estimate for $a,b$ uses only $DW\le N M^{-c}$ with fixed $c>0$. Its mean-square estimates for $r$ have modulus at most $M^{.496}<X^{1/2-c'}$ with fixed $c'>0$. In the singular-series denominator estimate use divisor exponent 2 since the root count is bounded by $4^{\omega(d)}d$, or any larger fixed exponent with the corresponding fixed log loss. The CRT and normalized factors do not depend on the level. We conclude for every fixed $H>0$ that
$$
 \sum_{X<n\le2X}\sum_{d\le D}^{\rm sf}|A_d(n)-Jg_n(d)|
 \ll_H X M L^{-H},\quad J=|I_1||I_2|\mathfrak S_1(n),
$$
where $A_d$ has weight $\log a\log b\log r$ and $g_n$ is the product-family density.

## 2. Consequences

Apply the [linear sieve and squarefree removal](sharp.md) with this distribution estimate. Set
$$
 D_0=M^{.494},\qquad z=M^{.16},\qquad s=.494/.16,\qquad
 \eta=1.00005,\qquad y=D_0^{1/\eta},\qquad
 \lambda=10-4\eta/.494 .
$$
The interval-product estimate there applies because the local densities satisfy the same pointwise and prime-by-prime mean bounds given in the product argument. Its second-moment endpoint error $O(D^2)$ is $O(M^{.99})$, small relative to $X=M^2$. The exact preliminary sieve factor costs $M^{o(1)}$, so $D_0 Q_0\le D$. Since $2<s<4$, the lower coefficient after normalizing by $2e^\gamma/s$ is $\log(s-1)$. For each subtracted prime $\ell\ge z$ the upper cutoff $(D_0/\ell)^{1/3}$ is at most $z$ because $s\le4$, and is above a fixed power of $M$ since $\ell<y$. The net coefficient
$$
 \log(s-1)-\frac{\log s}{\lambda}>0.13
$$
is positive. On squarefree survivors the additional weight is nonpositive when $\Omega(F)\ge10$. In the removal of repeated factors use $C_{a,b}=t\varphi(t)a(a-1)b(b-1)\asymp M^2$ in place of $C_p$. There are $O(M)$ ordered pairs $a,b$ before imposing primality, so the same estimate $O(M^3/z)$ holds over all inputs, negligible even after the extra log weight. The resulting count is $\gg JV(z)/L^3$ after removal of the prime weights. Use $J\gg_B M/\log L$ and $V(z)\gg 1/L$ by the uniform local character estimate in [Section 8](product.md) to finish, observing that $k$ determines the ordered pair by the disjoint intervals.

For distinct outputs across the whole interval, each $F+1\le M^4$ has at most eight distinct prime divisors $\ge N/5$ for large $M$. Thus only boundedly many $a,b,t$ are possible, and each fixes $r$ and $n$. The theorem supplies $\gg_B M^3/(L^4\log L)$ distinct squarefree shifted totients with the displayed bounds.

## 3. Signed terms at the same level

The three signed formulas in [the polynomial-cutoff proof](polynomial.md) also hold here with the three prime weights, $J,g_n$ above and $D=M^{.495}$. The local convolution even admits a uniform absolute bound by Section 8 of the product argument. The local convolution and incomplete-period estimate work since $D^2 M^{o(1)}=o(X/L^H)$ for every fixed $H$. The trivial bound on $J$ from $d=1$ is now $O(ML^3)$. For the smoothly varying factor $\log(F/D)$ use a rectangular grid on $I_1\times I_2$. The distribution proof is uniform for subrectangles, by the same interval bounds and main-term integrals. On each of $\lceil L^T\rceil^2$ equal boxes replace this factor by its value at a corner, with error $O(L^{-T})$ from the two derivatives $O(1/N)$. The sum of absolute divisor weights through $D$ is $\ll J\sum^{\rm sf}_{d\le D}g_n(d)+O(M)\ll M L^{O(1)}$. Choose $T$ large, and then the distribution saving large enough for the union of grid boxes and their weighted sum. The convolution estimates are common to all boxes.

For fixed $t,a,b$ any cube base is $\ll M^{4/3}$ and solves $x^3\equiv-1\bmod C_{a,b}$, hence has $M^{o(1)}$ possibilities. For each higher odd prime exponent $e\ge5$ the same reasoning gives at most $e^{\omega(C_{a,b})}$ roots by cyclicity at odd prime powers. To make the bound uniform, use only fixed $e=5,7$ here. For $e\ge11$ the base is $O(M^{4/11})<a$ and there are at most $e$ roots modulo $a$. Even powers are impossible by reduction modulo 4. Each base and exponent fixes $r$ and $n$. Thus at most $M^{1+o(1)}$ inputs have any proper powers in this family. The same unestimated large-divisor tail persists.
