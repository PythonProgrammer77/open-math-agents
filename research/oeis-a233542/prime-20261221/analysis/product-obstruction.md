# Squarefree composites at the two-prime index cutoff

Use $X=M^2$, $L=\log M$, $D=M^{.495}$ and fix one input class $n_0\bmod6$. Take $t,I_1,I_2$ as in [the nine-factor theorem](nine.md). Write
$$
 k=tab,\qquad B=t\varphi(t)a(a-1)b(b-1),\qquad
 r=n-k^2,\qquad F=B(r-1)-1,
$$
where $a\in I_1,b\in I_2,r$ are prime. Here $P^-$ denotes the least prime divisor and $\Omega$ counts prime factors with multiplicity.

**Theorem.** For $\gg X$ inputs $X<n\le2X$ in the fixed class, there are $\gg M/L^4$ distinct such indices with
$$
 F\text{ squarefree},\qquad P^-(F)>D,\qquad 2\le\Omega(F)\le7 .
 \tag{1}
$$
In particular, on each of these inputs a common pointwise lower weight for the primality indicator depending only on the vector $(\mathbf 1_{d\mid F})_{d\le D}$ and the indicator of squarefreeness cannot give a positive sum. This is the [same obstruction](obstruction.md) as for a single prime in the index. The theorem gives no upper bound on the number of prime outputs. Its proof averages over the indices and the input. It gives neither uniformity in the input nor a count with any individual pair $a,b$ fixed.

## Distribution as the two index primes vary

Use the set $\mathcal K$ of allowable pairs $a,b$ with the further restriction $a\equiv1\bmod6$, so $6\mid B$. By the prime number theorem in fixed progressions $|\mathcal K|\asymp M/L^2$. Take the prime $r$ in $\mathcal J=(X,5X/4]$ and $r\equiv c=n_0-t^2\bmod6$. This is a unit class and all resulting inputs $n=k^2+r$ lie in the prescribed interval and residue class.

For squarefree $d$ with $(d,6B(B+1))=1$, put
$$
 R_d(B)=\#\{r\text{ prime in }\mathcal J:r\equiv c\bmod6,\ d\mid F\}
             -\frac{P_0}{\varphi(d)},\qquad
 P_0=\frac1{\varphi(6)}\int_{\mathcal J}\frac{du}{\log u}.
$$
We claim for every fixed $H>0$ that
$$
 \sum_{(a,b)\in\mathcal K}
 \ \sum_{\substack{d\le M^{1.496}\\d\ {\rm squarefree}\\(d,6B(B+1))=1}}
 |R_d(B)|\ll_H M^3L^{-H}. \tag{2}
$$

Indeed the condition on $r$ gives one unit class modulo $6d$, reducing to $1+B^{-1}$ modulo $d$. All $r$ here exceed $6d$. In the character expansion the principal term is handled by the prime number theorem with arbitrary log savings and $\sum_{d\le M^{1.496}}1/\varphi(d)\ll L^2$. Group the other characters by their primitive conductor $s\mid6d$. Write $s'=s/(s,6)$ so $s'\mid d$, and denote by $x_s(B)$ the class $c\bmod(s,6)$ and $1+B^{-1}\bmod s'$. Set
$$
 Z_s(x)=\frac1{\varphi(s)}
 \sum_{\chi\bmod s}^{\rm prim}\overline{\chi(x)}
 \sum_{r\in\mathcal J,\ r\ {\rm prime}}\chi(r).
$$
Each primitive character induces a single character for each modulus $6d$ divisible by $s$, with precisely the same prime sum. Applying the triangle inequality **after** grouping by conductor, the cost of the multiples for any given $s,B$ is bounded by
$$
 \sum_{\substack{d\le M^{1.496}\\s\mid 6d}}\frac{\varphi(s)}{\varphi(6d)}
 \ll L^2
$$
by writing $6d=se$ and using $\varphi(se)\ge\varphi(s)\varphi(e)$. Thus it suffices to bound, allowing extra powers of $L$,
$$
 \sum_{\substack{1<s\le6M^{1.496}\\s\ {\rm squarefree}}}
       \sum_{x\bmod s}^{*}m_{s,x}|Z_s(x)| ,
 \quad m_{s,x}=\#\{(a,b)\in\mathcal K:(s',B(B+1))=1,\ x_s(B)=x\}.
 \tag{3}
$$
The star denotes unit classes. For $s\le L^J$ with any fixed exponent $J>0$, [Siegel–Walfisz](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/) gives $Z_s(x)\ll_{J,A} X L^{-A}$ for arbitrary $A$, using partial summation and summing over at most $L^J$ residue classes for each nonprincipal character.

In a dyadic block $T<s\le2T$ of squarefree conductors with $T\ge L^J$, orthogonality followed by the [multiplicative large sieve](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/) gives
$$
 \sum_{s,x}^{*}|Z_s(x)|^2\ll (X+T^2)X/T .
 \tag{4}
$$
Indeed each squared primitive prime sum has coefficient $1/\varphi(s)\le (s/\varphi(s))/T$ and the sequence has length and squared norm $O(X)$.

For $T\le M^{.1}$ we have $m_{s,x}\ll 2^{\omega(s')} M/s'$. For fixed $a$ the prescribed $x$ fixes $B$ modulo $s'$, with no solutions if $x-1$ is a nonunit there. The coefficient of $b(b-1)$ must be a unit, so there are at most $2^{\omega(s')}$ possible classes for $b$ by the quadratic equation at each prime. Each class allows $O(M^{1/2}/s')$ integers in $I_2$. Using $\sum_x m_{s,x}\le M$ for each $s$ gives
$$
 \sum_{s,x}^{*} m_{s,x}^2 \ll M^2 L^2
$$
since $s'\ge s/6$ and $\sum_{s\le2T}2^{\omega(s)}/s\ll L^2$. By Cauchy and (4), this part of (3) costs $O(M^3 L/\sqrt T)$ per block.

For $T>M^{.1}$ use the collision bound
$$
 \sum_{s,x}^{*}m_{s,x}^2\ll (MT+M^2)M^{o(1)}.
$$
Indeed equal classes require $s'\mid B_1-B_2$. If the two values of $B$ differ this allows only $M^{o(1)}$ choices of $s$, by the divisor bound and the bounded factor $(s,6)$. Each value $B$ has at most $\tau(B)^2=M^{o(1)}$ representations because both $a$ and $b$ divide $B$, so equal values cost $M^{1+o(1)}T$. Cauchy and (4) now cost
$$
 \left((MT+M^2)M^2(T+M^2/T)\right)^{1/2}M^{o(1)}
 \ll M^{2.996+o(1)}
$$
per block, using $M^{.1}<T\le6M^{1.496}$. Taking $J$ sufficiently large and absorbing the logarithmic factors proves (2).

## A mandatory divisor

Use the proof of (2) in [the single-prime obstruction](obstruction.md) with $d_0=6$, the present $B$ and $r$ interval, summing the sieve bounds over $(a,b)\in\mathcal K$ before estimating any remainders. Take
$$
 M^{.4955}<P<M^{.496},\qquad z=M^{.4951},\qquad
 L_0=M,\qquad y=M^{.506}.
$$
Here $P$ is a mandatory prime divisor of $F$. Omit all $P\mid6B(B+1)$. There are only boundedly many such primes in the indicated interval and $\sum_P1/(P-1)\gg1$ uniformly. The local densities for divisibility of $F$ are $g(\ell)=1/(\ell-1)$ away from $6B(B+1)$ and zero at its prime factors, since $r$ is prime, $r>y$, and $6\mid B$. These densities are for fixed $a,b$ and variable $r$.

In detail, the initial lower sieve uses level $L_0$ and cutoff $z$, with $s=1/.4951\in(2,3)$. The upper sieve for the loss at $\ell\ne P$, $z\le\ell<y$, uses level $L_0/\ell$ and cutoff $(L_0/\ell)^{1/3}$. All required active moduli are squarefree and at most $PL_0\le M^{1.496}$. They occur with bounded multiplicity for each pair $a,b$, since only $P$ and possibly $\ell$ can be at least $z$. The independent marks of the cited proof cost at most $O(L^2)$ on the remainders, so (2) gives the required aggregate saving.

Let $V(z)=\prod_{\ell<z}(1-g(\ell))$. Normalize by the sum of $P_0 V(z)2e^\gamma/((P-1)s)$ over the pairs and $P$, which is $\gg XM/L^4$ since $V(z)\gg1/L$. For the weight (6) there with $R=7$, $l=.4955$, $\xi=.506$, the normalized lower bound from (7) there is at least
$$
 \log(s-1)-
 \frac{(1-.4951/.506)\log(.506/.4951)}
      {\lambda(1-.506)}-o(1),
 \qquad \lambda=7-(4-.4955)/.506 .
$$
Here $\log(s-1)>.0195$, $\lambda>.074$ and the loss before the $o(1)$ is below $.013$, so the bound is positive.

Since $B\asymp M^2$ and $1<F<M^4$, the squarefree deletion in that proof costs $O(M^2/z+M^{3/2}+M^{1+o(1)})$ per pair, negligible in aggregate. On the remaining survivors a positive weight forces $\Omega(F)\le7$ by the bound $F/P<M^{4-.4955}$. It also forces compositeness since $P$ is a proper divisor. Each $F$ has only boundedly many possible mandatory primes, proving the required first moment $\gg XM/L^4$.

## A positive proportion of inputs

Let $N(n)$ count the pairs from $\mathcal K$ meeting the specified conditions, including (1) and the restrictions on $r$. For two distinct pairs the four affine forms in $n$ are $n-k_i^2$ and $B_i(n-k_i^2-1)-1$ for $i=1,2$. Their rational roots are distinct as $|k_1^2-k_2^2|\gg M$. The same upper sieve as in the single-prime proof gives a bound
$$
 \ll X L^{-4}\left(\frac{|E|}{\varphi(|E|)}\right)^4
$$
for simultaneous avoidance of primes through $X^{1/1280}$, where $\Delta=k_1^2-k_2^2$ and
$$
 E=\Delta B_1(B_1+1)B_2(B_2+1)
 [B_1(\Delta+1)+1][B_2(1-\Delta)+1]
 [B_1B_2\Delta+B_2-B_1].
$$
This is a fixed nonzero polynomial in the four prime variables and does not vanish at the distinct pairs. For independent uniform pairs from $\mathcal K$, and squarefree $u\le M^{1/6}$, the probability of distinct pairs with $u\mid E$ is $\ll C^{\omega(u)}u^3/\varphi(u)^4$. Indeed the polynomial has $O(\ell^3)$ zeros modulo each prime $\ell$ by the polynomial root bound, enlarging the constant at the finitely many content primes. The Chinese remainder theorem and Brun–Titchmarsh in each coordinate give the claim, using the unrestricted prime count as an upper bound in a given class even in the first interval. The fixed restriction $a\equiv1\bmod6$ changes the denominator by only a bounded factor.

As before, expanding the fourth power gives coefficients $\ll C_1^{\omega(u)}/u$ on squarefree $u\mid E$. The expected contribution through $M^{1/6}$ is bounded by $\prod_\ell(1+CC_1\ell^2/(\ell-1)^4)<\infty$. Larger divisors contribute $O(M^{-1/6+o(1)})$ pointwise. Thus
$$
 \sum_n N(n)^2\ll X|\mathcal K|+ XL^{-4}|\mathcal K|^2
 \ll XM^2/L^8 .
$$
Cauchy–Schwarz with the first moment proves the theorem.

## Corollary with at most three factors

A separate consequence of (2) is that for $\gg X$ inputs in each specified class, $\gg M/L^4$ distinct indices in this family satisfy
$$
 F\text{ squarefree},\qquad P^-(F)\ge M^{.4},\qquad \Omega(F)\le3.
$$
These outputs may be prime. The set of inputs need not be the same as in (1).

To prove this use no mandatory divisor. Sieve $F$ on the same primes $r$ for each fixed pair $a,b$, summing the errors by (2). Set
$$
 L_0=M^{1.496},\qquad z=M^{.4},\qquad s=3.74,\qquad
 \eta=1.00005,\qquad y=L_0^{1/\eta},\qquad
 \lambda=4-4\eta/1.496.
$$
Use the same local densities and marks. Normalize by the sum of $C_B=P_0 V(z)2e^\gamma/s$ over the pairs, which is $\gg XM/L^4$. The lower sieve at level $L_0$ and cutoff $z$ gives normalized main term at least $\log(s-1)-o(1)$ since $2<s<4$. On survivors insert
$$
 1-\lambda^{-1}
   \sum_{\substack{z\le\ell<y\\\ell\mid F}}
     (1-\log\ell/\log y).
$$
For the loss at $\ell$, sieve to $(L_0/\ell)^{1/3}\le z$ at level $L_0/\ell$. The inequality between cutoffs follows from $s<4$, and the new cutoff still exceeds a fixed positive power of $M$. The upper main term for divisibility by $\ell$ is at most $(1+o(1))C_Bg(\ell)/(1-\log\ell/\log L_0)$. Since $\ell$ is the largest prime of the combined active modulus and that modulus is at most $L_0$, the remainder cost is again covered by (2). The weight factor $1-\log\ell/\log y$ is at most $1-\log\ell/\log L_0$, and $\sum_{z\le\ell<y}g(\ell)\le\log s+o(1)$ uniformly. Thus the net normalized main term is at least
$$
 \log(s-1)-\frac{\log s}{\lambda}-o(1)>.012
$$
for large $M$. The same squarefree deletion applies. On squarefree survivors the weight is nonpositive when $\Omega(F)\ge4$, by $F<M^4$. This proves the first moment lower bound. The second moment argument above applies unchanged because every form must still avoid primes through $X^{1/1280}$. This proves the corollary.
