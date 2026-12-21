# Three factors for the large-prime family on a positive proportion of inputs

Let $X=M^2$, $X<n\le2X$, $L=\log M$, and
$$
 \lambda=\frac{M\log\log\log M}{\log X}.
$$
Fix $2/3<\beta<1$, $0<a<b<1-\beta$, $0<\alpha<1/6$. Use indices
$$
 M/4\le k=pt\le M/2,\qquad M^a\le t\le M^b,\qquad
 p>M^\beta,\quad p\equiv5\bmod12,\quad p\text{ prime}.
$$
Put $m=n-k^2$ and $F=k\varphi(k)\varphi(m)-1$. Require $(k,n)=1$, $P^+(m)>X^{1-\alpha}$ and $F$ squarefree, where $P^+$ denotes the largest prime factor. For each row separately let $S(n)$ count these indices meeting the extra conditions on the least prime factor $P^-(F)$ and the factor count $\Omega(F)$.

| $P^-(F)$ | $\Omega(F)$ |
|---|---|
| $\ge M^{.4}$ | $\le3$ |
| $>M^{.495}$ | $2\le\Omega(F)\le7$ |

**Theorem.** In each fixed residue class $n_0\bmod6$, for $1\le h\le6$ integral,
$$
 \sum_{\substack{X<n\le2X\\ n\equiv n_0(6)}} S(n)^h\asymp X\lambda^h .
$$
In particular $\gg X$ inputs in each class have $S(n)\gg\lambda$. The constants may depend on the fixed parameters. The first row allows primes and the second gives only composites. This is an averaged result and the two sets of inputs need not coincide. The specialization $\beta=3/4$ keeps the proposed prime cutoff.

## Proof

Use the upper moment bounds in [the restricted moment proof](restricted.md), since both rows have $P^-(F)\ge X^{.12}$. It remains to prove the first moment lower bounds. We transfer the conductor estimate and both sieve arguments from [the two-prime index proof](product-obstruction.md), retaining the cofactor average of the restricted moment proof.

Fix $t_0\in\{1,2,3,6\}$ divisible by 2 exactly when $n_0$ is odd and by 3 exactly when $3\nmid n_0$. Restrict to $t=t_0 v$ with $(v,6)=1$. Thus $k^2\equiv t_0^2\bmod6$ and $(n_0-t_0^2,6)=1$. Use
$$
 \varepsilon=\min(.001,\alpha),\qquad
 M^{\varepsilon/2}\le c\le M^\varepsilon,\qquad
 (c,6k)=1,\qquad 6\mid\varphi(c).
$$
Take $T_c=X/c$ and $m=cq$ with $q$ prime in $(T_c,5T_c/4]$ and $q\equiv (n_0-t_0^2)c^{-1}\bmod6$. This is a fixed unit class for each $c$. Then $X<n=k^2+cq<2X$ is in the correct class, $q>X^{1-\alpha}$, $q>k,c$ and $(k,n)=1$. We have
$$
 B=k\varphi(k)\varphi(c)=t\varphi(t)\varphi(c)p(p-1),\qquad
 F=B(q-1)-1,\qquad M^{2-o(1)}\ll B\ll M^{2+\varepsilon}.
$$
The lower bound uses $k/\varphi(k)\le\tau(k)=M^{o(1)}$. Also $F<M^4$ and $F\gg M^{4-\varepsilon-o(1)}$. For given $n,k$ the large prime $q$ and cofactor $c$ are unique, as are $p,t$.

### Conductor estimate for fixed cofactor

For $d$ squarefree with $(d,6B(B+1))=1$, let $R_{d,c}(B)$ be the count of these primes $q$ with $d\mid F$ minus
$$
 \frac{P_c}{\varphi(d)},\qquad
 P_c=\frac1{\varphi(6)}\int_{T_c}^{5T_c/4}\frac{du}{\log u}.
$$
Uniformly for each allowed $c$ and any fixed $H>0$,
$$
 \sum_{k}\ \sum_{\substack{d\le M^{1.496}\\d\ {\rm squarefree}\\(d,6B(B+1))=1}}
        |R_{d,c}(B)|\ll_H M T_c L^{-H}.
 \tag{1}
$$
Here $k$ ranges over the indicated index family for this $c$, before choosing $q$.

To see this, repeat (2)–(4) of the two-prime index proof. The primes $q$ exceed $6M^{1.496}$ and $6\mid B$. The principal characters and primitive conductors $s\le L^J$ cost arbitrary logarithmic savings as there, uniformly since $T_c\ge M^{1.999}$. The large sieve bound in a block $U<s\le2U$, $U\ge L^J$, is now $O((T_c+U^2)T_c/U)$ for the sum of the squared primitive discrepancies over classes. The same $O(L^2)$ cost covers multiples of a conductor.

For $U\le M^{.1}$, put $s'=s/(s,6)$. A given permissible class of $q\bmod s$ fixes $B\bmod s'$. For fixed $t$ this gives at most $2^{\omega(s')}$ classes of $p\bmod s'$ by the quadratic equation, because the coefficient must be a unit. As $M/t\gg s'$, the number of indices per class is at most
$$
 \ll 2^{\omega(s')} \sum_{M^a\le t\le M^b}\frac{M}{t s'}
 \ll 2^{\omega(s')}ML/s'.
$$
There are at most $M$ indices per conductor. The sum of squared class multiplicities is thus $O(M^2 L^3)$ by $\sum_{s\le2U}2^{\omega(s)}/s\ll L^2$. Cauchy costs $O(M T_c L^{3/2}/\sqrt U)$ per block. For $U>M^{.1}$ the collision bound remains $(MU+M^2)M^{o(1)}$, since equal classes imply $s'\mid B_1-B_2$ and each fixed $B$ permits at most $\tau(B)$ choices of $k$. As $T_c\le X$, the large blocks therefore cost at most $M^{2.996+o(1)}$ each. This saves a fixed power against $M T_c\ge M^{2.999}$. Increasing $J$ absorbs the logarithmic costs and proves (1).

### Sieve and summation

For the first row use the last section of [the two-prime index proof](product-obstruction.md) with level $M^{1.496}$ and cutoff $M^{.4}$. For the second use its mandatory prime $M^{.4955}<P<M^{.496}$, level $M$ and cutoff $M^{.4951}$. In both arguments $q$ is larger than the sieve range, and the same densities $g(\ell)=1/(\ell-1)$ away from $6B(B+1)$ and zero otherwise apply. The normalized positive margins there use $F<M^4$ and are unchanged. The mandatory prime, when used, is still a proper divisor, with only boundedly many choices per output. All combined active moduli are squarefree through $M^{1.496}$, and the total error for fixed $c$ is covered by (1) with arbitrarily large savings.

For squarefree deletion at either cutoff $z$, primes $z\le\ell\le M^{3/2}$ with $\ell^2\mid F$ cost $O(T_c/z+M^{3/2})$ possible $q$ per index. Larger primes give $F=j\ell^2$ with $j\le M$ and $j\ell^2\equiv-1\bmod B$. There are at most $4^{\omega(B)}$ classes per $j$ and $O(1+M^2/B)=M^{o(1)}$ possible $\ell$ per class, for total cost $M^{1+o(1)}$. The resulting losses are negligible uniformly in $c$.

Writing $H_0(B)=B/\varphi(B)$, the sieve product is $\gg H_0(B)/L$ by the Mertens calculation in [the single-prime proof](obstruction.md), uniformly for polynomially bounded $B$. Thus for each row the first moment is at least a fixed positive constant times
$$
 \frac X{L^2}\sum_c\frac1c\sum_k H_0(B)
$$
up to an error $O_H(\sum_c M T_c L^{-H})$ for arbitrary fixed $H$.

For clarity, the remaining restricted harmonic mass is $\gg M L$. Before imposing $(c,k)=1$, the count of indices is $\asymp M$ by the prime number theorem modulo 12 summed over $t=t_0v$, $(v,6)=1$. The harmonic mass of $c$ coprime to 6 in the indicated interval is $\asymp L$. Under these independent choices, at each fixed prime $\ell>3$ the probabilities of $\ell\mid c$ and $\ell\mid v$ both tend to $1/\ell$, with bounds $O_{a,b,\varepsilon}(1/\ell)$ uniformly. For $v$ this follows by summing the uniform weight asymptotic $M/(16t\log(M/t))$ over multiples of $\ell$ with $(v,6)=1$, and bounding the harmonic sum on multiples for the uniform estimate. As $p>c$, the union bound for a common prime tends to at most $\sum_{\ell>3}1/\ell^2<1$. By the [Pollack–Pomerance argument](restricted.md) on dyadic intervals, apart from $o(1)$ of the harmonic mass of $c$ all primes through $(\log\log M)/(2\log\log\log M)$ divide $\varphi(c)$. This ensures $6\mid\varphi(c)$ and $H_0(B)\gg\log\log\log M$ by Mertens' theorem. Hence the first moments are $\gg X\lambda$ as required.

Hölder gives the lower bounds for all the stated moments. The upper second moment and Cauchy–Schwarz on inputs with $S(n)$ above a sufficiently small multiple of $\lambda$ give the positive proportion in each residue class.
