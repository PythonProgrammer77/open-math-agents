# Which congruences hold for typical candidates?

Write $A(k,m)=\varphi(k^2)\varphi(m)$, so the candidate is $A(k,m)-1$. Let $R(k,m)$ be the least prime that **does not** divide $A(k,m)$. All primes below $R$ force the candidate to lie in the residue class $-1$. This measures one specific reason to avoid small prime factors. The candidate can also avoid primes larger than $R$.

Put $D(n)=\log\log n/\log\log\log n$, with all logs natural. For each fixed $0<\epsilon<1$ the following hold.

* For **every** sufficiently large $n$, all but $o(\sqrt n)$ of the admissible indices have $R(k,n-k^2)>(1-\epsilon)D(n)$.
* For **almost all** $n$, all but $o(\sqrt n)$ of the indices have
$$
  (2-\epsilon)D(n)<R(k,n-k^2)\le (2+\epsilon)D(n).
$$
Here the second assertion means that on $X/2<n\le X$ one may exclude $o(X)$ inputs, and for every remaining input the number of exceptional indices is uniformly $o(\sqrt X)$.

This argument adapts the primorial method of [Pollack and Pomerance, *Phi, Primorials, and Poisson*, Lemmas 3 and 4](https://math.dartmouth.edu/~carlp/ppp7.pdf#page=2). We include the estimates giving the factor of two for the two totients.

## Lower bounds for the first missing prime

Let $L=\log\log X$ and $B=\log L$. Write $x$ for either $\lfloor\sqrt X\rfloor$ or $\lfloor X\rfloor$. If $p$ fails to divide $\varphi(t)$ then $t$ has no prime divisor $\ell\equiv1\bmod p$. For uniform $1\le t\le x$ the two cited lemmas give
$$
 \Pr(p\nmid\varphi(t))\ll
 \exp\left(-\sum_{\substack{\ell\le x\\ \ell\equiv1\bmod p}}\frac1\ell\right)
 \ll \exp(-L/(p-1)).
$$
Here and below $\ell$ runs through primes. The second estimate uses the uniform error $O(\log(2p)/(p-1))$ for the prime reciprocal sum and $\log\log x=L+O(1)$.

Taking a union bound over $p\le(1-\epsilon)L/B$ gives a proportion $O((L/B)L^{-1/(1-\epsilon)})=o(1)$. Apply this to $k$ and use $\varphi(k^2)=k\varphi(k)$. The estimate is independent of $m$ and hence holds for each $n$ in the stated interval. One can replace $\epsilon$ here by $\epsilon/2$ to account for the change from $L/B$ to $D(n)$.

Now sample $k,m$ independently in the rectangle $1\le k\le\lfloor\sqrt X\rfloor$, $1\le m\le\lfloor X\rfloor$. Since $p\nmid A$ requires both totients to miss $p$, the same calculation for $p\le(2-\epsilon)L/B$ gives $O((L/B)L^{-2/(2-\epsilon)})=o(1)$.

## An upper bound by a second moment

Fix $2<c<d$. Consider the primes $p$ in $I=(cL/B,dL/B]$ and set $w_p=\exp(-2L/(p-1))$. Uniformly over this interval we claim that
$$
 \Pr(p\nmid A)=(1+o(1))w_p,\qquad
 \Pr(p\nmid A,\ r\nmid A)\le (1+o(1))w_pw_r\quad (r\in I,\ r\ne p\text{ prime}).
$$

To see this, first work in one coordinate $1\le t\le x$. Choose $J=\lceil 50B\rceil$ and $y=x^{1/(2J)}$. Let $\mathcal P$ consist of the primes $\ell\le y$ congruent to 1 modulo $p$, or, for the joint estimate, modulo either $p$ or $r$. Denote the set of moduli by $E=\{p\}$ or $\{p,r\}$. By Lemma 4 of the cited paper,
$$
 S=\sum_{\ell\in\mathcal P}\ell^{-1}
 =\sum_{u\in E}\frac{L}{u-1}+o(1).
$$
Indeed, replacing $\log\log y$ by $L$ costs $O((1+\log J)B/L)$ per modulus. In the two-modulus case the overlap has modulus $pr$ and contributes $O(B^2/L)$. Also $\sum_{\ell\in\mathcal P}\ell^{-2}=o(1)$ since $\ell>cL/B$.

Inclusion-exclusion through $J$ and $J-1$ terms bounds the proportion of $t$ avoiding every prime of $\mathcal P$ from both sides. Replacing each divisibility count by $x$ divided by the corresponding product incurs error $O(x^{-1/2})$ in the proportion. Each product is a distinct integer at most $y^J=\sqrt x$. The analogous two truncated sums for the independent product $\prod_{\ell\in\mathcal P}(1-1/\ell)$ differ by at most $S^J/J!\le(eS/J)^J$, which is $o(L^{-4})$ since $S\le 2B$ eventually. Thus the avoidance proportion equals
$$
 (1+o(1))\exp\left(-\sum_{u\in E}\frac{L}{u-1}\right).
$$

This gives the required joint upper bound on multiplying the two coordinate estimates. For a single $p$, the extra ways in which $p$ can divide the totient product are covered by $p\mid k$, $p\mid m$, or a prime divisor $\ell>y$ in the relevant progression in either coordinate, with its own $y$. By subtraction in Lemma 4 their combined probability is $O((1+\log J+\log p)/p)=O(B^2/L)=o(w_p)$ since $c>2$. This proves the claim.

Count the missing primes in $I$ by $Z$. The [prime number theorem](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/) gives $\gg L/B^2$ primes in $I$, and each weight is at least $L^{-2/c+o(1)}$. Consequently $\mathbb E Z\to\infty$ and the joint estimate gives $\operatorname{Var}(Z)\le\mathbb E Z+o((\mathbb E Z)^2)$. Chebyshev's inequality implies $\Pr(Z=0)=o(1)$.

Choose $2<c<d<2+\epsilon$. The lower and upper bounds, with slack to replace $L/B$ by $D(n)$, exclude $o(X^{3/2})$ pairs in the rectangle. Restrict to $X/2<k^2+m\le X$. If the number of exceptional pairs is at most $\delta_X X^{3/2}$ with $\delta_X\to0$ positive, at most $\sqrt{\delta_X} X$ inputs have more than $\sqrt{\delta_X X}$ exceptions. This proves the second assertion.

These congruences leave the possibility of divisors far below the square root of the candidate. Establishing primality requires further information.
