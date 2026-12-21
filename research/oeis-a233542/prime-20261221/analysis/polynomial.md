# A polynomial cutoff for the actual signed sum on prime pairs

Take $X=M^2$, $L=\log M$, $X<n\le2X$, $D=M^{.332}$. Let $p\in I$, $r=n-t^2p^2$ be prime pairs as in [the distribution theorem](strong.md), $F=G(p)$, $w_p=\log p\log r$. Use $J=|I|\mathfrak S_1(n)$ and $g=g_n$ as there. Define
$$
 C_n(D)=\prod_{\ell\le D}\frac{1-g(\ell)}{1-1/\ell}
$$
over primes $\ell$. For any fixed $A,B>0$, outside $O_{A,B}(X/L^B)$ inputs we have
$$
 \begin{aligned}
 \sum_{p,r} w_p\sum_{d\mid F,\ d\le D}\mu(d)\log(F/d)
 &= J C_n(D)+ O_{A,B}(M L^{-A}),\\
 -\sum_{p,r} w_p\sum_{d\mid F,\ d\le D}\mu(d)\log d
 &= J C_n(D)+ O_{A,B}(M L^{-A}).
 \end{aligned} \tag{1}
$$
The same conclusion holds with $\log(D/d)$ in the first formula. All three statements are about the actual coefficients. We may require simultaneously that $JC_n(D)\gg_{A,B} M/(\log L)^4$ and that no such $F$ is a proper power. This gives a positive main term on the part through $d=D$. There is no bound of the required strength here on the remaining divisors.

## Local convolution and tails

Use the six possible classes of $n\bmod6$ separately throughout. The local calculation of [Section 5 of the sieve](localprime.md) gives $0\le g(\ell)\le1/2$, $g(\ell)\ll1/\ell$, and for $\ell>3$ its mean over a full period in each input class is $1/\ell+O(\ell^{-2})$. Put $c(1)=1$ and define $c$ multiplicatively by
$$
 c(\ell^a)=(1-\ell g(\ell))/\ell^a\quad(a\ge1).
$$
Then $\mu(d)g(d)$ is the convolution of $\mu(d)/d$ and $c(d)$ by division of their prime-power series. Only squarefree values of $g$ matter. The local series of $c$ at exponent zero of the Dirichlet variable is $(1-g(\ell))/(1-1/\ell)$.

Let $W=L^K$, with $K$ arbitrarily large and fixed. For coefficients $|b_j|\le1$ independent of $n$ within the input class, and any subset $\mathcal U\subset(W,D]$ also fixed in that class,
$$
 X^{-1}\sum_n\left|\sum_{j\in\mathcal U} b_j c(j)\right|^2
 \ll W^{-1/2}+D^2 M^{o(1)}/X. \tag{2}
$$
Indeed expand in $i,j$. Over full periods the mean factors by primes. If a prime occurs in exactly one argument with exponent $a$, its contribution is $O(\ell^{-a-1})$ by the mean formula for $g$. If it occurs in both with exponents $a,b$, its contribution is $O(\ell^{-a-b})$. The fixed primes 2 and 3 need only the trivial estimates. The sum over all pairs of the absolute complete means multiplied by $(ij)^{1/4}$ is finite by the product with local losses $O(\ell^{-7/4}+\ell^{-3/2})$. This accounts for the first term. The incomplete period for each pair has length at most $\operatorname{rad}(ij)$ in the progression, and $|c(i)c(j)|\ll C^{\omega(i)+\omega(j)}/(ij)$, giving the second term. The $O(1)$ discrepancy in progression lengths is covered by the same bound.

Consequently for arbitrary fixed $T,B>0$, choosing $K$ sufficiently large gives
$$
 \sum_{j\le W} c(j)=C_n(D)+O_{T,B}(L^{-T}) \tag{3}
$$
with at most $O_{T,B}(X/L^B)$ exceptions. To verify this first expand $C_n(W)$. The terms with $W<j\le D$ supported on primes $\le W$ are handled by (2) and Chebyshev's inequality. The absolute tail beyond $D$ is
$$
 \ll D^{-1/\log W}
 \prod_{\ell\le W}\left(1+C\sum_{a\ge1}\ell^{-a(1-1/\log W)}\right)
 \ll D^{-1/\log W}(\log W)^{O(1)},
$$
by Mertens' theorem. Finally
$\log(C_n(D)/C_n(W))=\sum_{W<\ell\le D} c(\ell)+O(1/W)$
by Taylor expansion. Use (2) again and $C_n(W)\ll\log W$ to obtain (3). This proof controls the product tail without an assertion of independence of primes beyond a full period.

The [prime number theorem for Möbius sums](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/) gives, for every fixed $T>0$ and $x\ge2$,
$$
 T_0(x)=\sum_{a\le x}\frac{\mu(a)}a\ll_T(\log x)^{-T},\qquad
 T_1(x)=\sum_{a\le x}\frac{\mu(a)}a\log(x/a)=1+O_T((\log x)^{-T}).
$$
See the partial summation in [the first moment calculation](signed.md). These functions are bounded also at $1\le x<2$. Apply (2) to $b_j=T_i(D/j)$ divided by a fixed bound. For $j\le W$, $\log(D/j)\asymp L$ and $\sum_{j\le W}|c(j)|\ll(\log W)^{O(1)}$. Thus convolution and (3) give, outside the same type of exceptional set,
$$
 \sum_{d\le D}\mu(d)g(d)=O_{T,B}(L^{-T}),\qquad
 \sum_{d\le D}\mu(d)g(d)\log(D/d)=C_n(D)+O_{T,B}(L^{-T}). \tag{4}
$$

## Passing to the actual prime pairs

The distribution estimate gives arbitrary log savings for $\sum_{d\le D}^{\rm sf}|A_d-Jg(d)|$ outside $O_{A,B}(X/L^B)$ inputs. Also $J\ll M L^2$ there by $d=1$ and the trivial count. Thus (4) implies (1) with $\log(D/d)$ and with $-\log d$.

To replace $\log D$ by $\log F$, we show the unweighted-in-$d$ signed sum is negligible on every prefix of $I$. Split $I$ at $\lceil L^H\rceil$ equally spaced grid points, $H$ fixed and sufficiently large in terms of $A,B$. Use the distribution estimate at all these prefixes. Its proof is uniform in the endpoint, since all dyadic and inner sums allow intervals, the same first derivative bounds hold, and the archimedean volume is the new length. Empty intervals are harmless. Increasing the savings exponent absorbs all grid points. For a subinterval between adjacent points the sum of the absolute contributions from squarefree divisors is at most
$$
 O\left(J L^{-H}\sum_{d\le D}^{\rm sf} g(d) + M L^{-T}\right)
 \ll J L^{-H+4}+M L^{-T}
$$
by differencing the grid estimates, positivity and $g(\ell)\le4/(\ell-3)$ above 3. Taking $T,H$ large gives the desired prefix bounds from the first part of (4). On $I$, $\log(G(p)/D)$ is $O(L)$ with total variation $O(1)$, by $G(p)\asymp M^4$ and $G'(p)\ll M^3$. Partial summation proves the remaining assertion in (1).

The lower bound for $JC_n(D)$ follows from the lower bounds for $J$ and $V(D)$ in [the sharper sieve](sharp.md), with Mertens' theorem. Endpoint inclusion at $D$ only changes a factor bounded away from zero.

## Actual primes and the remaining sum

All outputs are $3\bmod4$ for large $M$, so even exponents are impossible. Fix $t,p$. A possible cube $x^3$ with $x\ll M^{4/3}$ satisfies $x^3\equiv-1\bmod p(p-1)$. This gives at most $3^{\omega(p(p-1))}=M^{o(1)}$ choices of $x$ because the modulus exceeds the range and there are at most three roots at odd prime powers, one at powers of two. For $e\ge5$, the base $x\ll M^{4/5}<p$ lies in one of at most $e$ roots modulo $p$, and $e\ll L$. Each power determines $r$ and hence $n$. Over the entire interval, only $M^{1+o(1)}$ inputs can have even one proper power among these prime pairs.

On the remaining inputs let $T_n$ denote the **actual** omitted sum in the first line of (1), with $d>D$ in place of $d\le D$. Since $\Lambda=\mu*\log$, for those inputs
$$
 \sum_{p,r:\ G(p)\ {\rm prime}} w_p\log G(p)
 =JC_n(D)+T_n+O_{A,B}(M L^{-A}).
$$
For example, $T_n\ge-JC_n(D)+M/L$ would suffice there, taking $A>1$. This is an unproved one-sided estimate. The [squarefree composite obstruction](obstruction.md) applies to the very same cutoff. Even if this estimate held off the exceptional set, the prime-pair family misses large squares identically. The universal estimate for more general indices is a separate obligation.
