# Squarefree shifted totients with at most thirteen prime factors for almost all inputs

**Theorem.** Let $M=\sqrt X$, $L=\log M$. For any fixed $B>0$ and all sufficiently large $X$, except for $O_B(X/L^B)$ integers $X<n\le2X$, there are
$$
 \gg_B \frac{M}{L^3(\log L)^4}
$$
distinct $k\in[M/3,M/2]$ for which $r=n-k^2$ is prime and
$$
 F=\varphi(k^2)\varphi(r)-1=\varphi(k^2r)-1>1,
 \qquad P^-(F)\ge M^{0.12},\qquad
 F\text{ squarefree},\qquad \Omega(F)\le13.
$$
In fact these $k$ have the form $tp$ with $p$ prime and $t$ determined by $n\bmod6$ as in [the distribution theorem](strong.md). The equality with a single totient holds because $r>k$ is prime. In this note $P^-$ is the least prime factor and $\Omega$ counts prime factors with multiplicity. The constants may be ineffective.

## Local densities on moving intervals

Use the notation of [the local sieve](localprime.md) and take $D=M^{.332}$. Thus $F=G(p)$, $J=|I|\mathfrak S_1(n)$, $V(v)=\prod_{\ell<v}(1-g_n(\ell))$ with primes $\ell$. The distribution theorem and Markov's inequality give, outside an exceptional set as in the theorem,
$$
 A_d=Jg_n(d)+R_d,\qquad
 \sum_{d\le D}^{\rm sf}|R_d|\ll ML^{-500}.
$$
Here the counts are weighted by $\log p\log r$, and $0\le g_n(\ell)\le 1/2$. We may also assume $J\gg_B M/\log L$ and $V(v)\gg_B 1/(L(\log L)^3)$ for $v$ between fixed positive powers of $M$ up to $D$, by (5), (13), (14) in the local sieve. Omit primes with $g_n(\ell)=0$ from the sieve, since for our prime pairs such primes up to $D$ cannot divide $G$.

We need the uniform estimate
$$
 \prod_{u\le\ell<v}(1-g_n(\ell))^{-1}
 =(1+o(1))\log v/\log u\qquad(L^{1/2}\le u\le v\le D).
 \tag{1}
$$
The local sieve gives this from $w=L^{B+6}$ up. To extend it down to $w_0=L^{1/2}$, center $-\log(1-g_n(\ell))$ over each complete period for fixed $n\bmod6$. As in (13) there, the mean is $1/\ell+O(\ell^{-2})$ and each centered term is $O(1/\ell)$. For a fixed positive integer $h$, on any subinterval of $[w_0,w]$ the sum of centered terms has $2h$-th moment over our inputs
$$
 \ll_h X w_0^{-h}+O_h(w^{2h}).
$$
Expand. In complete periods only tuples where every prime occurs at least twice contribute. Grouping by distinct primes, each multiplicity $a\ge2$ gives reciprocal sum $O_h(w_0^{1-a})$. There are at most $h$ groups. The incomplete period for each tuple costs $O_h(1)$ since the period in the progression divides the product of the distinct primes. With $h>2B+10$, apply Markov at $1/\log L$ on the log mesh of Section 5 of the local sieve, adding $O_B(X/L^B)$ exclusions at most. Mertens' estimates and monotonicity give (1). We have also
$\sum_{u\le\ell<v}g_n(\ell)=\log(\log v/\log u)+o(1)$ in this range.

## Linear sieve with a short preliminary exclusion

Set $D_0=M^{.331}$, $z=M^{.12}$, $s=\log D_0/\log z=331/120$, $\eta=1.00005$, $y=D_0^{1/\eta}$. In the [Jurkat–Richert linear sieve, Theorem 2.7 and its proof](https://diposit.ub.edu/server/api/core/bitstreams/2de3e408-da0a-443d-929f-672ba53447e2/content#page=30), use the upper and lower coefficients supported on squarefree products of primes $\ell\ge w_0$ through level $D'$ and with absolute values at most one. The product hypothesis there holds with error $o(1)$ by (1), also when the lower endpoint is below $w_0$ because dropping small primes decreases the required product. This is the interval-product form of the linear sieve. Individual densities here can differ from $1/\ell$ by order $1/\ell$.

For clarity we account directly for the remainder support. Multiply the pointwise sieve weights by the exact inclusion-exclusion for the primes below $w_0$, of product $Q_0\le w_0^{w_0}=M^{o(1)}$. The resulting coefficients have modulus at most one by unique separation of small and large primes, and support through $Q_0D'$. This uses the proof of the cited theorem and avoids relying on the printed remainder cutoff in its statement. On the main terms this operation inserts exactly the omitted factors of $V$. On the actual counts all inequalities are preserved since we multiply by an indicator and the original prime-pair weights $\log p\log r$ are nonnegative. Hence the proof applies directly to the real weights and to the reference mass $J$, with discrepancy at divisor one included. The only sieve-function formulas used are $f(s)=2e^\gamma\log(s-1)/s$ for $2<s\le4$, and $F(3)=2e^\gamma/3$, as also given in [the formulas (10)–(11)](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/).

At $D'=D_0$ the lower sieve at $z$ gives a weighted count at least
$$
 C(\log(s-1)-o(1))-O\Big(\sum |R_d|\Big),\qquad C=JV(z)2e^\gamma/s .
$$
For each $z\le\ell<y$ prime, upper-bound the count among survivors also having $\ell\mid F$. Use $D'=D_0/\ell$ and the smaller cutoff $v_\ell=(D')^{1/3}\le z$, which remains above a fixed positive power of $M$. The imposed prime $\ell$ is outside the sieve, so the reference mass is $Jg_n(\ell)$ by multiplicativity, and the main term is at most
$$
 (1+o(1))Jg_n(\ell)V(v_\ell) 2e^\gamma/3
 =(1+o(1))C\,\frac{g_n(\ell)}{1-u_\ell},\qquad
 u_\ell=\log\ell/\log D_0 ,
$$
by (1). The errors, summed over $\ell$, are $O(\sum_{d\le D}^{\rm sf}|R_d|)$, since $\ell$ is the largest factor of the combined modulus, and $Q_0D_0\le D$. All sieve parameters stay fixed or tend to infinity as required, and (1) holds uniformly.

Use the weight
$$
 1-\lambda^{-1}\sum_{z\le\ell<y,\ \ell\mid F}(1-\eta u_\ell),
 \qquad \lambda=14-4\eta/.331 .
$$
The loss is at most $C(\log s+o(1))/\lambda$ up to the preceding remainder, since $(1-\eta u)/(1-u)\le1$. The net coefficient is positive,
$$
 \log(s-1)-\frac{\log s}{\lambda}>0.03.
$$
This last comparison can also be checked with $\log(s-1)>0.564$, $\log s<1.015$ and $\lambda>1.914$. The remainder is $o(C)$. On squarefree survivors with $\Omega(F)\ge14$ the weight is nonpositive by $\log F<4\log M$. It is always at most one.

## Removing every repeated factor

We show that one can remove all survivors failing squarefreeness at negligible cost, outside another admissible exceptional set of inputs. For fixed $t,p$ write $C_p=t\varphi(t)p(p-1)\asymp M^2$, so $F=C_p(r-1)-1$. Among all integers $r\in J_r=[X/2,2X]$ with $1<F<M^4$, the number having $\ell^2\mid F$ for some prime $z\le\ell\le M^{3/2}$ is
$$
 \ll \sum_{z\le\ell\le M^{3/2}}(M^2/\ell^2+1)
 \ll M^2/z+M^{3/2},
$$
since any such prime is coprime to $C_p$. For larger $\ell$ write $F=j\ell^2$, $j\le M$. Then $j\ell^2\equiv-1\bmod C_p$, so $j$ is a unit and there are at most $4^{\omega(C_p)}$ classes for $\ell\bmod C_p$ by the elementary count of square roots of units at prime powers. As $\ell\le M^2$ this costs $M^{1+o(1)}$ choices per $p$ in total, and $r$ is determined. Summing over $t,p$ gives $O(M^3/z)$ pairs. Each pair determines its input. Thus outside $O(X/\sqrt z)$ inputs the number removed per input is $O(M/\sqrt z)$, still negligible after multiplication by $O(L^2)$.

The weighted lower bound on the remaining survivors is $\gg C$. Dividing by the maximum logarithmic weight and substituting the lower bounds on $J,V(z)$ proves the theorem.

**Distinct outputs across inputs.** Each $F+1\le M^4$ is divisible by at most four distinct possible $p\ge M/18$ for large $M$, since five would have product exceeding $M^4$. For fixed $t,p,F$, the value of $r$ and hence $n$ is determined. Consequently there are $\gg_B M^3/(L^3(\log L)^4)$ distinct squarefree almost-primes of this form. They may all be composite.
