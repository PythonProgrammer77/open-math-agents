# A stronger elementary bound for the exceptional shift

For $M=\lfloor\sqrt{n-1}\rfloor$, $T=\log M$, $U=\log T$ put
$S=\sqrt{T\log U}$. All logarithms here are natural. Whenever
$U\ge41$ we have

$$
 \#\{1\le k\le M:\ k\varphi(k)\varphi(n-k^2)
                       \text{ is a square}\}
 \le M\exp(-S/3000).
$$

The estimate is uniform in $n$. The extra saving comes from introducing
the prime factors of $k$ in increasing order. This controls repeated
prime factors in the shifted products $p-1$, even at large primes.
The only auxiliary prime estimate used below is
$\sum_{p\le x}1/p\le\log\log x+2$ for $\log x\ge10$, proved at the
start of [the explicit bound](explicit.md).

## The square divisor moment

Write $W(k)=k\varphi(k)=b(k)v(k)^2$ where $b(k)$ is squarefree and
$v(k)$ is positive. Set $\eta=(\log U)/(3U)<1/10$. We claim for
every nonnegative integer $r$ that

$$
 \sum_{\substack{k\le M\\\omega(k)=r}}\frac{v(k)^\eta}{k}
 \le T^{3r}. \tag{1}
$$

The case $r=0$ is equality. For the step, adjoin a prime power
$p^a$ to a previously chosen $u$, with $p$ larger than every prime
dividing $u$. Then $p\nmid W(u)$, because every prime factor of
$\varphi(u)$ is at most the largest prime dividing $u$ if $u>1$.
Write $p-1=s t^2$ with $s$ squarefree. We have the exact formula

$$
 \frac{v(up^a)}{v(u)}
       =p^{a-1}t\,\gcd(s,b(u)),
$$

since $W(up^a)=W(u)p^{2a-1}(p-1)$ and the common prime factors of
the two squarefree parts each contribute one extra factor to $v$.

Fix $u$ and abbreviate $b=b(u)$. Sum the $\eta$th power of the ratio
with weights $p^{-a}$ over allowable extensions $up^a\le M$.
The geometric sum over $a$ costs at most $3/p$ after removing
$t^\eta\gcd(s,b)^\eta$. Bound the gcd power by the sum of $d^\eta$
over $d\mid b$ with $d\mid s$. In particular $t^2d\mid p-1$.
After dropping primality, the reciprocal sum of integers $2\le p\le M$
with this congruence is at most $(1+T)/(t^2d)$. The total is bounded by

$$
 3(1+T)\sum_{t\ge1}t^{\eta-2}\sum_{d\mid b}d^{\eta-1}
 \le 9(1+T)\exp\left(\sum_{\ell\mid b,\ \ell\ \mathrm{prime}}
                           \ell^{\eta-1}\right)\le T^3 .
$$

Indeed for $\ell\le T^{3/2}$ the inner prime sum is at most
$\sqrt U(\log(1.5U)+2)\le U$ for $U\ge41$. Since $b\le M^2$
there are fewer than $3T$ larger primes dividing $b$ and their
contribution is at most $3\sqrt U/\sqrt T<1$. This proves (1)
by induction, as removing the largest prime power is unique.

Set
$$
 R=\left\lfloor\frac S{360U}\right\rfloor,\qquad
 Z=\frac{US}{\log U},\qquad z=e^Z.
$$
The number of indices with $\omega(k)>R$ is at most
$$
 M\frac{(U+2)^{R+1}}{(R+1)!}
 \le M\left(\frac{e(U+2)}{R+1}\right)^{R+1}
 \le M e^{-S/2880}. \tag{2}
$$
The first bound counts products of $R+1$ distinct prime divisors.
For the last, $\log(S/(360 e U(U+2)))\ge U/8$ holds at $U=41$,
and the difference increases by differentiation. By (1) the indices
with $\omega(k)\le R$ and $v(k)>z^{1/20}$ number at most

$$
 M e^{-\eta Z/20}\sum_{r=0}^R T^{3r}
 \le 2M e^{-S/60+3RU}\le 2M e^{-S/120}. \tag{3}
$$

## The remaining square condition

Write $m=n-k^2$. Freeze the primes up to $z$ dividing $km$ by putting
$d=\prod_{p\le z,\ p\mid km}p$. If $d>M^{1/5}$ it has a divisor
$c$ in $(M^{1/5},M^{1/5}z]$ by adjoining primes in order.
Here $Z\le T/10$ for $U\ge41$, so $c\le M$. The congruence
$k(n-k^2)\equiv0\bmod c$ has at most $3^{\omega(c)}$ root classes.
With $\lambda=U/(4Z)$ the number discarded is at most

$$
 2M e^{-\lambda T/5}\prod_{p\le z}(1+3p^{-1+\lambda})
 \le 2M\exp(-S/20+3 T^{1/4}(\log Z+2))
 \le 2M e^{-S/25}. \tag{4}
$$

Indeed $\lambda T=S/4$, $p^\lambda\le T^{1/4}$ in the product, and
$3e^{-U/4}(U+2)/\sqrt{\log U}<1/100$ for $U\ge41$.
Discard also $k<M/z^{1/20}$ at cost at most $Me^{-S/20}$ since $Z>S$.

For completeness the short-interval step is as follows. A square product
requires $\varphi(m)=b(k)w^2$ with $w\ge1$. Since
$k/\varphi(k)\le1+T/\log2\le2T$ by ordering the prime factors and
telescoping, and $m\le(M+1)^2$,

$$
 w=v(k)\sqrt{\varphi(m)/W(k)}
 \le v(k)\sqrt{2T}(M+1)/k\le z^{3/20}.
$$

Fix $d\le M^{1/5}$ and a root class modulo $d$. For indices giving
exactly this $d$, the ratio $C$ of $\prod(1-1/p)$ for $p\le z$
dividing $k$ to the corresponding product for $m$ is fixed.
There are at most $5T$ prime factors of $km$ and each omitted product
lies in $[1-5T/z,1]$. Thus
$$
 n/k^2=1+(w/v(k))^2 C(1+\epsilon),\qquad |\epsilon|\le10T/z.
$$
At fixed $w,v(k)$ the index $k$ differs by at most $10MT/z$ from
$\sqrt{n/(1+(w/v(k))^2 C)}$. This follows by dividing the last
identity by $1+(w/v(k))^2 C$ and using $|\sqrt{1+x}-1|\le |x|$.
Hence there are at most $20MT/(zd)+1$ indices per root class and pair.
There are at most $z^{1/5}$ pairs. Summing over $d$ and using
$\sum_{d\le M}3^{\omega(d)}/d\le(1+T)^3$ by counting ordered products
of three integers gives
$$
 z^{1/5}(20MT/z+M^{1/5})(1+T)^3\le M e^{-S/2}.
$$
Here $Z\ge S\ge1000 U$ and $Z\le T/10$ suffice.

Combining (2), (3), (4), the small-index bound and the last estimate
gives at most $7M e^{-S/2880}\le M e^{-S/3000}$ since $S>10^9$.
This controls the full $h=1$ shift, including composite factors
$t-1,t+1$ when $W(k)\varphi(m)=t^2$.
