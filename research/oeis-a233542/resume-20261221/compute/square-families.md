# Unboundedly many square products on a sparse family

For $M=\lfloor\sqrt{n-1}\rfloor$ put $W(k)=k\varphi(k)=\varphi(k^2)$ and

$$
B(n)=\#\{1\le k\le M:\ W(k)\varphi(n-k^2)\text{ is a square of an integer at least }3\}.
$$

This is the $h=1$ contribution to the square count $C_j$ at every $j\ge2$.
The two factors $t-1,t+1$ arising from a square $t^2$ can be composite.

**Claim.** Along an unbounded sequence of $n$,

$$
B(n)\gg\frac{\log n}{(\log\log n)(\log\log\log n)} .
$$

The implied constant is absolute. This rules out a constant bound on $C_3$.
It is compatible with the much larger scale $M/(\log n\log\log n)$ of the proposed upper bound.

## A scaling identity

Let $r\mid n$ be prime, $1\le k\le M$ and $m=n-k^2$. Then $r\mid k$
if and only if $r\mid m$. The product formula for the totient gives

$$
W(rk)\varphi(r^2m)=
\begin{cases}
r^4 W(k)\varphi(m),&r\mid k,\\
r^2(r-1)^2 W(k)\varphi(m),&r\nmid k .
\end{cases}
$$

Thus scaling $n\mapsto r^2n,\ k\mapsto rk$ preserves squareness in both directions.
In particular $B(r^2n)\ge B(n)$. In the data all ten $h=1$ indices at
22050 double to the ten at 88200. Their square roots double for odd $k$
and quadruple for even $k$.

## Turning representations into squares

Choose any finite list of representations $N=u_i^2+v_i^2$ with positive
integer coordinates and pairwise distinct first coordinates. Suppose $N\ge5$.
Put $D=\prod_i u_i v_i$, $n=D^2N$, $k_i=Du_i$ and $m_i=(Dv_i)^2$.
For every positive $a\mid D$, the integers $Da$ and $D$ have exactly the
same prime divisors. Hence $\varphi(Da)=a\varphi(D)$ and $W(Da)=a^2 W(D)$.
Consequently

$$
W(k_i)\varphi(m_i)=W(Du_i)W(Dv_i)=[u_i v_i W(D)]^2 .
$$

The indices are distinct and $u_i v_i\ge2$, $W(D)\ge2$. It remains to
build many representations with a controlled $N$.

## An elementary supply of primes

For every large integer $x$ there are $\gg\sqrt x$ distinct odd primes
at most $x^2+1$ for which $-1$ has a square root. To see this consider

$$
Q=\prod_{a=1}^x(a^2+1),\qquad \log Q\ge2\log(x!)\ge2x\log x-O(x)
$$

by integral comparison. The factor $2$ contributes $O(x)$ to $\log Q$
because an odd square is $1$ modulo $4$. For odd primes $p$, the congruence
$a^2\equiv-1\bmod p^e$ has at most two roots. Each root modulo $p$ is
nonzero and has a unique lift through each higher power by expanding
$(a+t p^e)^2+1$ modulo $p^{e+1}$. Thus

$$
v_p(Q)\le\sum_{1\le e\le\log(x^2+1)/\log p}2(x/p^e+1)
   \le\frac{2x}{p-1}+\frac{2\log(x^2+1)}{\log p}.
$$

For $z\ge2$ we have $\sum_{p\le z}(\log p)/(p-1)\le\log z+O(1)$.
Indeed $\sum_{p\le z}\lfloor z/p\rfloor\log p\le\log(\lfloor z\rfloor!)$,
and $\sum_{p\le z}\log p\ll z$ follows by summing the binomial-coefficient
bound $\prod_{j<p\le2j}p\le4^j$ over dyadic intervals. Replacing
$1/p$ by $1/(p-1)$ costs a bounded sum.

Taking $z=\sqrt x$ shows that the odd primes $p\le\sqrt x$ contribute at most
$x\log x+O(x)$ to $\log Q$. Every larger prime contributes
$O(\sqrt x\log x)$ by the same valuation bound. This proves the stated
supply of primes, since each divisor of $Q$ admits a root of $-1$ modulo that prime.
In particular one can choose $r$ distinct odd primes $p_i\ll r^4$ of this kind
for every sufficiently large $r$.

## Many distinct first coordinates

Choose such $p_1,\ldots,p_r$ and a root $s_i^2\equiv-1\bmod p_i$ for each.
Among the $(\lfloor\sqrt{p_i}\rfloor+1)^2>p_i$ pairs
$0\le a,b\le\lfloor\sqrt{p_i}\rfloor$ two have the same residue
$a+s_i b\bmod p_i$. Write $a_i,b_i$ for their coordinate differences.
Then $a_i+s_i b_i\equiv0\bmod p_i$ and $a_i^2+b_i^2$ is a positive
multiple of $p_i$ smaller than $2p_i$. It equals $p_i$.
Both coordinates are nonzero, so $a_i-s_i b_i\not\equiv0\bmod p_i$.

For each $\epsilon_i\in\{-1,1\}$ with $\epsilon_1=1$, form the Gaussian integer

$$
z_\epsilon=\prod_{i=1}^r(a_i+\epsilon_i\,\mathrm i b_i),
  \qquad |z_\epsilon|^2=N=\prod_i p_i .
$$

Its real and imaginary parts are nonzero, since $N$ is squarefree and bigger
than one. Reduction modulo $p_i$ with $\mathrm i\mapsto s_i$ is a ring map,
and sends $z_\epsilon$ to zero precisely when $\epsilon_i=1$.
Indeed each factor at another prime has norm nonzero modulo $p_i$, so
its image is nonzero. If two products had the same absolute real part,
their common norm would give the same absolute imaginary part as well.
They would agree up to sign or up to sign and complex conjugation.
The zero patterns above determine all the signs in the first case and
reverse every sign in the second. Reversal contradicts $\epsilon_1=1$.
Thus the absolute coordinate pairs give $A=2^{r-1}$ representations
with distinct positive first coordinates.

The previous construction gives $B(n)\ge A$. Since
$2^A\le D\le N^A$ and $\log N=O(r\log r)$,

$$
2A\log 2\le\log n\le(2A+1)\log N\ll A r\log r.
$$

The lower bound implies $r\ll\log\log n$, so the upper bound yields the claim.
