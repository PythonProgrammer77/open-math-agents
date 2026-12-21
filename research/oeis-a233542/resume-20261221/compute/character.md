# Small additive gaps between factors of the shifted totient product

For an integer $n>5$, put $M=\lfloor\sqrt{n-1}\rfloor$. For $1\le k\le M$ write

$$
m=n-k^2,\qquad W=k\varphi(k)=\varphi(k^2),\qquad
F_n(k)=W\varphi(m)-1.
$$

All logarithms below are natural. Counts are of indices $k$, so repeated values of $F_n$ retain their multiplicity.

**Theorem.** Uniformly for $n>5$ and real $H\ge2$,

$$
\#\{k\le M:\ F_n(k)=u(u+2h)
       \text{ for integers }u\ge1,\ 2\le h\le H\}
 \ll \frac{M H\log^3(3H)}{\log^{3/2}(2M)} .
$$

The implied constant is absolute. In particular this count is $o(M/\log M)$
for $H=o(\sqrt{\log M}/(\log\log M)^3)$, which includes
$H=(\log M)^{1/2-\varepsilon}$ for each fixed $0<\varepsilon<1/2$.
Neither factor needs to be prime. The bound uses no distribution hypothesis on $n$.

## The necessary congruence

Fix $h\ge2$. Then $D=h^2-1$ lies strictly between consecutive squares.
A representation as above gives

$$
(u+h)^2=W\varphi(m)+D .
$$

Thus $D$ is a square modulo every odd prime divisor of $W$, allowing zero.
Define $\chi(a)=0$ for $\gcd(a,2D)>1$, and otherwise use the Jacobi
symbol $\chi(a)=(D/a)$ for positive integers $a$.
By quadratic reciprocity and the supplementary law for $2$, this is a real
Dirichlet character modulo $8D$. It is nonprincipal. If some odd prime
divides $D$ to odd order, take $a\equiv1\bmod 8$, a quadratic nonresidue
at one such prime, and $1$ modulo all other odd prime divisors of $D$.
If there is no such odd prime, $D$ is twice a square and one can take
$a\equiv5\bmod8$ and $1$ at every odd prime divisor. The Chinese remainder
theorem gives $\chi(a)=-1$ in either case.

Call a prime $r$ inert here if $\chi(r)=-1$. No such $r$ divides
$\varphi(k)$. In particular each prime $\ell\mid k$ must belong to the set

$$
\mathcal P_D=\{\ell\text{ prime}:\ \ell\not\equiv1\bmod r
                 \text{ for every inert prime }r\},
$$

since $\ell-1\mid\varphi(k)$. We count **all** integers supported on
$\mathcal P_D$, including $1$. This relaxation discards the condition on $m$.

## A uniform estimate for inert primes

In this section all sums over $r$ are over primes. We claim for $x\ge3$ that

$$
\sum_{\substack{r\le x\\\chi(r)=-1}}\frac1r
   \ge \tfrac12\log\log x-\log\log(3D)-O(1).                 \tag{1}
$$

Here are details to keep track of uniformity in $D$. The elementary Chebyshev
bounds give $\sum_{r\le x}\log r\ll x$, $\pi(x)\ll x/\log x$ and
$\sum_{r\le x}(\log r)/r\ll\log x$. Indeed the product of primes in
$(j,2j]$ divides $\binom{2j}{j}\le4^j$, which proves the first estimate
by summing over powers of two. Splitting at $\sqrt x$ proves the second,
and partial summation gives the third.

With $\sigma=1+1/\log x$, replacing
$\sum_{r\le x}c_r/r$ by $\sum_r c_r/r^\sigma$ costs $O(1)$
for arbitrary $|c_r|\le1$. The cost below $x$ is at most
$(\sigma-1)\sum_{r\le x}(\log r)/r$. The tail is
$\ll\int_x^\infty t^{-\sigma}\,dt/\log t=O(1)$ by partial summation
and the substitution $v=\log t/\log x$.

For $c_r=1$ the Euler product now gives
$\sum_{r\le x}1/r=\log\zeta(\sigma)+O(1)=\log\log x+O(1)$,
using integral comparison for the zeta series. For $c_r=\chi(r)$
it gives $\sum_{r\le x}\chi(r)/r=\log L(\sigma,\chi)+O(1)$.
Both prime-power remainders are bounded by $\sum_r 1/(r(r-1))$.
The real Euler product is positive. The sum of $\chi$ over a full period
vanishes since multiplication by a unit of character $-1$ permutes the
residues. Summing the Dirichlet series absolutely up to $8D$ and applying
partial summation with periodic cancellation above $8D$ gives
$0<L(\sigma,\chi)\ll\log(3D)$. Finally

$$
2\sum_{\substack{r\le x\\\chi(r)=-1}}\frac1r
 =\sum_{r\le x}\frac1r-\sum_{r\le x}\frac{\chi(r)}r
   -\sum_{\substack{r\le x\\r\mid2D}}\frac1r .
$$

The last sum is at most $\log\log(3D)+O(1)$, proving (1).

## Counting the allowed prime factors

Write $C=\log(3D)$. We prove the upper bound

$$
\pi_D(x)=\#\{\ell\le x:\ell\in\mathcal P_D\}
   \ll Cx/\log^{3/2}(2x) \qquad(x\ge1).                    \tag{2}
$$

The proof below gives the needed upper-bound sieve directly. We may assume
$x$ exceeds an absolute constant. Set $R=x^{1/5}$, $w=R^\delta$
with $\delta>0$ a sufficiently small absolute constant. For each prime
$5\le r\le w$ exclude the residue class $0\bmod r$, and also $1\bmod r$
if $r$ is inert. Write $E_r$ for these classes and $t_r=|E_r|$.
Every prime in $\mathcal P_D$ exceeding $w$ survives. Define

$$
Y_r(a)=\frac{t_r-r\,\mathbf1_{a\bmod r\in E_r}}{r-t_r},
\qquad g(r)=\frac{t_r}{r-t_r}.
$$

Over one full residue period, $Y_r$ has mean zero, mean square $g(r)$
and absolute value at most $1$. For squarefree $d$ supported on the
sieving primes put $Y_d=\prod_{r\mid d}Y_r$ and
$g(d)=\prod_{r\mid d}g(r)$, including the empty products.
In sums over $d,e$ we use only such integers. Write $G=\sum_{d\le R}g(d)$.
On each survivor, $\sum_{d\le R}Y_d(a)=G$. The Chinese remainder theorem
shows the mean of $Y_dY_e$ over a full period $\operatorname{lcm}(d,e)$
is zero when $d\ne e$, and $g(d)$ otherwise. The remaining part of
a period costs $O(R^2)$ per pair, so

$$
\sum_{a\le x}\Big(\sum_{d\le R}Y_d(a)\Big)^2=xG+O(R^4).
$$

As $G\ge1$, the number of survivors is $O(x/G)$.

For the unrestricted finite product $P=\prod_{5\le r\le w}(1+g(r))$,
the weighted average of $\log d$ equals

$$
P^{-1}\sum_d g(d)\log d
  =\sum_{5\le r\le w}\frac{t_r\log r}{r}\ll\log w .
$$

Choose $\delta$ small enough that this is at most $(\log R)/2$.
Then $G\ge P/2$. By (1) and the reciprocal-prime estimate,

$$
\log P=\sum_{5\le r\le w}-\log(1-t_r/r)
 \ge\sum_{5\le r\le w}t_r/r
 \ge\tfrac32\log\log w-\log C-O(1).
$$

Thus $G\gg(\log x)^{3/2}/C$. Adding at most $w$ primes below the
sieving threshold proves (2).

## Counting integers with only allowed prime factors

Let $\mathcal B_D$ denote the positive integers supported on
$\mathcal P_D$, and $N_D(X)=\#(\mathcal B_D\cap[1,X])$. First

$$
\sum_{d\in\mathcal B_D} d^{-1}
  =\prod_{\ell\in\mathcal P_D}(1-1/\ell)^{-1}\ll C^2 .       \tag{3}
$$

Indeed, up to $V=\exp(C^2)$ the sum of prime reciprocals is at most
$\log\log V+O(1)=2\log C+O(1)$.
Above $V$, (2) and partial summation give $O(C/\sqrt{\log V})=O(1)$
for the sum over allowed primes. The higher powers contribute $O(1)$
to the logarithm of the product.

Define
$\psi_D(y)=\sum_{\ell\in\mathcal P_D,\ a\ge1,\ \ell^a\le y}\log\ell$.
For $y\ge1$ we have both $\psi_D(y)\ll y$ and
$\psi_D(y)\ll Cy/\sqrt{\log(2y)}$, by Chebyshev and (2), respectively.
The contribution from powers of exponent at least two is at most
$\sqrt y\log(2y)$, by grouping the powers for each prime $\ell\le\sqrt y$.
Unique factorization gives the exact identity

$$
\sum_{\substack{k\le X\\ k\in\mathcal B_D}}\log k
 =\sum_{\substack{d\le X\\ d\in\mathcal B_D}}\psi_D(X/d).      \tag{4}
$$

The first estimate for $\psi_D$ and (3) bound (4) by $O(C^2X)$.
Counting $k\le\sqrt X$ trivially and using $\log k\ge(\log X)/2$
for the rest yields $N_D(X)\ll C^2X/\log(2X)$ for $X\ge1$.

Now apply the second estimate for $\psi_D$ to (4). For $X\ge4$
the resulting upper bound is a constant times

$$
CX\sum_{\substack{d\le X\\ d\in\mathcal B_D}}
                \frac1{d\sqrt{\log(2X/d)}} .
$$

In this sum $d\le\sqrt X$ contributes $O(C^2/\sqrt{\log X})$ by (3).
For $d>\sqrt X$, each block $2^{-j-1}X<d\le2^{-j}X$, $j\ge0$,
has reciprocal mass $\ll C^2/\log X$ by the first bound on $N_D$.
The extra weight is $O((1+j)^{-1/2})$. Summing over $O(\log X)$
blocks gives the same $O(C^2/\sqrt{\log X})$ bound. Splitting again at
$k=\sqrt X$ proves

$$
N_D(X)\ll C^3X/\log^{3/2}(2X) \qquad(X\ge1).
$$

Every $k$ under consideration lies in $\mathcal B_D$.
Summing this estimate at $X=M$ over $2\le h\le H$, with
$\log(3D)\le2\log(3H)$, proves the theorem.

## A variant near other fixed ratios

Let $a,b$ be positive integers. For any factorization $F_n(k)=uv$
with $d=|au-bv|$, the identity

$$
(au+bv)^2=4ab\, W\varphi(m)+d^2-4ab
$$

gives the same obstruction with $D=d^2-4ab$. For $D>0$ nonsquare the
proof applies unchanged. For $D<0$ one takes modulus $8|D|$ and
$C=\log(3|D|)$. The factor $(-1/a')$ in $\chi(a')$ is $1$ at the two
classes $1,5\bmod8$ used to find a nonprincipal value. If $|D|$ is
itself a square, take $a'\equiv3\bmod8$ and $1$ at every odd prime
dividing $D$ to obtain $\chi(a')=-1$.

Consequently the number of indices with any such representation,
$0\le d\le H$, and $d^2-4ab$ outside the set of integer squares is

$$
\ll \frac{M(H+1)\log^3(3H^2+12ab)}{\log^{3/2}(2M)} .
$$

The exceptional $d$ satisfy $(d-s)(d+s)=4ab$ for some $0\le s\le d$.
For instance, for the upper boundary $q<2p$ the only exceptional
distance $d=2p-q$ is $3$, since the positive factors of $8$ with the
same parity must be $2$ and $4$. This gives an estimate near the
other edge of the window while leaving that specific distance open.

## Even shifts and the endpoint $h=0$

For $k\ge2$ and $m\ge3$, both totients are even and $F_n(k)\equiv3\bmod4$.
Then $F_n(k)+h^2$ cannot be a square at any even $h$. All such shifts together
can therefore affect at most two indices, namely $k=1$ and at most one index
with $m\in\{1,2\}$. Distinct positive squares differ by at least three.

In fact, for $n>5$, $F_n(k)=u^2$ with $u\ge2$ occurs exactly for odd $u$
such that $r=u^2+2$ is prime, $k=1$ and $n\in\{r+1,2r+1\}$.
Indeed $W\varphi(m)$ is even, so $u$ is odd and
$W\varphi(m)=u^2+1\equiv2\bmod4$.
Every odd prime $p\mid k$ would divide $u^2+1$, forcing
$p\equiv1\bmod4$ and $4\mid\varphi(k)$, a contradiction.
For $k$ a power of $2$ at least $4$, already $4\mid W$.
For $k=2$, one would need $\varphi(m)$ odd, hence $m\le2$
and $F_n(k)=1$. This leaves $k=1$.

From the product formula, $\varphi(m)\equiv2\bmod4$ forces either
$m=4$, giving $F_n(k)=1$, or $m=r^a$ or $2r^a$ with
$r\equiv3\bmod4$ prime and $a\ge1$. If $a\ge2$ then $r\mid u^2+1$,
impossible. Thus $r=u^2+2$, and the converse follows by substitution.
For $3\nmid u$ this is a multiple of $3$ larger than $3$. If $u$ itself
is prime, only $u=3$ remains. It gives $(n,k)=(12,1),(23,1)$.

## Consequence for the additive square count

Write $L=\lfloor\log_2 n\rfloor$, $G=\lfloor\log_2 L\rfloor$.
For $3\le j\le G$, let $C_j$ count indices where $F_n(k)+h^2=t^2$
for some $0\le h<j$ and $t\ge h+2$. Write $B$ for the count at
$h=1$ alone. Each such equation gives $F_n(k)=(t-h)(t+h)$.
The theorem and the even-shift estimate imply uniformly

$$
0\le C_j-B\ll 1+\frac{M j\log^3(3j)}{\log^{3/2}(2M)}
             =o\left(\frac{M j}{LG}\right).
$$

Indeed $L=O(\log M)$ and $G=O(\log\log M)$.
Consequently a separate $B=o(M/(LG))$ estimate suffices for
$C_j\le\lfloor Mj/(LG)\rfloor$ simultaneously at every level
for all sufficiently large $n$. This argument gives no numerical starting point.

## Scope for the balanced-semiprime bound

The case $h=1$ gives $D=0$ and requires a separate argument.
For $n>32768$ there are no prime-square values, and the theorem bounds
the contribution from prime pairs with $4\le q-p\le2H$ by
$o(M/\log M)$ in the stated range. This is negligible compared with
$\lfloor M/\lfloor\log_2 n\rfloor\rfloor\sim(\log 2)M/(2\log M)$.
Larger even gaps with $q<2p$ remain outside this estimate.
