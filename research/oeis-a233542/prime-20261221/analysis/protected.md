# A positive proportion of indices with no proper-power outputs

Let $M=\lfloor\sqrt{n-1}\rfloor$, $1\le k\le M$, $m=n-k^2$ and
$F=k\varphi(k)\varphi(m)-1$. Write $L=\lfloor\log_2 n\rfloor$,
$G=\lfloor\log_2 L\rfloor$. Other logarithms are natural, and
$U=\log\log M$.

**Theorem.** For every sufficiently large $M$ there is a set of
$\gg M$ integers $M/3\le k\le2M/3$, chosen without reference to $n$
within its size interval, on which both conclusions hold.

1. $F>1$ and $F$ is never an integer perfect power.
2. $F+h^2$ is never a square for $0\le h<G$ with $h\ne1$.

The set is specified by prime divisors of $k$ and $\varphi(k)$.
At each fixed $n$, deleting at most $O_\epsilon(M^{0.56+\epsilon})$
of these indices by testing a divisor of $\varphi(m)$ also excludes
$h=1$. None of these tests require recognizing primes among $F$.
This leaves the possibility that every such $F$ has at least two
distinct prime divisors.

The first assertion uses the classical Bombieri–Vinogradov theorem for
a positive lower proportion with no effective threshold claimed here.
The [explicit square-count bound](explicit.md) is independent of this result.

## Choice of the large prime

Require a prime $p\mid k$ and a prime $r\mid p-1$ with
$$
 M^{0.94}<p\le M^{0.96},\quad r>M^{0.404},\quad
 p\equiv209\bmod420,\quad r\equiv2\bmod3,\quad
 \gcd(p-1,r-1)\text{ a power of two}.                 \tag{1}
$$
The congruence on $p$ means $p\equiv1\bmod4$ and $p\equiv-1$
modulo each of $3,5,7$. We have $4pr\mid F+1$. Here $p,r$ are
distinct odd primes. In particular $F>1$, and $F\equiv3\bmod4$
precludes a square. For large $M$,
$F<k^2m\le n^2/4\le(M+1)^4/4<M^4$.

If $F=x^e$ with $x\ge2$, we can take $e$ prime by replacing the
base by a suitable power. For odd $e$ and a prime $s\mid F+1$ with
$e\nmid s-1$, the only solution of $x^e\equiv-1\bmod s$ is
$x\equiv-1\bmod s$, since taking the $e$th power permutes the units.
Apply this observation as follows.

* For $e=3$ both $p$ and $r$ divide $x+1$, but
  $pr>M^{1.344}>M^{4/3}+1$ for large $M$.
* For $e=5,7$ we would have $p\mid x+1$ and $x+1<M^{0.8}+1<p$.
* For $e\ge11$ at least one of $p,r$ divides $x+1$ by the gcd condition,
  while $x+1<M^{4/11}+1<M^{0.404}$.

Thus (1) excludes every proper power for every $n$ in the prescribed range.

## Abundance of such primes

We give the argument to control the simultaneous congruences in (1).
For $X$ large, take
$$
 X<p\le2X,\quad X^{0.43}<r\le X^{0.45},\quad
 p\equiv209\bmod420,\quad p\equiv1\bmod r,\quad r\equiv2\bmod3 .
$$
Both $p,r$ are prime. Put $K=420$ and $c=\frac12\log(0.45/0.43)>0$.
The sum of $\log p$ over these pairs is
$$
 (c+o(1))X/\varphi(K).                                  \tag{2}
$$
Indeed each $r$ specifies one reduced class modulo $Kr$. By the
[Bombieri–Vinogradov theorem, Theorem 17 in Tao's notes](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/),
the total error in replacing the sums over $p$ by $X/\varphi(Kr)$
is $o(X)$. We use the theorem at both endpoints. In every application
below the modulus range at an endpoint $y$ is at most $y^{1/2-\epsilon}$
for a fixed $\epsilon>0$. The version with
$\theta(y;q,a)=\sum_{p\le y,\ p\equiv a\bmod q}\log p$ and main term
$y/\varphi(q)$ follows from the von Mangoldt version by removing prime powers,
at total cost $O(y^{1-\epsilon}\log^2 y)$, and the ordinary prime number
theorem with logarithmic error savings. The latter follows also from the
prime number theorem for a fixed modulus. The centering by the coprime mass
requires removing only $O(\log^2 y)$ weight at primes of each modulus and
$\sum_{q\le y}1/\varphi(q)=O(\log^2 y)$ by the telescoping bound
$q/\varphi(q)\le1+\log q/\log2$.
Partial summation for $r\equiv2\bmod3$ gives
$\sum_r1/(r-1)=c+o(1)$, proving (2).

Remove the pairs for which some odd prime $\ell$ divides both $p-1$
and $r-1$. Necessarily $\ell\ge11$. First take $\ell\le X^{0.02}$.
For each $(r,\ell)$ with $r\equiv1\bmod\ell$, the added condition on
$p$ specifies one reduced class modulo $Kr\ell$. All these moduli are
distinct because $r,\ell$ lie in disjoint ranges. Their maximum is at
most $KX^{0.47}$. Thus Bombieri–Vinogradov and a union bound give a loss
in weighted pairs of at most
$$
 \frac X{\varphi(K)}
 \sum_{11\le\ell\le X^{0.02},\ \ell\ {\rm prime}}
 \frac1{\ell-1}
 \sum_{\substack{X^{0.43}<r\le X^{0.45},\ r\ {\rm prime}\\
                   r\equiv2\bmod3,\ r\equiv1\bmod\ell}}
                 \frac1{r-1}
 +o(X).                                                   \tag{3}
$$
For the inner sums, use Bombieri–Vinogradov again, now on the moduli
$3\ell$ at each $y$ between $X^{0.43}$ and $X^{0.45}$. The sum of
absolute errors in $\theta(y;3\ell,a_\ell)$ is
$O(y/\log^2 y)$ uniformly. Integrating against $1/(y\log y)$ by
partial summation gives a total $o(1)$ error for the reciprocal sums.
Replacing $1/r$ by $1/(r-1)$ costs at most
$O(X^{0.02-0.43})$ in total. Thus each main term in the inner sum
is $c/(\ell-1)$ with summed absolute error $o(1)$.
Expression (3) is bounded by
$$
 \left(c\sum_{\ell\ge11,\ \ell\ {\rm prime}}\frac1{(\ell-1)^2}
             +o(1)\right)\frac X{\varphi(K)} .
$$
The sum of squares of reciprocals here is at most
$\sum_{j\ge10}1/j^2\le1/100+1/10$.

For $\ell>X^{0.02}$ there are at most 23 choices of such a prime
dividing each $r-1$. Counting all integers $1<p\le2X$
with $p\equiv1\bmod r\ell$ gives at most $2X/(r\ell)$ possibilities.
Their total weight is $O(X^{0.98}\log^2 X)=o(X)$.
A positive proportion of (2) remains. Since $p-1$ has at most two
prime factors above $X^{0.43}$ for large $X$, this gives
$\gg X/\log X$ distinct $p$ on every such interval.

Use disjoint dyadic intervals $(X,2X]$ inside $(M^{0.94},M^{0.96}]$.
There are $\gg\log M$ of them and $r>X^{0.43}\ge M^{0.4042}$.
The sum of $1/p$ over the retained primes is therefore bounded below
by a positive constant. Each prime gives at least $M/(4p)$ multiples
in $[M/3,2M/3]$ for large $M$. No two such primes divide the same $k$.
This proves the claimed abundance for (1).

## Removing the other square shifts by congruences

In addition to (1), require
$$
 \prod_{s\le y,\ s\ {\rm prime}}s\ \mid\ \varphi(k),
 \qquad y=U/(2\log U).                                     \tag{4}
$$
This discards $o(M)$ indices in all of $[1,M]$. For a particular
prime $s\le y$, a failure requires $k$ to have no prime factor
$1\bmod s$. By [Pollack and Pomerance, Lemmas 3 and 4](https://math.dartmouth.edu/~carlp/ppp7.pdf#page=2),
the proportion is $O(\exp(-U/(s-1)))$ uniformly in this range,
using $\log(2s)/(s-1)=O(1)$. Summing over $s$ proves the assertion.

Now $G\le2U$ for large $M$. For any $2\le h<G$ let $D=h^2-1$.
It is nonsquare and $D\le4U^2$. A representation $F+h^2=t^2$
would imply $D$ is a square modulo every prime $s\le y$,
since $F\equiv-1\bmod s$. We show this is impossible for all
sufficiently large $U$, uniformly in $D$.

Put $q=8D$, and let $\chi(a)$ be zero on $(a,q)>1$ and the Jacobi
symbol $(D/a)$ otherwise. This is a real nonprincipal character
modulo $q$ by quadratic reciprocity, as in [the character argument](explicit.md).
The elementary character-sum estimate needed here is
$$
 \left|\sum_{a\le x}\chi(a)\right|
 \le \tau(q)\sqrt{8q}\,(1+\log q)\le U^{1+o(1)}
 \quad\text{as an upper bound},                             \tag{5}
$$
where $\tau$ is the divisor count. To see it directly, write
$q_0=8\prod_{\ell\ {\rm odd},\,v_\ell(D)\ {\rm odd}}\ell$ and
$R=\prod_{\ell\ {\rm odd},\,0<v_\ell(D)\ {\rm even}}\ell$,
both products over primes. Then
$\chi(a)=\chi_0(a)\mathbf1_{(a,R)=1}$, where $\chi_0$ is the product
of a character modulo 8 and the Legendre characters at the odd primes
of $q_0$. This follows by quadratic reciprocity, and $\chi_0$ is
nonprincipal. Each complete additive Fourier sum modulo $q_0$
for $\chi_0$ has size at most $\sqrt{8q_0}$.
Indeed it factors by the Chinese remainder theorem, the factor at
8 has size at most 8, and at each odd prime $\ell$ the zero frequency
vanishes and all nonzero frequencies have size $\sqrt\ell$.
The latter follows by changing variables by a unit to see that all
nonzero magnitudes coincide, then using Parseval.
The global zero frequency also vanishes. Fourier inversion and the
geometric sum bound $q_0/(2\min(j,q_0-j))$ at $0<j<q_0$ give
$\sqrt{8q_0}(1+\log q_0)$ for any partial sum of $\chi_0$.
Inclusion-exclusion over $R$ costs at most $\tau(q)$.
Finally $\tau(q)\ll_\epsilon q^\epsilon$ for each $\epsilon>0$,
by $a+1\le2^a\le p^{a\epsilon}$ at every sufficiently large prime
and taking a fixed multiplicative constant at the finitely many others.

Suppose no prime $s\le y$ gives $\chi(s)=-1$.
Put $Z=U^{0.01}$, $X_0=yZ$ and $\rho=\varphi(q)/q$.
The count of $a\le X_0$ coprime to $q$ is $\rho X_0+O(\tau(q))$
by inclusion-exclusion. Those with a prime factor greater than $y$
number at most
$$
 \sum_{b\le Z,\ (b,q)=1}\pi(X_0/b)
 \le\frac{7X_0}{\log y}\sum_{b\le Z,\ (b,q)=1}\frac1b
 \le(0.07e+o(1))\rho X_0 .
$$
The prime bound follows from $\pi(x)\le7x/\log x$ as in the explicit
argument. For the last step put $\delta=1/\log Z$. The reciprocal sum
is at most
$$
 e\zeta(1+\delta)\prod_{p\mid q}(1-p^{-1-\delta})
 \le (e+o(1))\rho\log Z.
$$
Indeed the ratio of the product to $\rho$ is bounded by
$\exp(\delta\sum_{p\mid q}(\log p)/(p-1))=1+o(1)$.
Split at $\log q$ and use (1) of the explicit argument for the
small primes and $\sum_{p\mid q}\log p\le\log q$ for the rest.
The exponent is $O(\delta(1+\log\log q))=o(1)$ uniformly.

Every coprime $a$ with all prime factors at most $y$ has character 1.
It follows that the sum in (5) at $x=X_0$ is at least
$(1-0.14e-o(1))\rho X_0$. Since $\rho\ge1/(1+\log q/\log2)$,
this is $\gg U^{1.01}/(\log U)^2$, contradicting (5).
This excludes every $2\le h<G$. The case $h=0$ was already excluded
by $F\equiv3\bmod4$.

## The one remaining shift

The following independent estimate works for all $k=pt\le M$
with $p>M^\beta$ prime, $1/2<\beta<1$. For each fixed $n$ at most
$O_\epsilon(M^{3/2-\beta+\epsilon})$ such indices have
$p\mid\varphi(n-k^2)$. For every other such index $F+1$ is not a
square because the exponent of $p$ in $k\varphi(k)$ is exactly one,
using $t<p$.

First discard $p\mid n$ at cost at most
$\omega(n)M^{1-\beta}$. If $p\mid\varphi(m)$, then $p^2\mid m$
or $q=ap+1$ is a prime divisor of $m$. The former would imply
$p\mid n$. For $a\le\sqrt M$, the latter implies
$q\mid a^2n-t^2$ by $n\equiv p^2 t^2\bmod q$. This is a positive
integer bounded by $M(M+1)^2$. For each $a,t$ its divisors determine
at most $M^{o(1)}$ choices for $q$ and hence $p$. Since
$t\le M^{1-\beta}$ this gives the desired bound.

For $a>\sqrt M$, put $b=m/q\le4M^{3/2-\beta}=:B$.
Then $p\mid n-b$ and $n-b>0$. There are at most $M^{o(1)}$
choices of $p$ for each $b$. As $p\nmid n$, also $p\nmid b$.
The congruence $t^2p^2\equiv n\bmod b$ allows at most
$4^{\omega(b)}\sqrt{\gcd(n,b)}$ residue classes.
At a prime power $\ell^f\mid b$ this follows by factoring off
the valuation of a square. If $\ell^f\mid n$ there are
$\ell^{\lfloor f/2\rfloor}$ roots. Otherwise a root requires
$v_\ell(n)=2c<f$ and there are at most $4\ell^c$ lifts of unit
roots. Two unit roots have difference or sum divisible by $\ell^{f-2c}$
for odd $\ell$, and by $2^{f-2c-1}$ for $\ell=2$, by factoring
the difference of squares. This gives at most four unit roots.
With $Y=M^{1-\beta}$ we have
$$
 \sum_{b\le B}\sqrt{\gcd(n,b)}(1+Y/b)
 \le\sum_{d\mid n,\ d\le B}
        \sqrt d\left(B/d+(Y/d)(1+\log B)\right)
 \le\tau(n)(B+Y(1+\log B)).
$$
All divisor losses are $M^{o(1)}$, proving the estimate.
Taking $\beta=0.94$ proves the final assertion of the theorem.

## A simpler bound without the second prime in (1)

For just $p\mid k$, $p>M^{3/4}$ and $p\equiv5\bmod12$, even powers
are excluded. If $F=x^3$, write $x+1=ap$ using $p\equiv2\bmod3$.
Then $p-1\mid (a-1)^3+1$ since $p-1\mid F+1$.
The integer $a$ is at most $2M^{7/12}$, and each $a$ determines
at most $M^{o(1)}$ choices of $p$ by the divisor bound.
For each $(a,p)$ we have $k\mid(ap-1)^3+1$ and hence only
$M^{o(1)}$ choices of $k$. Thus all potentially cubical indices lie
in a set of size $O_\epsilon(M^{7/12+\epsilon})$ independent of $n$.
For exponents at least five, enumerate $x\le M^{4/e}$ and
$5\le e\le4\log M/\log2$, and use $k\mid x^e+1$ to bound the
union by $O_\epsilon(M^{4/5+\epsilon})$.
If additionally $p\not\equiv1\bmod5$, the cube argument with 5
in place of 3 gives $O_\epsilon(M^{1/20+\epsilon})$ possible fifth
powers. Starting the enumeration at 7 instead gives
$O_\epsilon(M^{4/7+\epsilon})$, below the cube bound.
