# How large must a witness for A233542 be?

For the [OEIS A233542 conjecture](https://oeis.org/A233542), write

$$
 F_n(k)=\varphi(k^2)\varphi(n-k^2)-1,\qquad 1\le k,\quad k^2<n.
$$

Let $b(n)$ be the least $k$ for which $F_n(k)$ is prime, with $b(n)=+\infty$ if no such $k$ exists. All logarithms below are natural.

## Theorem

For all sufficiently large $X$ and all integers $1\le K\le\sqrt X$, one has the unconditional estimate

$$
 \boxed{\quad
 \#\{6\le n\le X\mid b(n)\le K\}
 \ \le\ \sum_{6\le n\le X}\#\{1\le k\le K\mid k^2<n,\ F_n(k)\text{ prime}\}
 \ \ll\ \frac{X K\log\log\log X}{\log X}.\quad}
 \tag{1}
$$

The implied constant is absolute.

In particular, if $K(X)=o(\log X/\log\log\log X)$, then for all but $o(X)$ integers $n\le X$ there is no witness $k\le K(X)$. For example, almost all $n$ have no witness up to $(\log n)^{0.99}$. Taking $K=\lfloor\sqrt X\rfloor$ bounds the mean of A233542 up to $X$ by $O(\sqrt X\log\log\log X/\log X)$.

The result is an upper bound on how frequently small witnesses succeed. It leaves the existence of a witness for each $n>5$ open.

## Proof

Write $L=\log\log X$. The key is to separate the largest prime factor $p$ of $m=n-k^2$. When $m=ap$ with $p\nmid a$, the two quantities required to be prime are

$$
                 p,\qquad Ap-(A+1),\qquad A=\varphi(k^2)\varphi(a).
$$

We first give the uniform sieve estimates and then average their dependence on $A$.

### 1. Elementary estimates for products over primes

Throughout, $p$ and $r$ in prime sums and products denote primes. The argument $w$ of $H$ is a positive integer. Write

$$
 H(w)=\prod_{r\mid w}(1-1/r)^{-1},\qquad
 E(y)=\prod_{r\le y}(1-1/r)^{-1}.
$$

For $y\ge 2$ we have

$$
 \sum_{r\le y}\frac{\log r}{r}\le 2\log y,\qquad
 \log y\le E(y)\ll\log y.
 \tag{2}
$$

Indeed, with $N=\lfloor y\rfloor$, the exponent of $r$ in $N!$ is at least $\lfloor N/r\rfloor\ge N/(2r)$. Compare with $\log N!\le N\log N$. Expanding $E(y)$ includes the harmonic sum through $N$, proving the lower bound. For the upper bound take $\delta=1/\log y$. Replacing $1/r$ by $r^{-1-\delta}$ changes the logarithm of the product by at most $2\delta\sum_{r\le y}(\log r)/r\le4$. The new product is at most $\sum_{j\ge1}j^{-1-\delta}\le1+1/\delta$.

For $y\ge e^4$, put $s=1-1/\log y$ and call an integer $y$-smooth if all its prime factors are at most $y$. This includes 1. Similarly,

$$
 Z_y=\sum_{a\,\text{smooth up to }y}a^{-s}
     =\prod_{r\le y}(1-r^{-s})^{-1}\ll\log y.
 \tag{3}
$$

In fact $r^{-s}\le2^{-3/4}$ and $0\le r^{-s}-1/r\le e(\log r)/(r\log y)$ for $r\le y$. Thus the change in the logarithm from $E(y)$ is bounded by an absolute constant. For $w\le 2X^4$, splitting the factors at $\log X$ now gives

$$
                      H(w)\ll L. \tag{4}
$$

The small factors contribute at most $E(\log X)$, and there are $O(\log X)$ distinct prime divisors, so the larger factors contribute a bounded product.

### 2. A uniform upper sieve for two linear forms

We use the following special cases of the [Selberg upper-bound sieve](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/). The derivation is included to make the dependence on the coefficients explicit. Uniformly in positive integers $A$ and real $V\ge3$,

$$
 \#\{p\le V\mid p\text{ prime},\ Ap-(A+1)\text{ prime}\}
 \ll H(A(A+1))\,\frac{V}{(\log V)^2}.
 \tag{5}
$$

Also, for any prime $r$ and any residue $c$ modulo $r$,

$$
 \sum_{\substack{r<p\le X\\p\equiv c\!\!\!\pmod r}}\frac1p
 \ll \frac{L}{r}.
 \tag{6}
$$

To prove both bounds, consider either $Q(t)=t(At-A-1)$ or $Q(t)=rt+c$, choosing $0\le c<r$ in the latter case. For a prime $\ell$, let $\nu(\ell)$ be the number of roots modulo $\ell$. In the first case this is 2 except at $\ell\mid A(A+1)$, where it is 1. In the second case we can take $c\ne0$, since in (6) the zero class contributes nothing. There is then one root at every prime except $r$, where there are none.

Put $R=V^{1/10}$, $z=R^{1/16}$ and let $P$ be the product of primes $\ell\le z$ with $\nu(\ell)>0$. We can suppose $V$ sufficiently large since bounded $V$ is covered by adjusting constants. On divisors of $P$, extend $\nu$ multiplicatively and define multiplicative functions by

$$
       g(\ell)=\nu(\ell)/\ell,\qquad
       h(\ell)=g(\ell)/(1-g(\ell)).
$$

Each $g(\ell)$ is strictly between 0 and 1. The Chinese remainder theorem gives $\#\{1\le t\le V\mid d\mid Q(t)\}=Vg(d)+O(\nu(d))$ for every $d\mid P$.

All divisors below divide $P$. Set

$$
 G=\sum_{m\le R} h(m),\qquad
 \lambda_d=\frac{\mu(d)}{Gg(d)}\sum_{\substack{m\le R\\d\mid m}}h(m)
 \quad(d\le R).
$$

Here $\mu$ is the Möbius function. We have $\lambda_1=1$ and $|\lambda_d|\le 1/g(d)\le d$. Thus the number of $t$ passing the sieve is bounded by

$$
 \sum_{t\le V}\left(\sum_{\substack{d\le R\\d\mid Q(t)}}\lambda_d\right)^2
 = V\sum_{d,e\le R}\lambda_d\lambda_e g(\operatorname{lcm}(d,e))+O(R^6)
 = V/G+O(R^6).
$$

The error uses $\nu(\operatorname{lcm}(d,e))\le de$. For the last equality, expand
$g(\operatorname{lcm}(d,e))=g(d)g(e)\sum_{j\mid\gcd(d,e)}1/h(j)$.
Interchanging the two divisor sums in the definition of $\lambda_d$ gives $\sum_{d\le R,\,j\mid d}g(d)\lambda_d=\mu(j)h(j)/G$ for $j\le R$. This evaluates the quadratic form.

Finally, choose a random divisor of $P$ by including each $\ell$ independently with probability $g(\ell)$. Its mass at $m$ is $h(m)\prod_{\ell\mid P}(1-g(\ell))$. Its expected logarithm is at most $2\sum_{\ell\le z}(\log\ell)/\ell\le4\log z=(\log R)/4$. Markov's inequality gives

$$
                1/G\le 2\prod_{\ell\mid P}(1-g(\ell)).
$$

In the first case the product is at most $E(z)^{-2}H(A(A+1))$, since $1-2/\ell\le(1-1/\ell)^2$. Prime pairs lost in the sieve have $t\le z+2$, using $A(t-1)-1\ge t-2$. This proves (5) by (2).

In the second case the product is at most $2/E(z)$ and the sieve loses at most $z$ prime values. Hence $\#\{1\le t\le V\mid rt+c\text{ prime}\}\ll V/\log(2V)$ for every $V\ge1$. For $p>r$ write $p=rt+c$, so $t\ge1$ and $1/p\le1/(rt)$. Summing this estimate on $2^j\le t<2^{j+1}$ gives (6).

### 3. An averaged estimate for the exceptional prime factors

Fix $\log X\le y\le X$, with $s$ and $Z_y$ from (3). Choose $k$ uniformly from $1,\ldots,K$ and independently choose a $y$-smooth $a$ with probability $a^{-s}/Z_y$. For $A=\varphi(k^2)\varphi(a)$ and $W=A(A+1)$, we claim

$$
       \mathbb E\big[{\bf1}_{a\le X} H(W)\big]
       \ll \log L+\frac{L^2}{\log y}.
       \tag{7}
$$

A pointwise use of (4) would give $L$ in place of $\log L$ in the final bound. Averaging the exceptional factors is what saves this logarithm.

Set $B=L^3$ and $U=(\log X)^2$. Let $\mathcal G$ be the event that some prime $p>U$ occurs in $a$ with exponent exactly one. Under our law, prime exponents for $p\le y$ are independent and $\Pr(p\mid a)=p^{-s}$. Consequently

$$
 \Pr(\mathcal G^c)=\prod_{U<p\le y}(1-p^{-s}+p^{-2s})
       \ll\frac{\log U}{\log y}.
$$

When $y<U$, the claimed inequality is trivial. Otherwise use $1-p^{-s}+p^{-2s}\le 1-1/p+e^2/p^2$ and (2). Since $a\le X$ gives $W\le2X^4$, (4) bounds the contribution of $\mathcal G^c$ in (7) by $O(L^2/\log y)$.

For $B<r\le U$, we next show

$$
                     \Pr(r\mid W,\ \mathcal G)\ll L/r. \tag{8}
$$

If $r\mid\varphi(k^2)$, then $r\mid k$ or some prime divisor $p$ of $k$ satisfies $p\equiv1\pmod r$. Their combined probability is at most $1/r+\sum_{r<p\le K,\,p\equiv1\bmod r}1/p\ll L/r$ by (6). The same reasoning gives the bound for $r\mid\varphi(a)$ using $p^{-s}\le e/p$ for $p\le y$.

It remains to handle $r\mid A+1$. On $\mathcal G$, write $a=bp$ with $U<p\le y$ and $p\nmid b$. For each fixed $k,b$, the congruence

$$
              \varphi(k^2)\varphi(b)(p-1)\equiv-1\pmod r
$$

is impossible or selects one residue class for $p$. Since $p>U\ge r$, formula (6) bounds the sum of $p^{-s}$ over this class by $O(L/r)$. Sum over every $y$-smooth $b$ with weight $b^{-s}/Z_y$. This gives an upper bound since each admissible $a$ appears at least once. It proves (8).

For any $W$,

$$
 H(W)\le E(B)+ H(W)\sum_{\substack{r\mid W\\r>B}}\frac1r
$$

by $1-\prod(1-1/r)\le\sum 1/r$ over the indicated factors. If $a\le X$, the part of the sum with $r>U$ is $O(\log X/U)$. For the rest take expectations on $\mathcal G$ using (4) and (8). The resulting bound is

$$
   \mathbb E[{\bf1}_{a\le X}{\bf1}_{\mathcal G} H(W)]
        \ll \log B+L\left(\frac{\log X}{U}
                       +L\sum_{r>B}r^{-2}\right)
        \ll\log L.
$$

This proves (7).

### 4. Summing over the largest prime factor

For each $k$ we may count all $m\le X$, dropping the condition $k^2+m\le X$ for this upper bound. The $\log X$-smooth values of $m$ contribute $o(X/\log X)$ per $k$ by (3), since their number is at most

$$
          X^{1-1/L} Z_{\log X}\ll X e^{-(\log X)/L} L.
$$

Those divisible by $p^2$ for some $p>\log X$ contribute at most $X\sum_{p>\log X}p^{-2}\ll X/\log X$.

For the remaining $m$, let $p$ be the largest prime factor and $m=ap$. We have $p\nmid a$. Group the primes by

$$
       \sqrt y<p\le y,\qquad y=X^{1/u},\qquad u=1,2,4,8,\ldots,\quad y\ge\log X.
$$

These intervals cover all the required primes. The cofactor $a$ is $y$-smooth. For fixed $k,a$ put $V=\min(y,X/a)$. There are no terms if $V\le\sqrt y$. Otherwise (5) bounds their count by $O(H(W)V/(\log y)^2)$.

With $\delta=1/\log y$ and $s=1-\delta$, the inequality $\min(1,t)\le t^\delta$ gives

$$
               V\le (X/a)(ay/X)^\delta=X e^{1-u} a^{-s}.
$$

After summing over $k\le K$ and $y$-smooth $a\le X$, equations (3) and (7) bound the contribution of this group by

$$
 \ll KX e^{-u}\left(
      \frac{u\log L}{\log X}+\frac{u^2 L^2}{(\log X)^2}\right).
$$

Both $\sum u e^{-u}$ and $\sum u^2e^{-u}$ converge. The exceptional contributions also fit into (1), completing the proof.
