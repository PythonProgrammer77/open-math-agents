# A uniform bound for square products of two totients

For every sufficiently large integer n, put $M=\lfloor\sqrt{n-1}\rfloor$. There is an absolute $c>0$ such that

$$
\#\{1\le k\le M: k\varphi(k)\varphi(n-k^2)\text{ is a square}\}
 \ll M\exp(-c(\log M)^{1/3}).
$$

In particular this bounds the number of candidates $F=p(p+2)$, even without requiring either factor to be prime. This is the exceptional gap in the discriminant argument. We use the [Brun–Titchmarsh inequality](https://encyclopediaofmath.org/wiki/Brun-Titchmarsh_theorem) only for primes in the class 1 modulo a positive integer. All other estimates are detailed below. The result is a written argument.

## Large square divisors of the first totient

Let $L=\log M$, $y=\exp(L^{1/3})$, $z=\exp(L^{2/3})$ and $W=k\varphi(k)$. We show that with at most $O(M\exp(-cL^{1/3}))$ exceptions, the largest $v$ with $v^2\mid W$ satisfies $v\le z^{1/20}$.

First discard k where $\ell^2\mid W$ for a prime $\ell>y$. As $W=\prod_{p^a\parallel k}p^{2a-1}(p-1)$, one of the following must occur.

1. $\ell^2\mid k$.
2. A prime $p\mid k$ satisfies $\ell^2\mid p-1$.
3. $\ell\mid k$ and a distinct prime divisor $p$ of k satisfies $\ell\mid p-1$.
4. Two distinct prime divisors of k are both 1 modulo $\ell$.

Using $\sum_{1<j\le M,\ j\equiv1\bmod d}1/j\le(1+L)/d$ and counting multiples, the four costs are together $O(M(1+L)^2\sum_{\ell>y}\ell^{-2})=O(M(1+L)^2/y)$.

For a positive integer u let $u_y$ denote its largest divisor with prime factors at most y. Set $\delta=1/\log y$. We claim

$$
 \sum_{k\le M}\frac{(W_y)^\delta}{k}\le (1+L)^C.
$$

Indeed $k\mapsto W_y^\delta$ is multiplicative. Its Euler product at exponent 1, restricted to primes through M, is finite. For a prime p the summands of positive exponent form a geometric series of ratio at most $p^{-1+2\delta}$, bounded away from 1 uniformly for large M. The first summand is $p_y^\delta ((p-1)_y)^\delta/p$ with $p_y^\delta\le e$. Hence the logarithm of this product is at most a constant times

$$
 \sum_{p\le M}\frac{((p-1)_y)^\delta}{p}
 =\sum_{d\le M} g(d)\sum_{\substack{p\le M\\p\equiv1\bmod d}}\frac1p .
$$

Here $g$ is multiplicative, $g(1)=1$, and $g(\ell^a)=\ell^{a\delta}-\ell^{(a-1)\delta}$ for $a\ge1$, $\ell\le y$, and zero for $\ell>y$. The inner sum is $O(\log(2+L)/\varphi(d))$ uniformly in d. In fact primes $p\le2d$ contribute $O(1/d)$, and on $2^j d<p\le2^{j+1}d$ for $j\ge1$ Brun–Titchmarsh at $2^{j+1}d>d$ with reduced class 1 gives $O(1/((j+1)\varphi(d)))$ after division by $2^jd$. Summation proves the bound, with the case $d=1$ also following from the elementary prime reciprocal bound below. Furthermore,

$$
 \sum_{d\ge1}\frac{g(d)}{\varphi(d)}
 =\prod_{\ell\le y}\left(1+\frac{\ell^\delta-1}{(\ell-1)(1-\ell^{\delta-1})}\right)
 \le\exp\left(O\left(\delta\sum_{\ell\le y}\frac{\log\ell}{\ell}\right)\right)=O(1).
$$

The last bound follows from $\sum_{p\le t}(\log p)/p\le2\log t$, by counting factors of $\lfloor t\rfloor!$. We will also use $\sum_{p\le t}1/p\ll\log\log(3t)$, from the Euler product for $\zeta(1+1/\log t)\le1+\log t$ and $p^{1/\log t}\le e$. This proves the moment claim. Outside the first exceptional set, $v^2\mid W_y$. By the moment bound, $v>z^{1/20}$ costs at most
$M(1+L)^C z^{-\delta/10}\ll M\exp(-cL^{1/3})$.

## Freezing the small divisors

Write $m=n-k^2$ and $d=\prod_{p\le z,\ p\mid km}p$. Discard indices for which $d>M^{1/5}$. Such a d has a squarefree divisor b in $(M^{1/5},M^{1/5}z]$ by adjoining one prime factor at a time. Modulo b the congruence $k(n-k^2)\equiv0$ has at most $3^{\omega(b)}$ solutions by the Chinese remainder theorem and the degree bound for each prime, uniformly even when the prime divides n. As $M^{1/5}z<M$, the discarded count is bounded, with $\lambda=1/\log z$, by

$$
 2M M^{-\lambda/5}\prod_{p\le z}(1+3p^{\lambda-1})
 \le 2M\exp(-L^{1/3}/5+O(\log L)).
$$

We also discard $k<M/z^{1/20}$, which costs less. For each remaining d and each root class modulo d, **among k giving this exact d**, the sets of primes up to z dividing k and m are both determined. This includes a prime dividing both. Thus

$$
 C=\frac{\prod_{p\le z,\ p\mid k}(1-1/p)}
          {\prod_{p\le z,\ p\mid m}(1-1/p)}
$$

is constant in that class. The factors above z change the ratio by a relative $O(L/z)$, since $km\le M(M+1)^2$ has $O(L)$ prime divisors.

## Using the square condition

Write $W=a v^2$ with a squarefree. Then $W\varphi(m)$ is a square precisely when $\varphi(m)=a s^2$ for some positive integer s. For every $u\ge1$, $u/\varphi(u)\le1+\log(u)/\log(2)$ by ordering its distinct prime divisors and bounding the j-th from below by $j+1$, so the product telescopes. Consequently

$$
 s=v\sqrt{\varphi(m)/W}\ll v\sqrt L\, M/k\le z^{3/20}
$$

for all sufficiently large M, since $n\le(M+1)^2$. For each pair of integers $(s,v)$, we have

$$
 \frac{n}{k^2}=1+\frac{m}{k^2}
  =1+(s/v)^2 C(1+O(L/z)).
$$

It follows that k lies within $O(ML/z)$ of $\sqrt{n/(1+(s/v)^2 C)}$, uniformly in the size of C. Within a fixed root class this gives $O(ML/(zd)+1)$ possibilities. Sum over at most $z^{1/5}$ pairs and all d to obtain

$$
 \ll z^{1/5}\sum_{d\le M^{1/5}}3^{\omega(d)}
 \left(\frac{ML}{zd}+1\right)
 \ll z^{1/5}(ML/z+M^{1/5})(1+L)^3.
$$

Here $3^{\omega(d)}$ is at most the number of ordered factorizations into three positive factors. The bound is smaller than the claimed error. Including the discarded indices finishes the proof.

The same proof for $F+1$ says nothing about $F$ itself being a cube. It controls the special case where $F+1$ is square, which includes all twin-factor products and may also include prime candidates.
