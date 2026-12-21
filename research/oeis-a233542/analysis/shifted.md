# A quantitative consequence for primes one less than a totient

Suppose the [A233542 conjecture](https://oeis.org/A233542) holds for all sufficiently large **prime** inputs. Then for every $\epsilon>0$ and all sufficiently large $Y$,

$$
 \#\{q\le Y\mid q\text{ prime},\ q+1\text{ is an Euler totient}\}
 \ \ge\
 \exp\left[\left(\tfrac12-\epsilon\right)
    \frac{\log Y\log\log\log Y}{\log\log Y}\right].
$$

In particular the conjecture would imply a count larger than any fixed power of $\log Y$. This implication uses an upper bound on how often the same output can be reused. The latter estimate is unconditional.

## How many inputs can give the same output?

Let $X$ be large, $L=\log\log X$ and $R(X)=(\log X)\log L/L$. Fix $1\le w\le X^2$. We bound the number of pairs of positive integers $k,m$ satisfying

$$
              k^2+m\le X,\qquad \varphi(k^2)\varphi(m)=w.
$$

For every fixed $0<\eta<1$, uniformly in $w$ this count is at most

$$
                    X\exp(-(1-\eta+o(1))R(X)).
                    \tag{1}
$$

First, $k\mid w$ since $\varphi(k^2)=k\varphi(k)$. There are at most $\exp(O((\log X)/L))$ possible $k$. To see this, write $w=\prod r^{a_r}$. The primes $r\le\sqrt{\log X}$ contribute at most $(1+2\log X/\log 2)^{\sqrt{\log X}}$ to the divisor count. The other primes satisfy $\sum a_r\le 4\log X/L$, so their contribution is at most $2^{4\log X/L}$ using $a_r+1\le 2^{a_r}$.

Next, every prime $p\mid m$ satisfies $p-1\mid w$. Put $\delta=(1-\eta)\log L/L$ and $\sigma=1-\delta$. Weight each admissible $m\le X$ by the majorant $(X/m)^\sigma$. Their number is bounded above by

$$
                X^\sigma\prod_{p-1\mid w}(1-p^{-\sigma})^{-1},
$$

where $p$ runs over primes. For large $X$ we have $\sigma>3/4$, so the logarithm of this product is

$$
 \ll \sum_{p-1\mid w}p^{-\sigma}
 \le \sum_{d\mid w} d^{-\sigma}
 \le \prod_{r\mid w}(1-r^{-\sigma})^{-1}
 \le \exp\left(O\left(\sum_{r\mid w} r^{-\sigma}\right)\right),
$$

with $r$ restricted to primes. The sum in this last exponential is $o(L)$. Indeed $\sum_{r\le\log X} 1/r\ll\log L$ by taking logarithms in [estimate (2) of the density argument](density.md), so the primes through $\log X$ contribute $O(L^{1-\eta}\log L)=o(L)$. There are $O(\log X/L)$ prime divisors above $\log X$, each contributing at most $(\log X)^{-\sigma}=L^{1-\eta}/\log X$.

Thus the logarithm of the product over $p$ is at most $\exp(o(L))=(\log X)^{o(1)}=o(R(X))$. Since $X^\sigma=X\exp(-(1-\eta)R(X))$, multiplying by the bound on the possible $k$ proves (1). This argument estimates all $m$ with $\varphi(m)\mid w$ from above by relaxing the conditions on their prime factors. Related bounds on individual totient fibers are discussed in [Pollack, Pomerance and Treviño, page 2](https://math.dartmouth.edu/~carlp/monotone4-1.pdf#page=2).

## Applying the conjecture to prime inputs

Take $X=2\sqrt Y$. By the [prime number theorem](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/) there are $\gg X/\log X$ primes $n$ in $(X/2,X]$. Choose one witness for each such $n$. Since $k^2$ and $m$ are strictly between 0 and their prime sum, $\gcd(k^2,m)=1$. Therefore

$$
          q+1=\varphi(k^2)\varphi(m)=\varphi(k^2m)
                  \le k^2m\le n^2/4\le Y,
$$

where $q$ is prime. Each such $q$ can account for at most (1) inputs, taking $w=q+1$. Dividing the number of inputs by this bound gives at least $\exp((1-\eta+o(1))R(X))$ distinct $q$, since $\log\log X=o(R(X))$. Finally $R(2\sqrt Y)=(1/2+o(1))R(Y)$. Choosing $\eta$ sufficiently small proves the stated implication.
