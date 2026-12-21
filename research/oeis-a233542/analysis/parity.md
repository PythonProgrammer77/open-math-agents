# The cube-root cutoff in A233542

Set $N=n^2/4$, $z=N^{1/3}$, $M=\lfloor\sqrt{n-1}\rfloor$ and $F_n(k)=\varphi(k^2)\varphi(n-k^2)-1$ for $1\le k\le M$. Call an integer rough if it has no prime factor below $z$. Let $S$ count rough candidates greater than 1 and $T$ count those among them with exactly two prime factors, counted with multiplicity. Counts here are by $k$, so repeated outputs retain their multiplicities.

## An exact identity for large inputs

Since $F_n(k)\le k^2(n-k^2)-1\le N-1$, every rough candidate greater than 1 is prime or a product of two primes. Moreover, for some absolute $C>0$ and all $1\le k\le M$ once $n$ is large,

$$
 F_n(k)+1\ge \frac{k^2(n-k^2)}{C(\log\log n)^2}
                 \ge\frac{n-1}{C(\log\log n)^2}.
$$

The first bound follows from the elementary estimate $t/\varphi(t)\ll\log\log n$ for $1\le t\le n$, proved in [the density argument](density.md) by splitting prime factors at $\log n$. The second uses $(k^2-1)(n-k^2-1)\ge0$. In particular $F_n(k)>z$ for every $k$ once $n$ is sufficiently large. For these inputs the number of [A233542](https://oeis.org/A233542) witnesses is **exactly $S-T$**. For all $n>5$ a strict inequality $S>T$ is sufficient.

## What size gap would one expect?

The following is a comparison calculation for the integers through $N$. It gives no asymptotic for $F_n(k)$. The prime number theorem gives $(1+o(1))N/\log N$ rough primes. The number of rough products of two primes is

$$
 \sum_{z\le p\le\sqrt N}\big(\pi(N/p)-\pi(p)+1\big)
       \sim \frac{N}{\log N}
                   \int_{1/3}^{1/2}\frac{dt}{t(1-t)}
       =(\log 2)\frac{N}{\log N}.
$$

Indeed the terms involving $\pi(p)$ and 1 contribute $O(N/\log^2 N)$, and the prime number theorem applied first to $\pi(N/p)$ and then by partial summation to the outer prime sum gives the integral with $t=\log p/\log N$. These are standard applications of the [prime number theorem](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/).

For uniformly sampled odd integers the corresponding rough and semiprime proportions are asymptotic to $2(1+\log 2)/\log N$ and $2\log 2/\log N$. The arithmetic candidates have additional local biases. For instance every prime divisor of $k$ divides $\varphi(k^2)$ and therefore cannot divide $F_n(k)$.

## Two obstacles to an ordinary lower-bound sieve

First consider a hypothetical one-dimensional divisor model. Let $A_d$ be the number of $k$ with $d\mid F_n(k)$ and suppose the proposed main term is $Mg(d)$. The [linear sieve](https://doi.org/10.1017/S0305004125000258) in equations (2.4)–(2.5) of Matomäki and Zuniga–Alterman at level $D$ uses $s=\log D/\log z$. Its lower function vanishes for $s\le2$, and equals $2e^\gamma\log(s-1)/s$ for $2\le s\le4$. A positive leading constant requires going beyond $D=z^2=N^{2/3}$.

Yet $M\asymp N^{1/4}$. If $g(p)\asymp1/p$ uniformly on $N^{0.27}<p<N^{0.32}$, then for all large $n$ each predicted count in this range lies strictly between 0 and $1/2$. Integrality forces $|A_p-Mg(p)|\ge Mg(p)$. Consequently

$$
      \sum_{N^{0.27}<p<N^{0.32}} |A_p-Mg(p)|
          \gg M\sum_{N^{0.27}<p<N^{0.32}}\frac1p\gg M,
$$

by partial summation of the prime number theorem. All these primes are below $z$. Thus the standard requirement of a small sum of absolute remainders already fails at level $z$ for this model. This does not rule out cancellation among signed remainders or a different model.

Second, even a model with excellent divisor estimates can have no primes at all. This is the [classical sieve parity obstruction](https://warwick.ac.uk/fac/sci/maths/people/staff/harper/elementarymethodsnotes1.pdf#page=17). To match the odd-integer comparison, give the odd integers $j\le N$ weights $2(1+\lambda(j))$ and the even integers weight zero, with $\lambda(j)=(-1)^{\Omega(j)}$. For odd $d$ their total weight on multiples of $d$ equals

$$
       N/d+O(1)+2\lambda(d)
                \sum_{\substack{u\le N/d\\u\text{ odd}}}\lambda(u).
$$

The odd sum through $x$ equals the unrestricted sums through $x$ and $x/2$ added together, by $\lambda(2v)=-\lambda(v)$. The classical estimate $\sum_{u\le x}\lambda(u)\ll x/\log^{10}x$ recorded in [Harper's notes](https://warwick.ac.uk/fac/sci/maths/people/staff/harper/elementarymethodsnotes1.pdf#page=17) gives total absolute error $O_\epsilon(N/\log^9 N)$ for $d\le N^{1-\epsilon}$ at any fixed $0<\epsilon<1$. Even divisors have weight zero, as in the odd-integer model.

These weights vanish on every prime and equal 4 on each rough semiprime. Three rough prime factors would require the single endpoint $j=N=z^3$, which cannot affect the asymptotic. The rough mass above 1 and rough semiprime mass both have leading term $4(\log 2)N/\log N$. Thus even very strong generic divisor estimates do not by themselves guarantee the desired strict separation. The obstacle applies to a method. It gives no counterexample to the arithmetic conjecture.
