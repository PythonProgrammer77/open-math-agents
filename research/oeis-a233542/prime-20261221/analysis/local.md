# A uniform arithmetic estimate for the local factors

For $X<n\le2X$ put $M=\sqrt X$, $L=\log\log M$, and use natural logarithms. For $1\le k\le M$ let
$$
 m=n-k^2,\qquad W=k\varphi(k)\varphi(m),\qquad F=W-1,\qquad H(v)=v/\varphi(v).
$$
All prime indices in sums below denote positive primes. The estimates hold uniformly in $n$, including squares.

## Theorem

For each fixed $D>0$, with at most $O_D(M/L^D)$ exceptions among $k\le M$,
$$
 H(W)=e^\gamma\log L+O_D(\log\log L).
 \tag{1}
$$
The same estimate holds for
$$
 \mathfrak S(W)=H(W)\prod_{r\nmid W}\left(1-\frac1{(r-1)^2}\right).
 \tag{2}
$$
The key new point for this family is the upper bound on the contribution from $\varphi(n-k^2)$ at **fixed** $n$. The small primes of a typical totient supply the main term, and the proof controls the remaining primes in reciprocal weight. Equation (2) is an unconditional arithmetic estimate about the inputs to a local model. Its interpretation as a prediction for primes is a separate issue.

### The lower bound and the target tail

Put $y=L/((D+4)\log L)$ and $B=L(\log L)^4$. For all but $O_D(M/L^{D+2})$ indices every $r\le y$ divides $\varphi(k)$. Indeed [Pollack and Pomerance, Lemmas 3 and 4](https://math.dartmouth.edu/~carlp/ppp7.pdf#page=2) bound the proportion missing $r$ by $O(\exp(-L/(r-1)))$ by excluding prime factors congruent to 1 modulo $r$. Sum over $r\le y$.

We will prove, outside $O_D(M/L^D)$ indices, that
$$
 \sum_{\substack{r\mid W\\r>B}}\frac1r\ll\frac1{\log L}.
 \tag{3}
$$
The estimates $\prod_{r\le t}(1-1/r)^{-1}=e^\gamma\log t+O(1)$ and $\sum_{r\le t}1/r=\log\log t+O(1)$ are [Mertens' estimates](https://en.wikipedia.org/wiki/Mertens%27_theorems). The product through $y$ is a lower bound for $H(W)$, and the product through $B$ times $\exp(O(1/\log L))$ is an upper bound. This gives (1). On the same good set the extra product in (2) is $1+O(1/y)$ by absolute convergence beyond $y$, proving the second assertion.

### A counting device

For a set of primes $r>B$ each of weight $1/r$, if their total weight exceeds $T=1/\log L$ then
$$
 \sum_{r_1,\ldots,r_h\ {\rm distinct}}\frac1{r_1\cdots r_h}\ge (T/2)^h
 \quad\text{provided }h/B\le T/2.
 \tag{4}
$$
The sum is ordered. At each step the mass already used is at most $h/B$. We use $h=\lceil(D+2)\log L\rceil$ in this device.

For $v=k$ or $m$, let $\mathcal P$ be any collection of distinct prime divisors of $v$ whose product is $\le M$. For a specified list $t_1,\ldots,t_j$ in this collection the number of indices $k$ allowing the list is at most
$$
 2^{j+1}M/(t_1\cdots t_j).
 \tag{5}
$$
For $v=k$ use ordinary divisibility. For $v=m$ use $k^2\equiv n$ with at most two roots at each prime and the Chinese remainder theorem. The bound holds for collections chosen depending on $k$.

Consider primes $r>B$ furnished by this collection, meaning $r=t$ or $r\mid t-1$ for some $t\in\mathcal P$. Separate these two possibilities before applying (4) so that a chosen $t$ is only used in one role at a time.

* For primes furnished as $r=t$, use (5) directly with distinct $t$. The sum of the left side of (4) over $k$ is at most $2M(2\sum_{r>B}r^{-2})^h$.
* For primes furnished by $r\mid t-1$, group equal $t$ as above. In a block the possible $t$ satisfy
$$
 \sum_{\substack{t\le M\\ t\equiv1\bmod R}}\frac1t\ll\frac{L}{\varphi(R)}
 \le \frac{2^{\omega(R)} O(L)}{R}.
$$
For the first bound, the possible term $t\le2R$ contributes $O(1/R)$. On the intervals $(2^jR,2^{j+1}R]$, $j\ge1$, use [Brun–Titchmarsh](https://en.wikipedia.org/wiki/Brun%E2%80%93Titchmarsh_theorem) and divide by $2^jR$ to obtain $O(1/((j+1)\varphi(R)))$. This proves the bound also when $R>M$ by the empty sum. Use (5) for the distinct primes assigned to the blocks. Then drop the product and distinctness constraints in summing their positive reciprocal majorants. There are at most $h^h$ partitions and $\sum_{r>B}1/r^2\ll1/B$. Thus the sum of the left side of (4) over all indices is at most
$$
 2M(C hL/B)^h
$$
for an absolute constant $C$. This also dominates the first case.

By (4), the number of indices with either of the two tail weights exceeding $T$ is $\ll M(C' hL/(BT))^h=O_D(M/L^D)$, since $h=O_D(\log L)$.

Apply this first to all prime divisors of $k$. For the primes $\le M$ dividing $m$, their product is at most $2M^2$. Partition them greedily into blocks of product at most $M$, closing each block when the next prime would make the product exceed $M$. Any two consecutive blocks have combined product $>M$, so there are at most five blocks for large $M$. Taking a union bound over their positions proves the same total tail bound up to an absolute factor. This handles everything in (3) except the contribution of primes $q>M$ dividing $m$. There are at most two such primes. Their direct reciprocals are $O(1/M)$.

### The divisors of $q-1$ for a large prime factor $q$ of $m$

We need an estimate uniform in the arithmetic of $n$. Let $\rho_n(d)$ denote the number of solutions of $x^2\equiv n\bmod d$. We use
$$
 \sum_{d\le2M}\frac{\rho_n(d)}{d}\le \exp(C_1 L)
 \tag{6}
$$
for an absolute $C_1$. Indeed $\rho_n(r^a)\le4r^{\lfloor a/2\rfloor}$. When $r^a\mid n$, count multiples of $r^{\lceil a/2\rceil}$. Otherwise the valuation of $n$ must equal $2b<a$, and dividing by $r^{2b}$ leaves a unit quadratic congruence with at most four roots and $r^b$ possible lifts per root. The bound of four follows by factoring the difference of two unit squares, with at most one factor divisible by an odd prime and at most one factor divisible by 4 at the prime 2. Thus $\sum_{a\ge1}\rho_n(r^a)/r^a\ll1/r$. Multiplicativity and Mertens' theorem give (6).

Put $d=m/q$. The contribution of $r\mid d$ is already controlled by the direct reciprocal estimate for primes of $m$. The range $r>(\log M)^2$ has weight $O(1/\log M)$ per $q$ by counting its prime factors. Split the rest into two ranges, using the parameters in the table.

| Range of $r$ | Upper endpoint $U$ | $J$ | $h_0$ |
|---|---|---|---|
| $B<r\le L^{10}$ | $L^{10}$ | $\exp(12L\log L)$ | $\lceil30L\rceil$ |
| $L^{10}<r\le(\log M)^2$ | $(\log M)^2$ | $\exp(3L^2)$ | $\lceil10L^2\rceil$ |

Fix one row. For $M<q\le MJ$, an exceptional $q$ with $h_0$ or more distinct primes $r$ from the row dividing $q-1$ lies in the class $1\bmod R$ for a product $R$ of $h_0$ such primes. There are at most $MJ/R$ integers $q>1$ in that class through $MJ$, and any prime $q>M$ divides $n-k^2$ at at most two indices $k\le M$. Thus at most
$$
 2MJ\frac{(\sum_{r\le U}1/r)^{h_0}}{h_0!}
 \ll 2MJ\frac{(C_2\log L)^{h_0}}{h_0!}
 =O_D(M/L^D)
$$
indices are exceptional. For the first row the logarithm after factoring out $M$ is at most $12L\log L-(30+o(1))L\log L$, and in the second it is at most $3L^2-(20+o(1))L^2\log L$. For the remaining indices the two ranges have weights at most $h_0/B$ and $h_0/L^{10}$ respectively, each $O(T)$.

For $q>MJ$, we have $d\le2M/J$. Take $h_1=\lceil L\rceil$. The product $R$ of any $h_1$ primes from the row satisfies $R\le U^{h_1}\le J/2$ for large $M$. If these primes divide $q-1$ and are coprime to $d$, then
$$
 k^2\equiv n\bmod d,\qquad k^2\equiv n-d\bmod R.
$$
Since $dR\le M$, this gives at most $2M\rho_n(d)2^{h_1}/(dR)$ indices. Sum over $d$ using (6) and over unordered choices of $R$. The result is
$$
 \ll M\exp(C_1L)\frac{(2C_2\log L)^{h_1}}{h_1!}
 =M\exp(-(1+o(1))L\log L).
$$
Outside this exceptional set the reciprocal weight from each range is at most $h_1/B=O(T)$. This proves (3) and the theorem.

## Why this is a local center

For fixed $W$ and finite cutoff $z$, choose a uniform random unit $u$ modulo $\prod_{r\le z}r$. The probability that $Wu-1$ has no prime divisor through $z$, divided by the same probability for a uniform integer, equals
$$
 \prod_{\substack{r\le z\\r\mid W}}(1-1/r)^{-1}
 \prod_{\substack{r\le z\\r\nmid W}}\left(1-\frac1{(r-1)^2}\right).
$$
Indeed $Wu-1$ avoids zero automatically at a prime of $W$, and otherwise excludes one of the $r-1$ units. The Chinese remainder theorem gives independence in this model. The ratio tends to (2). This model respects the exact forced prime divisors of $F+1$ and the forced residue $-1$ at each of them. It gives no independence theorem for the actual unit values $u=1$, across primes or across different $k$.
