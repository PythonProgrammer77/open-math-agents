# More than $2^{784}$ exact inputs from a single certified prime

There are more than $2^{784}$ distinct integers $n>2^{5279}$ for which the prime required in [A233542](https://oeis.org/A233542) exists. This is one finite, sparse family with explicitly computable witnesses. The same 5820-bit prime works throughout. The [basic construction](exact.py) gives more than $2^{562}$ inputs above $2^{3280}$. The [extended count](extended.py) uses the same prime with a wider choice of factors, establishing the larger bound above. Both scripts run in standard Python with assertions enabled, using trial division for the small primes and a deterministic Lucas sequence certificate for the large one.

## The shared prime

For each odd $1\le u\le1971$ let
$$
 R_u=\{r\in\{1,\ldots,10\}\mid 2^r u+1\text{ is prime}\},
 \qquad S=\{u\text{ in this range}\mid |R_u|\ge3\}.
$$
Trial division up to the square root suffices for every choice, since all candidates are at most $2^{10}\cdot1971+1$. There are 300 members of $S$, with the following multiplicities.

| Number of choices | 3 | 4 | 5 | 6 |
|---|---|---|---|---|
| Number of $u$ | 166 | 79 | 40 | 15 |

Put
$$
 U=\prod_{u\in S}u,\qquad e=3080,\qquad q=2^e U-1.
$$
The finite checks are
$$
 \sum_{u\in S}\min R_u=541,\qquad \sum_{u\in S}\max R_u=2539,\qquad
 2^{2739}\le U<2^{2740},\qquad
 V_{(q+1)/4}(221)\equiv0\pmod q,
$$
where $V_0(t)=2$, $V_1(t)=t$, $V_{j+2}(t)=tV_{j+1}(t)-V_j(t)$. The script verifies the residue by reading the exponent in binary, keeping a consecutive pair of values and using
$$
 V_{2j}=V_j^2-2,\qquad V_{2j+1}=V_jV_{j+1}-t.
$$
These identities follow by writing $V_j=x^j+x^{-j}$ when $x+x^{-1}=t$.

Here is a proof of primality from that single residue. Let $p$ be any prime divisor of $q$, so $p$ is odd. Take a root $x$ of $X^2-221X+1$ in $\mathbb F_{p^2}$. It is nonzero and its inverse is the other root, possibly equal. Frobenius fixes $x$ or exchanges the two roots. Hence the order of $x$ divides $p-1$ or $p+1$. The certified congruence implies
$$
 x^{(q+1)/4}+x^{-(q+1)/4}=0,\qquad
 x^{(q+1)/2}=-1.
$$
Thus the order divides $q+1$ and fails to divide $(q+1)/2$. Since $U$ is odd, the order is a multiple of $2^e$. It follows that $p\ge2^e-1>\sqrt q$. A composite integer $q>1$ would have a prime divisor at most $\sqrt q$, proving primality.

## Producing the inputs

Independently choose one $r_u\in R_u$ for each $u\in S$. Let
$$
 D=\prod_{u\in S}(2^{r_u}u+1),\qquad b=\sum_{u\in S}r_u.
$$
All the primes in $D$ are distinct, since subtracting one and removing all powers of two recovers the odd $u$. Consequently $\varphi(D)=2^bU$ and $541\le b\le2539$. For any $0\le j\le J_b=\lfloor(3081-b)/2\rfloor$ set
$$
 k=2^j,\qquad s=3081-b-\max(2j-1,0),\qquad m=2^sD,\qquad n=k^2+m.
$$
Then $s\ge1$. Since $D$ is odd,
$$
 \varphi(k^2)\varphi(m)
 =2^{\max(2j-1,0)}2^{s-1+b}U=2^{3080}U=q+1.
$$
If $b$ is odd, the final choice $j=J_b$ gives $s=1$. Include a further input at this $j$ by replacing $m=2D$ by $m=D$. This preserves $\varphi(m)$.

## Recovering the parameters

Put $W=q+1$. The factor
$$
 R=\frac{D}{2^b U}
  =\prod_{u\in S}\left(1+\frac1{2^{r_u}u}\right)
$$
is largest at the componentwise minimum of the exponents. The script checks $2\prod_{u\in S}(2^{\min R_u}u+1)<7\cdot 2^{541}U$, hence $1<R<7/2$.

The $j=0$ inputs are odd and exceed $2W$ since $m=2WR$. For $1\le j\le J_b$ with $s\ge1$ the inputs are even. They satisfy
$$
  n=4^j+W4^{1-j}R,\qquad W<n4^{j-1}<4W.
$$
Indeed $j\le1270$ and $4\cdot 4^{2j-1}<W$ since $W>2^{5819}$. These intervals for $n$ are disjoint across $j$. The further inputs with $m=D$ are odd. They satisfy
$$
 W<2n4^{j-1}<4W
$$
by the same comparison and therefore are below $2W$. Their intervals are again disjoint across $j$. In all cases $n>W/(2\cdot4^{1269})>2^{3280}$.

The input therefore determines its type and $j$, hence $m=n-4^j$. The prime factors of the odd part $D$ recover all the choices by taking the odd part and valuation of each prime minus one. This proves distinctness. In particular, writing $B=3^{166}4^{79}5^{40}6^{15}$,

* $B>2^{552}$ odd inputs have $k=1$.
* Every choice of exponents allows all $0\le j\le271$, giving $272B>2^{560}$ inputs above $2^{5279}$ with $s\ge1$.
* Restricting to $0\le j\le135$ gives $136B>2^{559}$ inputs above $2^{5551}$. Here $s>2j$, so $j=v_2(n)/2$ also proves distinctness in this range.

For the complete count with $1\le r\le10$, let $c_b$ be the coefficient of $x^b$ in $\prod_{u\in S}\sum_{r\in R_u}x^r$. The script multiplies these polynomials using integer arithmetic and verifies
$$
 \sum_b c_b\big(1+J_b+{\bf1}_{b\ \mathrm{odd}}\big)>2^{562}.
$$
It prints the count in full in [the replay](exact.log).

The function <code>instance(rows, index, j)</code> in the script decodes any index between zero and $B-1$. It returns the full triple $(k,m,n)$ from its mixed-radix digits without listing the family. The extra inputs use <code>halve=True</code> when allowed. The distinctness proof and totient identities apply to the entire range. The table, modular trace, coefficient count and numerical bounds require only finite computation.

## Extending the exponent range

Keep the same 300 values $u\in S$, hence the same $U,W,q$. Extend the exponent choices in each row to
$$
 R'_u=\{1\le r\le30\mid 2^r u+1\text{ is prime}\}.
$$
The [extended verification](extended.py) first replays the basic checks, then uses the sieve of Eratosthenes to list the primes up to $\lfloor\sqrt{1971\cdot2^{30}+1}\rfloor$. Trial division by these primes suffices for every new entry. There are 1921 choices summed over the 300 rows.

Keep only tuples with $b\le3080$ and use $0\le j\le\min(271,J_b)$ with $s\ge1$. In particular there is no halving step in this subfamily. All the formulas for $m,n$ and the prime output still apply. The minimum exponent in each row is unchanged, so $1<R<7/2$ holds as before. The same intervals for $j\ge1$ and parity for $j=0$ prove distinctness, and
$$
 n>W4^{-270}>2^{5819-540}=2^{5279}.
$$

Let $c'_b$ be the coefficient of $x^b$ in $\prod_{u\in S}\sum_{r\in R'_u}x^r$. The script starts with coefficient 1 at degree 0, multiplying one row at a time and discarding degrees above 3080. Since all exponents are positive, discarded terms cannot affect the final coefficients through degree 3080. The [extended replay](extended.log) verifies the two counts
$$
 \sum_{b=0}^{3080}c'_b>2^{779},\qquad
 \sum_{b=0}^{3080}c'_b(1+\min(271,J_b))>2^{784}.
$$
The first count is for $k=1$ and the second for the full indicated subfamily. The extended replay also prints the count with all $j\le J_b$ and the additional halved case for odd $b$. Those additional cases are unnecessary for the displayed bounds.
