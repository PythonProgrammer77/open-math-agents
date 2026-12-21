# Singular series for a prime and a squared prime in prescribed progressions

Let $X<n\le2X$, $t\in\{1,2,3,6\}$, and require
$$
 n\not\equiv t^2\bmod 2,\qquad n\not\equiv t^2\bmod 3 .
 \tag{1}
$$
Every $n$ allows such a $t$. One valid choice includes the factor 2 exactly when $n$ is odd, and the factor 3 exactly when $n\not\equiv0\bmod3$. We consider $n=t^2p^2+r$ with $p,r$ prime. Neither prime is initially restricted to a fixed progression. For $d\ge1$, we may impose unit classes $p\equiv c\bmod d$ and $r\equiv b\bmod d$ satisfying $n\equiv t^2c^2+b\bmod d$.

For each prime $\ell$ put
$$
 \lambda_\ell(n)=\#\{u\bmod\ell\mid \ell\nmid u,\quad t^2u^2\equiv n\bmod\ell\},
 \qquad
 \sigma_\ell(n)=\frac{1-\lambda_\ell(n)/(\ell-1)}{1-1/\ell},
 \qquad h_\ell(n)=\sigma_\ell(n)-1.
$$
Extend $h$ multiplicatively in its subscript on squarefree integers, with $h_1=1$ and $h_q=0$ if $q$ is not squarefree. Under (1) we have $\sigma_2=2$, $\sigma_3=3/2$. For $\ell\ge5$ the values are independent of the choice of $t$ since $\ell\nmid t$. Thus we can view $h_2,h_3$ as constants in all estimates over $n$ by using an admissible $t$ at every input. Define
$$
 \mathfrak S_d(n)=\prod_{\ell\nmid d}\sigma_\ell(n),\qquad
 P_d(n,Y)=\prod_{\ell\le Y,\ \ell\nmid d}\sigma_\ell(n),\qquad
 T_d(n,Y)=\sum_{\substack{q\le Y\\(q,d)=1}}h_q(n).
$$
The infinite product is in order of increasing primes. The series considered here omits the separate progression-density factor arising from the prescribed classes modulo $d$.

## Results

Write $\|f\|_2^2=X^{-1}\sum_{X<n\le2X}|f(n)|^2$. Fix $C\ge0$, $R>0$ and $Y=(\log X)^B$ with fixed $B\ge10$. Uniformly in all $n,d$ satisfying the conventions above,
$$
 \frac{1}{\log Y}\ll P_d(n,Y)\ll\log Y .
 \tag{2}
$$
For $D\le X^R$ we have
$$
 \left\|\max_{d\le D}|\mathfrak S_d-P_d(\cdot,Y)|\right\|_2
 \ll_{B,R}(\log X)^3Y^{-1/2}
 \tag{3}
$$
and, writing $C_0=\lceil C\rceil$,
$$
 \left\|\sum_{d\le D}\frac{\tau(d)^C}{d}
              |\mathfrak S_d-T_d(\cdot,Y)|\right\|_2
 \ll_{B,R,C}(\log X)^{2^{C_0}+4} Y^{-1/8}.
 \tag{4}
$$
The implied constants may be ineffective. In particular, given any fixed $A>0$, choose $B$ sufficiently large depending on $A,C$. Outside $O_{A,C,R}(X/\log^A X)$ inputs we have simultaneously
$$
 \mathfrak S_d(n)\gg 1/\log Y \quad(d\le D),\qquad
 \sum_{d\le D}\frac{\tau(d)^C}{d}
             |\mathfrak S_d(n)-T_d(n,Y)|\le(\log X)^{-A}.
 \tag{5}
$$
This follows by Chebyshev's inequality with the bound $(\log X)^{-A-1}$ as the threshold for both norms, after taking $B$ so both right sides in (3)–(4) are at most $O((\log X)^{-2A-3})$. The same conclusion holds with $P_d$ in place of $\mathfrak S_d$ in the discrepancy by (3) and the divisor-weight sum below. In particular $T_1\gg1/\log Y$ there. The weighted statement (4) does not give a uniform lower bound on every individual denominator truncation $T_d$. No assertion is made here that the actual prime count tracks the singular series.

### The coefficient for the divided frequency

Write $e(x)=\exp(2\pi i x)$. The circle frequency dual to $(n-t^2c^2-b)/d$ uses the two phases $(t^2p^2-t^2c^2)/d$ and $(r-b)/d$. At a reduced rational $a/q$ the local prime means come from units modulo $dq$ in the prescribed classes. If $(q,d)>1$, the normalized linear mean in $r$ is zero. Indeed, write $r=b+dv$ and let $\ell\mid(q,d)$ be prime. Membership in the units modulo $dq$ is invariant under $v\mapsto v+q/\ell$ modulo $q$, whereas the phase is multiplied by $e(a/\ell)\ne1$. If $(q,d)=1$, reduction from the prescribed unit classes to units modulo $q$ gives the uniform distribution. The shifts by $c^2,b$ cancel those in the phase of the target, leaving the unit means with frequency $a\bar d/q$, where $\bar d$ denotes the inverse of $d$ modulo $q$.

The linear mean equals $\mu(q)/\varphi(q)$ for reduced frequency, by the Ramanujan sum or inclusion-exclusion. Multiplication by $\bar d$ permutes reduced frequencies. Summing over $a$ gives
$$
 \frac{\mu(q)}{\varphi(q)^2}
 \sum_{a\bmod q}^{*}\sum_{u\bmod q}^{*}
          e\left(\frac{a(t^2u^2-n)}q\right).
$$
Here a star indicates a sum over units. The expression is multiplicative by the Chinese remainder theorem, and vanishes unless $q$ is squarefree. At a prime $\ell$ it equals $((\ell-1)-\ell\lambda_\ell(n))/(\ell-1)^2=h_\ell(n)$. This proves the stated $T_d$ normalization.

## Local comparison and the infinite product

For $\ell\ge5$, $\lambda_\ell=0$ when $\ell\mid n$ and otherwise $\lambda_\ell=1+(\frac n\ell)$. Consequently $\sigma_\ell$ equals $\ell/(\ell-1)$ or $\ell(\ell-3)/(\ell-1)^2$. We have
$$
 |h_\ell|\le 2/\ell,\qquad
 \frac1\ell\sum_{n\bmod\ell}h_\ell(n)=0,\qquad
 \min(1,\sigma_\ell)\ge (1-1/\ell)(1-O(1/\ell^2)).
$$
The mean assertion follows by summing the root counts over $n$ and obtaining $\ell-1$. Both bounds in (2) now follow by [Mertens' estimates](https://en.wikipedia.org/wiki/Mertens%27_theorems), retaining the finitely many small factors separately.

Let $\chi_n(j)=(\frac n j)$, the Jacobi symbol for $(j,6)=1$, extended as zero otherwise. Quadratic reciprocity makes this a real Dirichlet character modulo $24n$. It is nonprincipal for nonsquare $n$. Indeed an odd prime occurring to odd exponent in $n$ permits a unit chosen to be a nonresidue there, a residue at the other odd prime factors, and $1\bmod 8$. If the only odd exponent belongs to 2, use $5\bmod8$ and quadratic residues at all odd primes. These choices extend to units modulo $24n$.

For nonsquares the usual prime-ordered Euler product for $1/L(1,\chi_n)$ follows for each fixed $n$ by the prime number theorem in fixed progressions and partial summation. For example use [Siegel–Walfisz, Exercise 64](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/) once the argument of the prime sum is sufficiently large in terms of the fixed modulus. Thus if
$$
 E_n=\prod_{\ell\ge5}\frac{\sigma_\ell(n)}{1-\chi_n(\ell)/\ell},
 \qquad E_n(Y)=\prod_{5\le\ell\le Y}
                     \frac{\sigma_\ell(n)}{1-\chi_n(\ell)/\ell},
$$
then $\mathfrak S_1(n)=3E_n/L(1,\chi_n)$. At primes not dividing $n$ the local ratios are $1+O(1/\ell^2)$, and at primes dividing $n$ they equal $\ell/(\ell-1)$. Therefore
$$
 E_n,E_n(Y)\ll\log\log X,\qquad
 E_n/E_n(Y)=1+O(\log X/Y).
 \tag{6}
$$
Here $n/\varphi(n)\ll\log\log X$ follows by splitting at $\log X$. When $n$ is a square the product defining $\mathfrak S_1$ converges to zero by Mertens' theorem. Removing finitely many factors preserves that zero. This is consistent with the factorization $n-t^2p^2=(\sqrt n-tp)(\sqrt n+tp)$.

## Approximating the reciprocal $L$-value

We supply mean-square details to handle the length of the character modulus and the square inputs. For complex coefficients $|a_j|\le H$ supported on $U<j\le N\le X$, with $U\ge1$, we have
$$
 \left\|\sum_{U<j\le N} a_j\frac{\chi_n(j)}j\right\|_2^2
 \ll H^2\left(\frac{\log(2U)}U+\frac{N\log(2N)}X\right).
 \tag{7}
$$
Indeed omit nonunits at 6. After squaring, the inner character in $n$ is $(\frac{n}{ij})$. It is nonprincipal modulo $ij$ unless $ij$ is square. In the nonsquare case the [Pólya–Vinogradov inequality, Theorem 17.1](https://www2.math.uu.se/~ast10761/analtalt08/www_notes.pdf#page=242) bounds the sum over the interval by $O(\sqrt{ij}\log(2ij))$, also for imprimitive characters. This gives the second term. When $ij$ is a square write $i=sv^2$, $j=sw^2$ with $s$ squarefree. The reciprocal mass is at most
$$
 \sum_{s\ge1}s^{-2}
     \left(\sum_{v>\sqrt{U/s}} v^{-2}\right)^2
 \ll \sum_{s\le U}\frac1{sU}+\sum_{s>U}\frac1{s^2}.
$$
This proves (7).

For nonsquares write $L_n=L(1,\chi_n)$. Take $N_1=\lfloor X^{3/4}\rfloor$, $N_2=\lfloor X^{1/10}\rfloor$, $V_n=\sum_{j\le N_2}\mu(j)\chi_n(j)/j$. Pólya–Vinogradov in the $j$ coordinate gives
$$
 L_n=\sum_{j\le N_1}\frac{\chi_n(j)}j+O(X^{-1/4}\log X)
$$
by partial summation. On multiplying by $V_n$ the convolution coefficients vanish through $N_2$ except at 1, and are bounded by $\tau(j)\le X^{o(1)}$ through $N_1N_2\le X^{0.85}$. Applying (7) with $U=N_2$ and using $|V_n|\ll\log X$ gives
$$
 \|{\bf1}_{n\ {\rm nonsquare}}(L_n V_n-1)\|_2^2
       \ll X^{-1/10+o(1)}.
$$
By [the ineffective all-character form of Siegel's theorem after Theorem 62](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/), $L_n^{-1}\ll_\epsilon X^\epsilon$ for each fixed $\epsilon>0$. The imprimitive primes change the inverse by at most $24n/\varphi(24n)\ll\log\log X$, absorbed by using a smaller exponent. Hence
$$
 \|{\bf1}_{n\ {\rm nonsquare}}(L_n^{-1}-V_n)\|_2\ll X^{-1/30}.
 \tag{8}
$$
A norm restricted to nonsquares sets the summand to zero on squares.

Put $V_n(Y)=\prod_{\ell\le Y}(1-\chi_n(\ell)/\ell)$. In its squarefree expansion the terms with $j>N_2$ have absolute sum at most
$$
 N_2^{-1/\log Y}\prod_{\ell\le Y}(1+\ell^{-1+1/\log Y})
 \ll \exp(-\log N_2/\log Y)(\log Y)^{O(1)}.
$$
This is smaller than any negative power of $\log X$. Through $N_2$ the difference with $V_n$ is supported on $j>Y$ with coefficients bounded by one. Thus (7)–(8) give
$$
 \|{\bf1}_{n\ {\rm nonsquare}}(L_n^{-1}-V_n(Y))\|_2
 \ll_B (\log(2Y)/Y)^{1/2}.
$$
Using (6), $|V_n(Y)|\ll\log Y$, and the contribution $O(X^{-1/4}\log Y)$ in the norm from squares, we obtain
$$
 \|\mathfrak S_1-P_1(\cdot,Y)\|_2\ll_B(\log X)^2 Y^{-1/2}.
 \tag{9}
$$

To remove the primes dividing $d\le X^R$, the common finite product of removed inverse factors through $Y$ is bounded by $O(\log Y)$ by the same argument as (2). The removed factors above $Y$ have product $1+O_R(\log X/Y)$ uniformly, since $d$ has $O_R(\log X)$ distinct prime divisors. Using (2) and (9) proves (3), with the maximum inside the norm.

## From prime cutoffs to the denominator cutoff

First remove 2 and 3 from all sums. Let $f(q)=h_q(n){\bf1}_{(q,6)=1}$ and $F(U)=\sum_{q\le U}f(q)$. Write $F_\infty=\mathfrak S_1(n)/3$ for the prime-ordered product over $\ell\ge5$. For $(\log X)^2\le U\le(\log X)^B$,
$$
 \|F(U)-F_\infty\|_2\ll_B (\log X)^2 U^{-1/4}.
 \tag{10}
$$
Indeed expand the finite product through $U$ at primes $\ge5$. The extra terms compared with $F(U)$ are squarefree $q>U$ supported on those primes. The part $q>X^{1/10}$ is negligible as above by Rankin's bound, now with factors $1+2\ell^{-1+1/\log U}$. For $U<q\le X^{1/10}$ one has $|f(q)|\le2^{\omega(q)}/q$. In the squared norm, distinct $q,s$ give zero average over a period $[q,s]$ by the mean-zero local factors and the Chinese remainder theorem. The incomplete periods in all pairs contribute at most
$$
 \ll X^{-1}\sum_{q,s\le X^{1/10}}2^{\omega(q)+\omega(s)}
 \ll X^{-4/5+o(1)}.
$$
The diagonal is at most $\sum_{q>U}4^{\omega(q)}/q^2\ll U^{-1/2}$ by convergence of $\prod_\ell(1+4/\ell^{3/2})$ on squarefree terms. Applying (9) with $U$ in place of $Y$ proves (10). The proof of (9) is uniform on this interval of $U$, since the tail in the Rankin estimate is largest at the upper endpoint. Also $\|F_\infty\|_2\ll_B\log Y$ by (9) and (2), and $|F(U)|\ll(\log(2Y))^2$ for $0\le U\le Y$ by absolute values in the finite product.

For each $d$ use the coefficients $b_{d,n}(j)$ supported on integers with all primes dividing $d$ and at least 5. They are multiplicative, with $b_{d,n}(\ell^a)=(-h_\ell(n))^a$ at those primes. Then
$$
 f(q){\bf1}_{(q,d)=1}=(f*b_{d,n})(q).
$$
The geometric series for $b_{d,n}$ is absolutely convergent. Set $B(j)=\prod_{\ell^a\parallel j}(2/\ell)^a$ on $(j,6)=1$, zero otherwise. Then $|b_{d,n}(j)|\le B(j){\bf1}_{\operatorname{rad}(j)\mid d}$. Define $G_d=\sum_{e\mid6,\,(e,d)=1}h_e(n)$, bounded by 3. We have exactly
$$
 \begin{aligned}
 T_d(n,Y)&=\sum_{\substack{e\mid6\\(e,d)=1}}h_e(n)
             \sum_{j\ge1} b_{d,n}(j) F(Y/(ej)),\\
 \mathfrak S_d(n)&=G_d\sum_{j\ge1} b_{d,n}(j) F_\infty .
 \end{aligned}
$$
The second identity follows directly from removing finite factors of the prime product.

For each $j$ the total weight of eligible $d$ satisfies
$$
 \sum_{\substack{d\le X^R\\\operatorname{rad}(j)\mid d}}\frac{\tau(d)^C}d
 \ll_{R,C}(\log X)^{2^{C_0}}
     \frac{\tau(\operatorname{rad}(j))^{C_0}}{\operatorname{rad}(j)} .
$$
Use $\tau(uv)\le\tau(u)\tau(v)$ followed by the Euler product with local factor $1+2^{C_0}/\ell+O_C(1/\ell^2)$ and Mertens' theorem. Further,
$$
 \sum_{j\ge1} j^{1/4} B(j)
   \frac{\tau(\operatorname{rad}(j))^{C_0}}{\operatorname{rad}(j)}
 <\infty ,
$$
since its product at $\ell\ge5$ has nonconstant part
$(2^{C_0}/\ell)\sum_{a\ge1}(2/\ell^{3/4})^a=O_C(\ell^{-7/4})$.

Apply the triangle inequality in the norm after summing over $d$ with these weights. For $j\le\sqrt Y$ and $e\mid6$, (10) bounds $\|F(Y/(ej))-F_\infty\|_2$ by $O_B((\log X)^2Y^{-1/8})$. For larger $j$ use $O_B((\log(2Y))^2)$ and save $Y^{-1/8}$ from the last absolutely convergent sum. This proves (4).

The normalizations here concern the progression main terms. The replacement of the two prime sums by those main terms, the minor arcs, and the passage from almost all inputs to every input are independent questions.
