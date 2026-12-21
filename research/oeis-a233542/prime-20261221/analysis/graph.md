# Sixth moments for the $k=pt$ family

Use $X<n\le 2X$, $M=\sqrt X$, $L=\log\log M$ and
$$
 m_k=n-k^2,\quad W_k=k\varphi(k)\varphi(m_k),\quad F_k=W_k-1.
$$
Take a fixed $2/3<\beta<1$, and indices in
$$
 \mathcal K=\{M/4\le k\le M/2\mid k=pt,\ p>M^\beta,\
                 p\equiv 5\bmod 12,\ p\text{ prime}\}.
$$
The large prime $p=p_k$ is unique, $p\nmid t$, $t\le M^{1-\beta}$ and
$$
 W_k=p(p-1)t\varphi(t)\varphi(n-p^2t^2).
$$
In particular $\beta=3/4$ is allowed. The same estimates hold if the prime condition is relaxed to $p\equiv2\bmod3$. This restriction to the central interval is deliberate. A prime here suffices for the original problem, and no index is near an endpoint with tiny $m_k$.

## Actual weights and an arithmetic center

The prime number theorem for a fixed progression gives
$$
 |\mathcal K|=(1+o(1))\frac{M}{16}\log(1/\beta)
$$
for the modulus 12 family, with $16$ replaced by $8$ for modulus 3. Indeed for $t\le M^{1-\beta}/4$ the interval for $p$ has endpoints $M/(4t),M/(2t)$, so its count is $(1+o(1))M/(16t\log(M/t))$, uniformly. Sum by integration. The remaining possible $t\le M^{1-\beta}/2$ contribute $O_\beta(M/\log M)$. More generally $M^a\le t\le M^b$ for fixed $0<a<b<1-\beta$ gives the same formula with $\log((1-a)/(1-b))$ replacing $\log(1/\beta)$. The [Siegel–Walfisz theorem](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/) more than suffices for these uses.

Use the weights
$$
 a_k=(\log F_k){\bf1}_{F_k\ {\rm prime}},\qquad
 b_k=\prod_{\substack{r\le M^2\\r\mid W_k}}(1-1/r)^{-1}
       \prod_{\substack{r\le M^2\\r\nmid W_k}}
              \left(1-\frac1{(r-1)^2}\right).
$$
All primes in products are denoted by $r$. For these indices $M^4\gg F_k\gg M^4/L^2$, since $H(v)=v/\varphi(v)\ll L$ for $v\le M^{O(1)}$ by splitting the product at $\log M$. In fact $F_k<M^4/2$ and $W_k$ is even, so for large $X$ the exact indicator is
$$
 {\bf1}_{F_k\ {\rm prime}}={\bf1}_{(W_k-1,\,\prod_{r\le M^2}r)=1}.
$$
Truncating the product (2) of [the fixed-input estimate](local.md) at $M^2$ costs $O(L/M^2)$, since $W_k$ has boundedly many prime factors above $M^2$ and $\sum_{r>M^2}r^{-2}\ll M^{-2}$. Thus uniformly in $n$
$$
 B(n)=\sum_{k\in\mathcal K}b_k
    =|\mathcal K|\big(e^\gamma\log L+O_\beta(\log\log L)\big),
 \quad 0<b_k\ll L.
 \tag{1}
$$
Use the exceptional count in that estimate with $D=3$. The formula still holds for the specified shorter $t$ range, or on removing $O(M^{1-c})$ indices per $n$ for any constant $c>0$, with the corresponding cardinality. We use **the actual arithmetic products** $b_k$ for centering. The coarse asymptotic in (1) is much too imprecise for replacing their sum in a centered sixth moment.

Write $A(n)=\sum a_k$. The following argument gives sufficient conditions for $A(n)>0$ for all sufficiently large $n$. It leaves a signed condition on arithmetically distinct indices unresolved.

## Proper powers if using von Mangoldt weights

For $\beta=3/4$ one may take $M^{1/6}\le t\le M^{1/5}$. In this family there is a set of at most $M^{19/30+o(1)}$ potentially bad indices, independent of $n$, outside which $a_k=\Lambda(F_k)$. This gives a negligible sixth moment for the difference, since
$$
 \sum_n \left|\sum_k(\Lambda(F_k)-a_k)\right|^6
 \le M^{2+6(19/30)+o(1)}=o(M^6/\log^D M)
$$
for every fixed $D>0$. Here and below a sum over $n$ is over the specified interval.

Indeed $4\mid W_k$ excludes even exponents. If $F_k=u^3$, the cube map modulo $p$ is bijective by $p\equiv2\bmod3$. Thus $u+1=hp$ with $h\ll M^{4/3-\beta}$. Since $p-1\mid u^3+1$ and $u\equiv h-1\bmod p-1$, we have
$$
 p-1\mid h(h^2-3h+3).
$$
The right side is positive. Each $h$ allows $M^{o(1)}$ choices for $p$, and then for $t$ since $t\mid u^3+1$. This cube bound $M^{4/3-\beta+o(1)}$ works for all $\beta>2/3$.

If $F_k=u^5$, then $t\varphi(t)\mid u^5+1$. There are at most $5^{\omega(t\varphi(t))}$ roots modulo $t\varphi(t)$, by cyclicity of units for odd prime powers and bijectivity at powers of 2. For each $u$, the condition $p\mid u^5+1$ gives at most $M^{o(1)}$ choices of $p$. Thus the number of possible indices in the chosen $t$ range is bounded by
$$
 M^{o(1)}\sum_{M^{1/6}\le t\le M^{1/5}}
     \left(\frac{M^{4/5}}{t\varphi(t)}+1\right)
 \ll M^{19/30+o(1)}.
$$
For exponents $j\ge7$, there are $O(M^{4/7}\log M)$ pairs $(u,j)$ with $2\le u$ and $u^j\le M^4$, and $k\mid u^j+1$. All divisor bounds here follow from $\tau(v)=M^{o(1)}$ for $v\le M^{O(1)}$.

For the longer range of $t$ and any fixed $\beta>2/3$, one can instead retain just $p\equiv 2\bmod5$ in addition to the prime condition above. This costs a fixed factor of four in the main count. Now fifth powers use the same argument as cubes with $h\ll M^{4/5-\beta}$ and $p-1\mid (h-1)^5+1$. Alternatively, the exact weights $a_k$ avoid any need to remove powers.

## A sixth-moment identity up to a controlled error

Here is an elementary bound that absorbs all correlations containing repeated large primes. It also handles several other arithmetic coincidences.

For each $n$ let $I_n\subseteq\mathcal K$. Put $e_k=a_k-b_k$ on $I_n$, $S_n=\sum_{I_n}e_k$. On $I_n$ specify a symmetric conflict relation containing equality, with at most $D_0$ conflicts per vertex including itself. Define
$$
 C_6(n)=\sum_{\substack{(k_1,\ldots,k_6)\in I_n^6\\
                 \text{no conflicting pair of slots}}}
                       \prod_{i=1}^6 e_{k_i}.
$$
Then
$$
 \left|S_n^6-C_6(n)\right|
   \le \tfrac12 |S_n|^6+C (M D_0)^3(\log M)^6
 \tag{2}
$$
with absolute $C$, assuming $1\le D_0\le M$.

To prove (2), expand the product of the 15 factors $1-{\bf1}_{\mathrm{conflict}}$ over the pairs of slots. Each nonempty edge set gives a graph on six labeled slots. Suppose $j$ slots are incident to edges and their induced graph has $c$ components. The isolated slots give **the signed factor $S_n^{6-j}$** by independent summation. In each component choose a spanning tree, its root in at most $M$ ways, and its other vertices in at most $D_0$ ways given their parents. Hence the absolute contribution is
$$
 \ll |S_n|^{6-j}(\log M)^j M^c D_0^{j-c}
 \le |S_n|^{6-j}\big(C'\log M\sqrt{M D_0}\big)^j
$$
up to an absolute factor, because $c\le j/2$. Young's inequality absorbs the term into $2^{-17}|S_n|^6+O((M D_0)^3(\log M)^6)$, also for $j=6$. Sum over the edge sets. Taking absolute values of every individual tuple before summing the isolated slots would lose the argument.

For conflicts given by $p_{k_i}=p_{k_j}$ alone one may take $D_0\le M^{1-\beta}$. Thus the integrated additive error is
$$
 O(M^{8-3\beta}(\log M)^6)=o((M/\log^C M)^6)
 \tag{3}
$$
for every fixed $C$, precisely because $\beta>2/3$. Equality of output values adds at most $M^{o(1)}$ neighbors, by $k\mid F_k+1$. If $D_0\le M^{1/3-c}$ for any fixed $c>0$ the same negligible-error conclusion holds.

### More shared factors that can be separated

The following optional further restrictions keep $|I_n|=|\mathcal K|-O(M^{1-c})$ uniformly, with some $c=c(\beta)>0$. Choose $\varepsilon>0$ sufficiently small that $4\varepsilon<\beta-2/3$.

1. Delete $k$ with $(k,n)>M^\varepsilon$. There are at most $\sum_{d\mid n,\ d>M^\varepsilon}M/d\le M^{1-\varepsilon+o(1)}$. In particular now $p_k\nmid n$.
2. Put an edge between distinct vertices whenever $p_i\mid m_jW_jF_j$ or the reverse relation holds. Here subscripts on $p$ denote the large prime of the corresponding index. These products are positive of polynomial size, so each $j$ has only $O_\beta(1)$ possible prime divisors above $M^\beta$. Each such prime labels at most $M^{1-\beta}$ indices. Consequently there are $O_\beta(M^{2-\beta})$ edges. Delete vertices of degree exceeding $M^{1/3-\varepsilon}$. Their number is $O_\beta(M^{5/3-\beta+\varepsilon})=O_\beta(M^{1-c})$. Keep the remaining edges as conflicts. This handles cross-divisibility by the other large prime, including the prime divisors of $\varphi(m_j)$.
3. Add conflicts when $(m_i,m_j)>M^{2/3+3\varepsilon}$. For fixed $i$ and such a divisor $d\mid m_i$, one needs $k_j^2\equiv k_i^2\bmod d$. The number of roots is at most $4^{\omega(d)}(k_i,d)$ by the local root argument used in (6) of [the fixed-input proof](local.md). Here $(k_i,d)\le(k_i,n)\le M^\varepsilon$. The number of neighbors is at most
$$
 M^{\varepsilon+o(1)}(M^{1/3-3\varepsilon}+1)
$$
after allowing $\tau(m_i)$ choices of $d$. If one initially requires $(k,n)=1$, the factor $M^\varepsilon$ is unnecessary.
4. Add conflicts when $(F_i,F_j)>M^{11/3+2\varepsilon}$ or $(W_i,W_j)>M^{11/3+2\varepsilon}$. A divisor of this size allows $O(M^{1/3-2\varepsilon})$ multiples in the range of the relevant positive quantities. Each value determines at most $M^{o(1)}$ possible indices by the divisor bound on $W_j$, and there are $M^{o(1)}$ divisors to consider.

Together with common $p$ and equality of outputs these give $D_0\le M^{1/3-c'}$ for some $c'>0$. A common small divisor, the inevitable common factors of $W_i$ and $W_j$, or moderate common divisors outside these tests can still matter. These bounds control sparse coincidences only. Trimming high-degree vertices changes a centered moment, so the subsequent criterion applies to the **retained** sum. Its nonnegative prime weights give a lower bound for the full prime count.

## A remaining signed estimate

Use either the family with just same-$p$ and equality conflicts or the trimmed family. Define $A_I(n)=\sum_{I_n}a_k$, $B_I(n)=\sum_{I_n}b_k$, $B_*=\inf_{X<n\le2X} B_I(n)\asymp_\beta M\log L$. By (2)–(3),
$$
 \sum_n |A_I(n)-B_I(n)|^6=o(B_*^6)
 \quad\Longleftrightarrow\quad
 \sum_n C_6(n)\le o(B_*^6).
 \tag{4}
$$
The right side means an upper bound by a nonnegative quantity of smaller order. Only a signed sum over ordered six-tuples with pairwise distinct large primes remains. For any fixed $0<\eta\le1$, the limsup bound $\limsup \sum_n C_6(n)/B_*^6<\eta^6/2$ would already imply $A_I(n)>(1-\eta)B_I(n)$ for every sufficiently large input. In particular $\eta=1$ suffices to force a prime. One can replace the coefficient $1/2$ in (2) by an arbitrarily small positive constant, changing its error constant. Thus a limsup strictly below $\eta^6$ also suffices. None of these signed estimates is proved here.

A weaker one-sided target is
$$
 \sum_n (B_I(n)-A_I(n))_+^6 < B_*^6.
$$
Here $v_+=\max(v,0)$. A single failure $A_I(n)=0$ precludes this strict inequality. The graph argument also works after multiplying (2) by any specified weight in $[0,1]$, for instance the indicator of $A_I<B_I$. Such a weight involves the actual prime sum and can itself be hard to estimate. More generally a bound $O(B_*^6 X^\theta)$ on the positive part gives at most $O(X^\theta)$ failures. An exceptional set of density zero, even of squares alone, does not imply a uniform result.

There is a quantitative centering issue in the two-sided target. Hölder's inequality implies it would force
$$
 \left|\sum_n (A_I(n)-B_I(n))\right|=o(X^{5/6} B_*).
$$
A relative bias of order $1/\log^D X$ in the mean for any fixed $D$ can swamp this tolerance. Thus (1) alone cannot justify selecting a center to the needed precision. In contrast, a lower-tail criterion can use any smaller explicit benchmark, for example $B_I(n)/2$, with its corresponding positive infimum.

## An exactly evaluable random model

Fix all $n,k,W_k$ as in the trimmed family, including all conflicts. For each pair $(n,p)$ draw a uniform unit $U_{n,p}$ modulo $P=\prod_{r\le M^2}r$ and an independent uniform real $V_{n,p}\in[0,1]$, independently across pairs. Write $E=\prod_{r\le M^2}(1-1/r)^{-1}$. By Mertens' theorem $E=(2e^\gamma+o(1))\log M<\log F_k=(4+o(1))\log M$ for sufficiently large $X$. Define
$$
 a_k^{\rm model}=(\log F_k)\,
       {\bf1}_{(W_k U_{n,p_k}-1,P)=1}
       {\bf1}_{V_{n,p_k}\le E/\log F_k}.
$$
The second indicator calibrates the survival probability for a uniform integer to $1/\log F_k$. Without it, the uniform residue model up to the square root would have a systematic constant error. The Chinese remainder theorem calculation in [the local estimate](local.md) gives $\mathbb E a_k^{\rm model}=b_k$ exactly. This model retains dependence throughout every common-$p$ class, with all forced divisors of every $W_k$ intact.

Every tuple in $C_6$ uses six distinct primes, so its centered product has expectation zero in this model. Equation (2) gives
$$
 \mathbb E\sum_n\left|\sum_{I_n}(a_k^{\rm model}-b_k)\right|^6
 \ll X(MD_0)^3\log^6 M=o(B_*^6).
$$
In particular the probability of any failure in the interval tends to zero. With a fixed gap between $\beta$ and $2/3$, these probabilities are summable along dyadic $X$. The same conclusion almost surely for all sufficiently large dyadic intervals follows from the first Borel–Cantelli lemma. This is a theorem about the stated random experiment. For the actual arithmetic values there are no independent random units or calibrating draws, and the calculation of the signed six-way products does not transfer.

The next [restricted arithmetic moment estimate](restricted.md) handles actual primality indicators on a subfamily by an upper sieve. It does not establish (4).
