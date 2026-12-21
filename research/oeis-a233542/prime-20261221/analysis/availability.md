# A power saving for the large-prime restriction on the remainder

Here $X=M^2$ and $X<n\le2X$. This result complements the [fixed-input divisor estimates](pt.md) by supplying many indices on a family where those estimates were conditional on the size of the family. Its exceptional set is smaller than $X$ by a fixed power. The conclusion about output factorization is weaker than in [the prime-pair argument](sharp.md).

Put
$$
 \mathcal K=\{.48M\le k=pt\le .50M:
   M^{.225}\le t\le M^{.24},\ p\text{ prime},\ p\equiv5\bmod12\},
 \qquad \mathcal R=\{M^{1.28}<r\le M^{1.30}: r\text{ prime}\}.
$$
Let $N=\lfloor\sqrt{n-1}\rfloor$. Then $N/3\le k\le2N/3$ and $p>N^{3/4}$ for large $M$. We have
$$
 |\mathcal K|\sim \frac{.02}{4}\log(.775/.76) M,\qquad
 \sum_{r\in\mathcal R}\frac1r\sim\log(1.30/1.28)>0 .
$$
The first formula follows by summing the prime number theorem modulo 12 over $t$, equivalently by integrating $dt/(t\log(M/t))$ between the two endpoints. The prime is unique. The second is Mertens' theorem.

**Theorem.** Outside $O(X^{.95})$ inputs, $\gg M$ indices in $\mathcal K$ satisfy $r\mid n-k^2$ for some $r\in\mathcal R$. For each such input, after further deletions there remain $\gg M$ indices with no proper power outputs, $P^-(F)>(\log\log N)^{1+c}$ and $\Omega(F)\ll\log\log N$ for some absolute $c>0$. On the retained subfamily one may also impose $F\gg N^4$, the absence of all R3 shifts $0\le h<\lfloor\log_2\lfloor\log_2 n\rfloor\rfloor$, and the short signed estimates in Section 6 of the fixed-input note.

## Proof of abundance

Write $e(x)=\exp(2\pi i x)$. For $1\le j\le2X$ put
$$
 b_j=\sum_{r\in\mathcal R}({\bf1}_{r\mid j}-1/r),\qquad
 B(\theta)=\sum_j b_j e(\theta j),\qquad
 K(\theta)=\sum_{k\in\mathcal K} e(\theta k^2).
$$
Set $b_j=0$ elsewhere. At most one prime of $\mathcal R$ divides such a $j$, so $b_j=O(1)$. The count in the theorem differs from $|\mathcal K|\sum_{r\in\mathcal R}1/r$ by the coefficient at $n$ of $BK$.

Take major arcs $q\le M^{.22}$, $|q\theta-a|\le M^{-2+.22}$ for reduced $a/q$. Their measure is $O(M^{-2+.44})$. On them
$$
 B(\theta)\ll M^{1.30+.22}.
$$
Indeed when $q>1$ every $r$ is coprime to $q$ and $\|r\theta\|\ge1/(2q)$ since $rM^{-2+.22}=o(1)$. Both the sums on multiples and the full geometric sum are $O(q)$. At $q=1$, for each $r$ the unsmoothed discrepancy through any endpoint is at most one, so partial summation costs $O(1+X\|\theta\|)$. With the trivial bound for $K$, these arcs contribute $O(M^{3.48})$ to the integral of $|BK|^2$.

On the complement, approximate $\theta$ by a reduced fraction to denominator $s\le\lceil M^{2-.22}\rceil$ by Dirichlet with this parameter. Then $s>M^{.22}$. Apply the bilinear estimate (2) of [the distribution proof](bv.md) with $d=1$ to dyadic boxes for $t,p$ and the bounded prime progression indicator as a coefficient. The longer and shorter variables both exceed $M^{.225}$ up to constants. Consequently
$$
 \sup_{\rm minor}|K|^4\ll M^{4-.22+o(1)}.
$$
By Parseval $\int|B|^2\ll X$, so $\int|BK|^2\ll M^{3.89+o(1)}$. Only $O(M^{1.89+o(1)})=O(X^{.95})$ inputs can have discrepancy exceeding half the main term. This proves the first assertion.

## Applying the divisor estimates

For $N$ in the indicated range we have $r>N^{2-.73}$. Use $\beta=.75,\eta=.73,\gamma=.01$ in the first family of [the fixed-input note](pt.md). The upper estimate for every divisor persists on any subset and gives both least-factor and total-factor bounds by its Section 5 once the mass lower bound is available. The primorial condition on $\varphi(t)$ drops $o(M)$ candidates by the same proof, summing over our dyadic intervals. Remove the possible powers using [the uniform cover](powers.md), and use the same reciprocal-prime sum argument as in Section 6 to ensure $F\gg N^4$. We can make all fixed-proportion losses together smaller than half the available lower bound by choosing $c$ small, the implied multiplicity bound large and the output lower constant small. Finally the [explicit shifted-square estimate](explicit.md) at the largest level removes $o(M)$ indices with a nontrivial factorization. Because $F\gg N^4$, a square $F+h^2=u^2$ in the allowed range would automatically have $u\ge h+2$ for large $N$. Thus every such shift is excluded. Apply Section 6 to this subset of size $\gg M$.

For square inputs $n$ the large-$r$ requirement here is impossible by difference of squares. The separate two-factor construction for squares in the fixed-input note is needed, and allows the same shift deletion. Neither calculation proves the long signed lower bound.
