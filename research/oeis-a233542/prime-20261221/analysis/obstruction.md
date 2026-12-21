# Actual composite survivors at the prime-pair sieve level

Let $X=M^2$, $X<n\le2X$. Choose $t\in\{1,2,3,6\}$ by taking $2\mid t$ precisely for odd $n$ and $3\mid t$ precisely for $3\nmid n$. Consider the actual prime pairs
$$
 p\in I_t=[M/(3t),M/(2t)],\qquad r=n-t^2p^2,\qquad
 F=G_n(p)=A p(p-1)(r-1)-1,\qquad A=t\varphi(t).
$$
Here $p,r$ are both prime. The indices $k=pt$ are valid for A233542. Write $P^-$ for the least prime divisor and $\Omega$ for the number of prime factors with multiplicity.

## Theorem

For each fixed residue of $n\bmod6$, there are $\gg X$ inputs in that residue with
$$
 \gg \frac{M}{(\log M)^3}
$$
distinct prime pairs satisfying
$$
 P^-(F)>D,\qquad F\text{ squarefree},\qquad 2\le\Omega(F)\le R .
 \tag{1}
$$
The following are two separate choices.

| $D$ | $R$ |
|---|---|
| $M^{0.332}$ | 11 |
| $M^{0.249}$ | 7 |

The proof is independent of a distribution theorem for the quartic at either level. It proves a limitation for **pointwise lower weights** for the indicator of primality. In fact on any input having even one of these composites the vector
$$
 (\mathbf1_{d\mid F})_{1\le d\le D}
$$
takes the same value there as on every prime output, since $F\gg M^4>D$ throughout the family. A function of this vector that is bounded above by the prime indicator at every candidate of the input must be nonpositive there, and therefore nonpositive on all its primes. It is nonpositive at all composites by hypothesis. Summing against any nonnegative weights gives no positive lower bound. This applies even if the function depends on $n$, provided it is common to the candidates at that input. It includes all divisor-sum minorants supported through $D$. The same conclusion holds even if the function may also use the indicator of squarefreeness, since the composites in (1) are squarefree.

The conclusion does not exclude methods using other information on the individual pairs, or estimates that are valid in aggregate without pointwise minorization. It gives no inputs on which prime outputs have been ruled out.

## Fixing one prime and varying the other

Fix $p\in I_t$ prime and put $B=A p(p-1)$. In the following auxiliary statement $r$ ranges over a subinterval of $[X/2,2X]$ of length $H\ge X/(\log X)^J$ for some fixed $J>0$. Impose $r\equiv b\bmod d_0$ where $1\le d_0\le(\log X)^J$ and
$$
 (b,d_0)=(B(b-1)-1,d_0)=1.
$$
There are
$$
 \gg_J \frac{H}{\varphi(d_0)(\log X)^2}
 \tag{2}
$$
primes $r$ for which $F=B(r-1)-1$ satisfies (1). Constants are uniform in these parameters for each of the two rows. On this auxiliary interval $F\ll M^4$, and in fact $F<M^4$ since $B\le t^2p^2\le M^2/4$. We prove (2) next.

Use a mandatory prime divisor $P$ of $F$, a sifting cutoff $z$, a distribution level $L_0$ and a weight cutoff $y$ as follows. All exponents in the table are powers of $M$.

| $D$ | interval for $P$ | $z=M^a$ | $L_0=M^\theta$ | $y=M^\xi$ |
|---|---|---|---|---|
| $M^{0.332}$ | $(M^{0.3325},M^{0.333})$ | $a=0.3321$ | $\theta=0.666$ | $\xi=0.335$ |
| $M^{0.249}$ | $(M^{0.25},M^{0.26})$ | $a=0.2491$ | $\theta=0.73$ | $\xi=0.73/1.01$ |

Write $l,u$ for the lower and upper exponents of $P$. In either row $P>z>D$, $y<L_0$, and $u+\theta\le0.999$. Exclude $P\mid B(B+1)d_0$. Only boundedly many primes in the indicated range are excluded since this integer is polynomially bounded. By [Mertens' theorem](https://en.wikipedia.org/wiki/Mertens%27_theorems),
$$
 \sum_{P}\frac1{P-1}=\log(u/l)+o(1)\gg1 .
 \tag{3}
$$
All sums over $P$ are over the remaining primes.

### Distribution and normalization

Use $g(\ell)=1/(\ell-1)$ at primes $\ell\nmid B(B+1)d_0$, and $g(\ell)=0$ at all others. In this proof these are local densities for the variable $r$ with $p$ fixed, so they differ from densities when $n$ is fixed. For each squarefree $v$ made of active primes, $v\mid F$ imposes $r\equiv1+B^{-1}\bmod v$, a single reduced class. Combining with $r\equiv b\bmod d_0$ gives one reduced class modulo $d_0v$. All inactive primes below $y$ are automatically avoided by $F$, by the condition at $d_0$ and because $r>y$.

Let $P_0=\varphi(d_0)^{-1}\int_{\text{interval}}ds/\log s$. Write $R_v$ for the difference between the corresponding count of $r$ and $P_0/\varphi(v)$. In all the applications $v\le M^{u+\theta}$ and
$$
 \sum_{v\le M^{u+\theta},\ v\ {\rm active\ squarefree}}|R_v|
 \ll_{N,J} X/(\log X)^N
 \tag{4}
$$
for every fixed $N$. This follows from [Bombieri–Vinogradov, Theorem 17](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/). The moduli $d_0v$ are distinct and $\le X^{0.4995}(\log X)^J$. Use subtraction and partial summation for the interval and unweighted primes. The prime number theorem with arbitrary logarithmic savings permits centering at the integral, and removing higher prime powers costs at most $O(X^{0.9995}(\log X)^{J+2})$ in the modulus sum. All endpoints are comparable to $X$.

Put $V(v)=\prod_{\ell<v}(1-g(\ell))$. Uniformly for $v$ between fixed positive powers of $M$,
$$
 V(v)=(1+o(1))\frac{e^{-\gamma}}{\log v}
 \prod_{\ell\mid B(B+1)d_0}(1-1/\ell)^{-1}
 \prod_{\ell\nmid B(B+1)d_0}\left(1-\frac1{(\ell-1)^2}\right).
 \tag{5}
$$
The last product is bounded away from zero since 2 is inactive. Factoring out the ordinary Mertens product proves the formula, as only $O(1)$ inactive prime divisors exceed $v$.

We use [the linear sieve, Theorem 2 and (10)–(11)](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/) at fixed parameters $s=\theta/a\in(2,3)$ and 3. To ensure its hypotheses $g(\ell)=1/\ell+O(1/\ell^2)$ and $g(\ell)\le1-c$ uniformly, supply the inactive primes with independent artificial exclusion events of probability $1/\ell$ by taking a finite product with Bernoulli spaces. This multiplies the actual sifted count and the main term by the same factor $\prod_{\ell\ {\rm inactive},\,\ell<v}(1-1/\ell)$. At a squarefree divisor with active part $d$ and marked part $e$ the new remainder is the original remainder for $d$ divided by $e$. Unsifted primes up to the level can also be marked, so the active primes in each error may be restricted to those below the cutoff. Dividing by the common product and summing the marked divisors costs $O((\log X)^2)$ by Mertens' theorem.

### The weighted inequality

For each $P$ start with the count of $r$ satisfying $P\mid F$ and $P^-(F)\ge z$. Write
$$
 C_P=\frac{P_0}{P-1} V(z)\,\frac{2e^\gamma}{s}.
$$
The lower sieve at level $L_0$ gives main term at least $(\log(s-1)-o(1))C_P$ with remainders $R_{Pd}$ for $d\le L_0$ supported below $z$. For $z\le\ell<y$, $\ell\ne P$, bound the subcount with $\ell\mid F$ from above at level $L_0/\ell$ using cutoff $v_\ell=(L_0/\ell)^{1/3}$. Since $s<3$, $v_\ell<z$, and $v_\ell$ exceeds a fixed power of $M$. At this cutoff the upper sieve parameter is 3, so (5) gives upper main term
$$
 (1+o(1)) C_P \frac{g(\ell)}{1-(\log\ell)/\log L_0}.
$$
The remainders are $R_{P\ell d}$ with $d\le L_0/\ell$ supported below $v_\ell$. All active moduli are squarefree and occur with bounded multiplicity in the sums over $P,\ell,d$, since $P,\ell$ are above $z$ while the other factors are below $z$. Formula (4) absorbs the summed remainders, including the logarithmic cost of the independent marks.

On the initial survivors use the weight
$$
 1-\lambda^{-1}\sum_{\substack{z\le\ell<y\\\ell\ne P,\ \ell\mid F}}
                  (1-\log\ell/\log y),
 \qquad \lambda=R-\frac{4-l}{\xi}.
 \tag{6}
$$
The total weighted lower bound divided by $\sum_P C_P$ is at least
$$
 \log(s-1)-\frac1\lambda
 \int_a^\xi \frac{1-v/\xi}{v(1-v/\theta)}\,dv-o(1).
 \tag{7}
$$
This uses $g(\ell)\le1/(\ell-1)$ and Mertens' theorem with fixed endpoints. In the first row $\lambda>0.052$ and $\log(s-1)>0.0053$. The integral divided by $\lambda$ is at most
$$
 \frac{(1-a/\xi)\log(\xi/a)}{\lambda(1-\xi/\theta)}<0.0031.
$$
In the second row $\lambda>1.81$, and since $\xi<\theta$ the integral is bounded by $\log(\theta/a)$. Here $\log(s-1)-\log(\theta/a)/\lambda>0.05$. Thus (7) is positive in both cases.

Discard every survivor with a repeated prime factor, following [the squarefree refinement](sharp.md). For fixed $B\asymp M^2$, the number of integers $r$ where $\ell^2\mid F$ for some $z\le\ell\le M^{3/2}$ is
$$
 \ll\sum_{z\le\ell\le M^{3/2}}(M^2/\ell^2+1)\ll M^2/z+M^{3/2}
$$
by counting one progression at each prime with $\ell\nmid B$. For larger primes write $F=j\ell^2$ with $j\le M$, so $j\ell^2\equiv-1\bmod B$. For each $j$ this gives at most $4^{\omega(B)}$ possible classes for $\ell$ modulo $B$, by counting square roots of units at each prime power. Since $\ell\le M^2$ and $\ell,j$ determine $r$, this costs $M^{1+o(1)}$ in total. Each $r$ occurs for only $O(1)$ choices of $P$ as $P>M^l$ and $F<M^4$, and the weight is at most one. The cost is negligible relative to $\sum C_P\gg_J H/(\varphi(d_0)\log^2 X)$.

Outside these exceptions the sum in (6) before division by $\lambda$ is at least $\Omega(F/P)-\log(F/P)/\log y$. Since $F/P<M^{4-l}$, the weight is nonpositive when $\Omega(F)>R$. It is always at most one. The remaining $F$ have a proper prime divisor $P$ since $F\gg M^4$. Each $r$ can occur for at most $O(1)$ choices of $P$ by size. This proves (2).

## From a first moment to a positive proportion

Fix a residue $n_0\bmod6$ and the corresponding $t$. Take $p\in I_t$ prime with $p\equiv1\bmod6$. Then $6\mid B$. Use $d_0=6$ and $b=n_0-t^2\bmod6$ in (2), with the prime interval $X<r\le5X/4$. The class is a unit by the choice of $t$ and the output avoids 2 and 3 automatically. All these pairs have $X<n=t^2p^2+r<2X$ and $n\equiv n_0\bmod6$. Since there are $\gg M/\log M$ primes $p$ by the prime number theorem in fixed progressions, the first moment of the number $N(n)$ of pairs satisfying (1) in the specified residue class is $\gg XM/(\log M)^3$.

For the second moment fix two distinct primes $p,p'\in I_t$. The four forms in $n$ are
$$
 n-t^2p^2,\quad B(n-t^2p^2-1)-1,\qquad
 n-t^2p'^2,\quad B'(n-t^2p'^2-1)-1
$$
with $B'=A p'(p'-1)$. Their four roots over the rationals are distinct as $t^2|p^2-p'^2|\gg M$. For
$$
 \begin{aligned}
 \Delta&=t^2(p^2-p'^2),\\
 E(p,p')&=\Delta B(B+1)B'(B'+1)
             [B(\Delta+1)+1][B'(1-\Delta)+1]\\
   &\qquad{}\cdot [BB'\Delta+B'-B],
 \end{aligned}
$$
every prime away from $E$ has four distinct roots, and $E\ne0$ for the indicated distinct primes. The elementary upper sieve (4) in [the restricted moment proof](restricted.md), with four forms in an interval of length $X$, bounds their simultaneous roughness count by
$$
 \ll \frac{X}{(\log X)^4}\left(\frac{|E|}{\varphi(|E|)}\right)^4 .
$$
Indeed all forms avoid primes through $X^{1/1280}$ and every normalized local factor is at most 1 off $E$.

We detail the averaging over these polynomial factors. Pick $p,p'$ independently and uniformly among all primes of $I_t$, setting the integrand to zero at $p=p'$. For a squarefree integer $s\le M^{1/3}$,
$$
 \Pr(s\mid E,\ p\ne p')\ll C^{\omega(s)}s/\varphi(s)^2
$$
for an absolute constant $C$. At a prime $\ell$ the nonzero two-variable integer polynomial $E$ has $O(\ell)$ zeros modulo $\ell$ except for a fixed finite list of primes dividing its content. For the others the bound follows by viewing it as a polynomial in one variable and allowing the bounded number of zeros of a nonzero leading coefficient in the other variable. Enlarge the constant for the finite list. Apply the Chinese remainder theorem and use Brun–Titchmarsh in each coordinate, which gives probability $O(1/\varphi(s))$ for any unit class, since $s\le M^{1/3}$ and all primes of $I_t$ exceed $s$.

Expanding $(|E|/\varphi(|E|))^4$ gives coefficients on squarefree $s\mid E$ equal to
$$
 h(s)=\prod_{\ell\mid s}\big((1-1/\ell)^{-4}-1\big)\le C_1^{\omega(s)}/s .
$$
The expected contribution through $M^{1/3}$ is bounded by the convergent product $\prod_\ell(1+CC_1/(\ell-1)^2)$. The larger divisors contribute at most $M^{-1/3+o(1)}$ pointwise by $\tau(|E|)=M^{o(1)}$ and $|E|\le M^{O(1)}$. It follows that
$$
 \sum_n N(n)(N(n)-1)\ll \frac{X M^2}{(\log M)^6}.
$$
Adding the diagonal, at most $O(XM)$, and using Cauchy–Schwarz on the part above a small multiple of $M/(\log M)^3$, proves the theorem.

## A nearby-input limitation

Suppose a particular candidate in the prime-pair family has $F$ prime. Keep $p,t$ fixed. Fix $J>0$ and a modulus $d_0\le(\log X)^J$ divisible by 6. The old $r$ satisfies the unit conditions of (2) in its class modulo $d_0$. For sufficiently large $X$ choose an interval of length $X/(\log X)^J$ to one side of $r$ so that $n'=t^2p^2+r'$ remains in $(X,2X]$ and $r'$ remains in $[X/2,2X]$. By (2) we can choose $r'$ prime, $r'\equiv r\bmod d_0$, with a composite output satisfying (1). This preserves the two-prime representation, the residue of the input modulo $d_0$, squarefreeness of the output, and every output divisibility test through $D$. It changes the input by $O(X/(\log X)^J)$. It also preserves $t$ by the choice of 6. This observation concerns one candidate at a time and does not transport an entire prime-pair family to a common new input.
