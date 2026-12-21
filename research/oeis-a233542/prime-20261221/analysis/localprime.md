# Local factors and an explicit almost-prime consequence of distribution in progressions

Put $X=M^2$, take $X\le n\le2X$ and let $M$ be large. Constants in the interval for $n$ can instead be any fixed positive bounds, provided the interval of prime variables below is adjusted so that $n-t^2p^2\asymp X$. We describe the exact distribution statement needed here and give its consequences. The distribution estimate assumed in this note is established for almost all inputs in [the distribution proof](bv.md) and [its extension](strong.md).

Choose $t$ by the following table.

| $n\bmod 6$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| $t$ | 1 | 6 | 3 | 2 | 3 | 6 |

Let $I=[M/(3t),M/(2t)]$. For primes $p\in I$ and $r=n-t^2p^2$ prime, $k=pt$ is an allowed index in [A233542](https://oeis.org/A233542). Since $p\nmid t$, its output is the quartic
$$
 G(p)=A p(p-1)(n-t^2p^2-1)-1,\qquad A=t\varphi(t).
 \tag{1}
$$
The table gives $(t,n)=1$, and $p\mid n$ would imply $p\mid r$ with $r>p$ prime. Thus $(k,n)=1$ and $G(p)+1=\varphi(k^2r)$ for every pair counted here. Use all such primes $p$. In particular, imposing $p\equiv5\bmod12$ throughout would be harmful. For $n\equiv3\bmod6$ the table gives $t=2$, $r\equiv2\bmod3$, and $p\equiv2\bmod3$ forces $3\mid G(p)$.

## 1. Admissible classes and the distribution hypothesis

At a prime $\ell$ let
$$
 \mathcal R_\ell=\{a\bmod\ell\mid \ell\nmid a(n-t^2a^2)\},
 \qquad \rho_\ell=|\mathcal R_\ell|,\qquad
 \mathfrak S_\ell=\frac{\ell\rho_\ell}{(\ell-1)^2}.
$$
For squarefree $d$ define $\mathcal R_d$ by the Chinese remainder theorem and $\rho(d)=\prod_{\ell\mid d}\rho_\ell$, including $\rho(1)=1$. The table ensures $\rho_2=1$, $\rho_3=2$. For odd $\ell>3$,
$$
 \rho_\ell=
 \begin{cases}
 \ell-1&\ell\mid n,\\
 \ell-2-(n/\ell)&\ell\nmid n,
 \end{cases}
 \tag{2}
$$
where $(n/\ell)$ is the Legendre symbol. Every $\rho_\ell$ is thus positive. The factor $\mathfrak S_\ell$ compares the admissible density $\rho_\ell/\ell$ with $(1-1/\ell)^2$ for two prime variables.

Let $\mathfrak S$ be the infinite product of these factors for nonsquare $n$, or a product through a specified cutoff $W$ when a distribution theorem with that main term is available. It is important to use the same main term as in the distribution theorem. A lower bound on the product does not by itself justify changing the main term.

For squarefree $d$ define
$$
 \nu(d)=\#\{a\in\mathcal R_d\mid G(a)\equiv0\bmod d\},\qquad
 g(d)=\nu(d)/\rho(d),\qquad
 A_d(n)=\sum_{\substack{p\in I,\ p,r\ {\rm prime}\\d\mid G(p)}}\log p\log r .
$$
Fix $0<\delta<1$, let $D=M^\delta$, and suppose
$$
 \sum_{\substack{d\le D\\d\ {\rm squarefree}}}
 \left|A_d(n)-|I|\mathfrak S\,g(d)\right|
 \ll M(\log M)^{-500}.
 \tag{3}
$$
Here $|I|$ denotes length. Moduli with $(d,A)>1$ can be omitted because both terms vanish. The estimate concerns the sum over all admissible roots for each modulus. If an application uses a different nonnegative smooth weight bounded by a constant and common volume $J\asymp M$, the argument below works with $J$ in place of $|I|$.

**Consequence.** If (3) holds and $\mathfrak S\gg1/\log M$, there are
$$
 \gg_\delta \frac{M\mathfrak S}{(\log M)^6}
 \tag{4}
$$
distinct such $k$ with $G(p)>1$, least prime factor at least $M^{\delta/25}$, and $\Omega(G(p))\le \lfloor100/\delta\rfloor$, counted with multiplicity. In particular this is an almost-prime conclusion. The proof gives no prime conclusion.

## 2. Lower bounds for the volume factor

For every cutoff $W\le M^C$ with fixed $C$, (2) and the [Mertens estimates](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/) give $\mathfrak S\gg_C1/\log M$ uniformly in $n$. Indeed $\mathfrak S_\ell\ge1-1/\ell-O(1/\ell^2)$ for $\ell>3$ and the finitely many small factors are positive. There is a stronger estimate, for each $B>0$,
$$
 \mathfrak S\gg_{B,C}\frac1{\log\log M}
 \qquad\text{apart from }O_{B,C}(X/\log^B X)\text{ inputs}.
 \tag{5}
$$
For a fixed cutoff take $w=(\log M)^{B+3}$. The primes through $w$ give $\gg 1/\log w$. Above $w$, $\log\mathfrak S_\ell\ge-(n/\ell)/\ell-O(1/\ell^2)$, including when $\ell\mid n$. Up to $Z=\min(W,M^{1/2})$, expand the second moment over $n$ of $\sum_{w<\ell\le Z}(n/\ell)/\ell$. Its diagonal is $O(X/w)$ and the off-diagonal is $O(Z^2)$ because the product of two distinct Legendre symbols sums to zero over every complete period of length $\ell_1\ell_2$. Thus this sum exceeds one in absolute value only on the claimed exceptional set. For $W>M^{1/2}$ the remaining factors cost at most a constant by Mertens. This proves (5) for fixed $W$ throughout the interval of $n$.

For the infinite product, suppose $n$ is nonsquare. Use the nonprincipal quadratic character $\chi_{4n}$ modulo $4n$ given by the Kronecker symbol $(4n/\cdot)$, which equals $(n/j)$ on odd $j$ and vanishes on even $j$. It need not be primitive. Comparing Euler factors gives
$$
 \mathfrak S\gg 1/L(1,\chi_{4n}).
 \tag{6}
$$
For $\ell>3$, $\ell\nmid n$, the ratio $\mathfrak S_\ell/(1-\chi_{4n}(\ell)/\ell)$ is $1+O(1/\ell^2)$ uniformly. For $\ell\mid n$, $\ell>3$, this ratio exceeds one. The Euler product at $1$ converges for each fixed nonprincipal character by the [prime number theorem in fixed arithmetic progressions](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/) and partial summation. The elementary bound $L(1,\chi_{4n})\le\log(4n)+O(1)$ follows by summing to $4n$ and using periodicity thereafter. This proves the uniform lower bound for every nonsquare.

For completeness, (5) also holds for the full product. We use the character sum bound
$$
 \left|\sum_{u<j\le v}\chi(j)\right|\ll\sqrt q\log(2q)
 \tag{7}
$$
for any nonprincipal character modulo $q$. For a primitive character the finite Fourier transform at frequency $h$ has absolute value $\sqrt q$ at units and vanishes at nonunits. Indeed at units change variables, and at a nonunit multiply the argument by a unit in the kernel of reduction modulo $q/(q,h)$ where the character is nontrivial, which exists by primitivity. Parseval gives the magnitude. Fourier inversion and the geometric series bound give (7). For a character induced from conductor $f$, inclusion-exclusion at primes of $q/f$ multiplies the primitive bound by at most $\tau(q/f)\le2\sqrt{q/f}$. This is the Pólya–Vinogradov inequality in the form needed here.

Put $J=M^{3/2}$. For nonsquares, (7) and partial summation make the tail after $J$ in $L(1,\chi_{4n})$ uniformly $o(1)$. The terms up to $w$ contribute $O(\log w)$. For the remaining terms expand over all $n$ in the interval
$$
 \sum_n\left|\sum_{\substack{w<j\le J\\j\ {\rm odd}}}\frac{(n/j)}{j}\right|^2
 \ll X\frac{\log(2w)}{w} + J\log(2J).
 \tag{8}
$$
Indeed if $ij$ is nonsquare, the Jacobi symbol $(n/(ij))$ is a nonprincipal character in $n$ modulo $ij$. Apply (7) and sum $O(\log(2J)/\sqrt{ij})$. For a square product write $i=a b^2$, $j=a c^2$ with $a$ squarefree. For $a\le w$ the contribution divided by $X$ is bounded by
$\sum_{a\le w}a^{-2}(\sum_{b>\sqrt{w/a}}b^{-2})^2\ll\log(2w)/w$.
For $a>w$ use $\sum_{a>w}a^{-2}\ll1/w$. This proves (8), hence (5) by (6) outside the indicated exceptional set, which can also include the $O(M)$ squares.

## 3. Local sieve on the output and errors

Put
$$
 \nu_\ell=\#\{a\in\mathcal R_\ell\mid G(a)\equiv0\bmod\ell\},
 \qquad g(\ell)=\nu_\ell/\rho_\ell .
$$
The prime $2$ has $\nu_2=0$. At odd primes, admissible classes occur in pairs $a,-a$. We have
$$
 G(a)-G(-a)=-2A a (n-t^2a^2-1).
$$
If the difference vanishes modulo $\ell$, then both values are $-1\bmod\ell$, so at most one member of each pair can kill the output. Thus $g(\ell)\le1/2$ even at $3,5,7$. In particular there is no local obstruction from the additional primality test. At primes dividing $A$ there are no bad classes. For $\ell>3$ the leading coefficient $-At^2$ is a unit, hence $\nu_\ell\le4$ and $g(\ell)\le4/(\ell-3)$.

The Chinese remainder theorem shows that $\nu$ and $g$ are multiplicative on squarefree arguments. All prime pairs under consideration lie in admissible classes modulo each $d\le D$, since $p,r>D$. By (3) we have
$$
 A_d(n)=|I|\mathfrak S\,g(d)+R_d,\qquad
 \sum_{\substack{d\le D\\d\ {\rm squarefree}}}|R_d|\ll M(\log M)^{-500}.
 \tag{9}
$$
No upper bound for the singular series is needed.

## 4. A lower sieve with an explicit number of factors

The bounds just proved imply, uniformly in $n$,
$$
 V(z)=\prod_{\ell<z}(1-g(\ell))\gg(\log z)^{-4},\qquad
 \sum_{v\le\ell<v^2}-\log(1-g(\ell))\le 4\log2+o(1)
 \tag{10}
$$
as $v\to\infty$. Indeed $-\log(1-g(\ell))\le4/\ell+O(1/\ell^2)$ for $\ell$ large. The dimension-four [fundamental lemma of sieve theory](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/) would suffice for an unspecified constant number of factors. A direct truncation gives a numerical choice.

Set $z=D^{1/25}$. Choose an absolute $v_0$ so large that the last sum in (10) is at most $3$ for all $v\ge v_0$. Partition the primes below $z$ into blocks
$$
 \mathcal B_j=[z^{2^{-j-1}},z^{2^{-j}}),\qquad j=0,1,\ldots
$$
as long as the lower endpoint is at least $v_0$. The remaining small primes are all below $v_0^2$. For any integer $u>0$ let $N_j$ be the number of distinct prime factors of $u$ in the block and put
$$
 e_j=10+2j,\quad U_j=\sum_{i=0}^{e_j}(-1)^i\binom{N_j}{i},
 \qquad T_j=\binom{N_j}{e_j}.
$$
Bonferroni gives $0\le\mathbf1_{N_j=0}\le U_j$ and $U_j-\mathbf1_{N_j=0}\le T_j$. Telescoping the difference of products gives the lower weight
$$
 \mathbf1_{P^-(u)\ge z}\ \ge\
 I_{\rm small}(u)\left(\prod_j U_j-\sum_j T_j\prod_{i\ne j}U_i\right),
 \tag{11}
$$
where $I_{\rm small}$ is the exact indicator of avoidance of all remaining small primes. Expand the right hand side in $\mathbf1_{d\mid u}$. The coefficients are bounded by $1+\#\{j\}=O(\log\log M)$ in absolute value. Each divisor is squarefree, supported below
$$
 \left(\prod_{\ell<v_0^2}\ell\right)
 z^{\sum_{j\ge0}(10+2j)2^{-j}}
 =O_{v_0}(z^{24})<D
$$
for sufficiently large $M$. Thus the total error from (9) is $o(M\mathfrak S/(\log M)^4)$.

To evaluate the main term take independent Bernoulli variables of probabilities $g(\ell)$ as the divisibility indicators. On each block,
$$
 \mathbb E U_j\ge\prod_{\ell\in\mathcal B_j}(1-g(\ell))\ge e^{-3},
 \qquad
 \mathbb E T_j\le 3^{e_j}/e_j!.
$$
Consequently
$$
 \sum_j\frac{\mathbb E T_j}{\mathbb E U_j}
 \le e^3\frac{3^{10}}{10!}\left(1-\frac9{11\cdot12}\right)^{-1}<1/2 .
$$
Independence of the blocks gives an expected lower weight at least $V(z)/2$. Substituting $u=G(p)$ into (11), using the nonnegative prime weights in (9), proves a sifted weighted count $\gg M\mathfrak S/(\log M)^4$. Each weight is $O((\log M)^2)$ and the indices $pt$ are distinct. Finally $1<G(p)<k^2(n-k^2)\le n^2/4\le M^4$. Every surviving output has at most $\lfloor100/\delta\rfloor$ prime factors counted with multiplicity. This proves (4).

For instance (3) at $\delta=249/1000$ would give at most $401$ factors, all at least $M^{249/25000}$. With the full singular series (4) would hold for every nonsquare input satisfying (3), with at least a constant times $M/\log^7 M$ indices. Using (5) upgrades this to $M/((\log M)^6\log\log M)$ outside a further exceptional set of size $O_B(X/\log^B X)$ for any fixed $B$.

## 5. Sharper bounds after averaging the local factors

For $\delta=249/1000$, one can replace the preceding factor count by **18**, allowing an additional exceptional set of size $O_B(X/\log^B X)$ for any fixed $B>0$. More precisely, outside this set every input satisfying (3) admits
$$
 \gg_B \frac{M}{(\log M)^3(\log\log M)^4}
 \tag{12}
$$
distinct indices of the stated form with $P^-(G(p))\ge M^{249/11000}$ and $\Omega(G(p))\le18$. We use the full singular series here.

### Local means

Put $w=(\log M)^{B+6}$. We may arrange, after the indicated exclusions, that uniformly for $w\le u\le v\le D$,
$$
 \sum_{u\le\ell<v} -\log(1-g(\ell))=
 \log\frac{\log v}{\log u}+o(1).
 \tag{13}
$$
The same holds for $\sum g(\ell)$. To prove this fix $n\bmod6$, hence $t$, and take $\ell>3$. When $n$ runs through a complete period modulo $\ell$, each $a\ne0,1\bmod\ell$ contributes to $\nu_\ell$ at exactly one value
$$
 n=t^2a^2+1+(Aa(a-1))^{-1}\bmod\ell
$$
unless $Aa(a-1)=-1\bmod\ell$, which excludes at most two classes. Hence $\nu_\ell$ has mean $1+O(1/\ell)$ and $-\log(1-g(\ell))$ has mean $1/\ell+O(1/\ell^2)$ by (2) and the pointwise bound $\nu_\ell\le4$.

Subtract the exact mean at each prime. The centered term is $O(1/\ell)$. The second moment of the sum for $w\le\ell<v$ over the specified residue class of $n$ is $O(X/w+D^2)$ uniformly in $v\le D$. The off-diagonal terms sum to zero over complete periods by the Chinese remainder theorem, and the incomplete period costs $O(1)$ per pair. Set $H=\log\log M$ and take endpoints starting at $w$, multiplying their logarithms by $1+1/H$ at each step until $D$, including the last endpoint $D$. There are $O(H^2)$ endpoints. Outside $O(H^4(X/w+D^2))$ exceptional inputs the centered prefix sums at all these endpoints are bounded by $1/H$. Mertens' estimates and monotonicity of the original nonnegative sums give (13) by subtraction. The change to $g(\ell)$ costs $O(1/w)$.

From (10) below $w$ and (13) above it,
$$
 V(z)\gg_B\frac1{\log z\,(\log\log M)^3}
 \qquad (w\le z\le D).
 \tag{14}
$$
In particular (5) and (14) give the product bound needed for (12).

### Uniform upper and lower weights

Put $z=D^{1/11}$, $\eta=1+1/20000$ and $y=D^{1/\eta}$. For a cutoff $v$ in
$$
  (D/y)^{1/11}\le v\le z
$$
use the blocks of Section 4 with $v$ in place of $z$. For blocks with lower endpoint at least $w$ use $e_j=\max(4,2+2j)$ and otherwise keep $e_j=10+2j$. The smaller order applies for an initial segment of indices of length tending to infinity uniformly in these cutoffs, because the minimum allowed $v$ is a fixed power of $M$. Since
$$
 \sum_{j\ge0}\max(4,2+2j)\,2^{-j}=10,
$$
the support of either weight is at most $O_{v_0}(v^{10+o(1)})\le v^{11}$. The upper weight is $I_{\rm small}\prod U_j$, and the lower weight is (11). The same coefficient bounds continue to hold.

On blocks above $w$, (13) gives $\sum-\log(1-g(\ell))\le0.70$ for large $M$. In the independent model of Section 4 the expected lower weight is at least $0.95 V(v)$ and the expected upper weight is at most $1.01 V(v)$. Here are details for the constants. The relative subtraction in the lower bound is at most
$$
 e^{0.70}\left(2\frac{0.70^4}{4!}
      +\sum_{i\ge3}\frac{0.70^{2i}}{(2i)!}\right)+o(1)<0.05 .
$$
For the upper bound, $U_j$ exceeds the exact block indicator by at most $\binom{N_j}{e_j+1}$ by the next Bonferroni truncation. The logarithm of the relative upper factor is therefore at most
$$
 e^{0.70}\left(2\frac{0.70^5}{5!}
      +\sum_{i\ge3}\frac{0.70^{2i+1}}{(2i+1)!}\right)+o(1)<0.007 .
$$
In both inequalities the $o(1)$ covers the tail of blocks using (10) and $e_j=10+2j$. This tail is uniformly negligible by convergence of the corresponding factorial series.

### Weighted sieve

Write $J=|I|\mathfrak S$. On the prime pairs counted by $A_1(n)$ surviving $P^-(G(p))\ge z$, insert the additional weight
$$
  1-\frac1{\lambda}\sum_{\substack{z\le\ell<y\\\ell\mid G(p)}}
                  (1-\log\ell/\log y),
 \qquad \lambda=19-\frac{4\eta}{\delta}>2.8 .
 \tag{15}
$$
Use the lower weight at $z$ and, for the term with $\ell\mid G(p)$, the upper weight at the smaller cutoff $v_\ell=(D/\ell)^{1/11}\le z$. The additional sieving primes are all below $\ell$, so the main term for this upper bound is at most $1.01 Jg(\ell)V(v_\ell)$. The summed errors are $O((\log\log M)\sum_{d\le D}|R_d|)$ over squarefree $d$ by (9), since each modulus $\ell d'$ is at most $D$ and $\ell$ is its unique largest prime factor. The factor in parentheses in (15) lies in $[0,1]$. By (13), with $u_\ell=\log\ell/\log D$,
$$
 \frac{V(v_\ell)}{V(z)}
 =(1+o(1))\frac1{1-u_\ell},\qquad
 \sum_{z\le\ell<y}(1-\eta u_\ell)g(\ell)\frac{V(v_\ell)}{V(z)}
 \le (1+o(1))\sum_{z\le\ell<y}g(\ell)
 \le\log11+o(1).
$$
Thus the weighted sum is at least
$$
 JV(z)\left(0.95-\frac{1.01\log11}{2.8}-o(1)\right)\gg JV(z).
 \tag{16}
$$

It remains to account for repeated prime factors in the subtracted sum. For each of the four fixed $t$, the discriminant of (1) as a polynomial in $p$ is a nonzero polynomial in $n$. Indeed a multiple root $a$ must be different from $0,1$ and satisfy
$$
   n=t^2a^2+1+\frac1{Aa(a-1)},\qquad
   2At^2 a^3(a-1)^2=2a-1,
$$
so only finitely many $n$ qualify. For larger $n$ the discriminant is nonzero and of size $M^{O(1)}$. Hence $O(1)$ primes $\ell\ge z$ divide it, each accounting for at most $4(M/\ell+1)$ integers $p$ by reduction modulo $\ell$. For all other primes in $[z,y)$ each of the at most four roots lifts uniquely modulo $\ell^2$. In total the count of $p$ with any $\ell^2\mid G(p)$ in this range is $O(M/z+y)$, which remains negligible in (16) after multiplication by $O(\log^2 M)$.

Outside these exceptions, the sum subtracted before division by $\lambda$ is at least $\Omega(G(p))-\log G(p)/\log y$, since larger prime factors make nonpositive contributions if included with multiplicity. Thus (15) is nonpositive when $\Omega(G(p))\ge19$, and always at most one. Dividing (16) by the maximum logarithmic weight and using (5) and (14) proves (12).
