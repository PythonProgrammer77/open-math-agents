# Fixed-input divisor estimates on two families of indices

Write $M=\lfloor\sqrt{n-1}\rfloor$, $x=M^4$, $k=pt$ with $p>M^\beta$ prime, $m=n-k^2$, and
$$
 F=F_n(k)=k\varphi(k)\varphi(m)-1,\qquad 2/3<\beta<1 .
$$
Use $M/3\le k\le2M/3$ and $p\equiv5\bmod12$. In particular $p\nmid t$ and $p$ is determined by $k$. All asymptotic statements concern large $M$, and logarithms are natural. The prime-detection question is [A233542, part (i)](https://oeis.org/A233542).

## Results

For $d\ge1$ set
$$
 D(d)=\prod_{\ell^a\parallel d}\ell^{\lceil a/4\rceil},\qquad
 A_d=\#\{k\ \text{in the specified family}\mid d\mid F_n(k)\}.
$$
Here $\ell$ runs over primes. In particular $D(d)=d$ for squarefree $d$.

**Theorem 1.** For either of the two families below there are constants $C_0,C_1$ depending only on the fixed parameters such that
$$
 A_d\le C_0 M\, C_1^{\omega(d)}/D(d)\qquad(1\le d\le M^\gamma).
 \tag{1}
$$

1. For any $n$, require a prime $r>M^{2-\eta}$ dividing $m$, with $0<\eta$ and $\eta+\gamma<\beta$. This estimate is uniform over $n$. This family can be empty. In particular for $n=N^2$ every prime divisor of $m=(N-k)(N+k)$ is at most $2N$.
2. For $n=N^2$ there exist sufficiently small positive constants $\delta,\tau,\gamma$ with $\tau<1-\beta$, $\gamma+\tau<2\delta$, such that the following family has size $\gg M$ for **every** sufficiently large $N$. Use $M^{\tau/2}<t\le M^\tau$, $p\nmid N$, $g=(N,t)$ and require both
$$
   (N-pt)/g,\quad (N+pt)/g
$$
to have a prime divisor $>M^{1/2+\delta}$. The bound (1) holds on this family.

In either case (1) holds also after arbitrary deletions. The second case permits the following consequences.

**Corollary.** For some fixed $c>0$, every sufficiently large square input admits $\gg M$ such indices with $F$ free of proper powers as values (that is, $F\ne u^e$ for $u,e\ge2$), and
$$
 P^-(F)>(\log\log M)^{1+c},\qquad \Omega(F)\ll\log\log M .
 \tag{2}
$$
The first condition concerns the least prime factor and the second counts prime factors with multiplicity. Individual $F$ need not be squarefree.

For the signed expansion (7) in [the weighted comparison](https://github.com/PythonProgrammer77/open-math-agents/blob/24064461ece32443c638441f8ddd89ec3499b927/research/oeis-a233542/resume-20261221/analysis/phase4.md), Section 6 below bounds the contribution of terms whose product has a large smooth part by $M^{1-c'}$ for some $c'>0$. It also isolates a positive margin after a short divisor sum in an equivalent expansion. No bound at the required scale has been proved for the remaining signed sum. Neither theorem establishes a prime.

## 1. An upper sieve on a progression

We use the following elementary version to keep track of the dependence on the coefficients. Suppose the variable $p$ lies in one residue class modulo $B$, in an interval of length at most $Y$. At each prime $5\le h\le R$ with $h\nmid B$ forbid $\nu(h)$ classes, where $1\le\nu(h)\le3$. For $S\ge2$ and $R=S^{1/32}$ the count of survivors is
$$
 \ll (Y/B)\prod_{\substack{5\le h\le R\\h\nmid B}}(1-\nu(h)/h)+S^6 .
 \tag{3}
$$
The same formula holds if some sieving primes are omitted. Here and below products indexed by $h$ are over primes.

For a proof, extend $w(h)=\nu(h)/h$ and $j(h)=w(h)/(1-w(h))$ multiplicatively to squarefree products of the sieving primes. For such divisors put $G=\sum_{d\le S}j(d)$ and
$$
 \lambda_e=\frac{\mu(e)}{G w(e)}
        \sum_{\substack{d\le S\\ e\mid d}}j(d)\quad(e\le S).
$$
The square of the sum of $\lambda_e$ over $e$ for which every prime factor marks a forbidden class majorizes the survivor indicator, since $\lambda_1=1$. On expansion, the simultaneous forbidden-class count for $[e,f]$ is the progression length in the original coordinate divided by $B$, multiplied by $w([e,f])$, with error at most $\nu([e,f])\le ef$ by the Chinese remainder theorem. Since $|\lambda_e|\le e$ this costs $O(S^6)$. The quadratic form in the main term is $1/G$ by
$$
 w([e,f])=w(e)w(f)\sum_{d\mid(e,f)}1/j(d),\qquad
 \sum_{d\mid e,\ e\le S}w(e)\lambda_e=\mu(d)j(d)/G\quad(d\le S).
$$
The second identity follows by interchanging the two sums. Include each sieving prime independently with probability $w(h)$. The expected logarithm of their product is at most $3\sum_{h\le R}(\log h)/h\le6\log R$, using the exponents in $\lfloor R\rfloor!$. Thus by Markov the probability of a product at most $S$ is at least $1/2$, giving $G\prod(1-w(h))\ge1/2$. This proves (3).

We will repeatedly use a cancellation between (3) and the sum of cofactors. Suppose $\nu(h)=1+\rho(h)$ with $0\le \rho(h)\le2$. Put
$$
 V(R)=\prod_{5\le h\le R}\left(1-\frac{\rho(h)}{h-1}\right),
 \qquad W(B)=\prod_{h\mid B,\ h\ge5}(1-3/h)^{-1}.
$$
Then the sieve product is $\ll W(B)V(R)/\log R$ by Mertens' theorem. Let $\rho$ be extended to prime powers by $\rho(h^j)=\rho(h)$ for odd primes, with $\rho(2^j)\le4$, and multiplicatively. For fixed $\kappa,\lambda>0$, $R=M^\lambda$,
$$
 V(R)\sum_{b\le M^\kappa}\rho(b)W(b)/b\ll_{\kappa,\lambda}1.
 \tag{4}
$$
Indeed, bounding the sum by an Euler product gives factors $1+\rho(h)/(h-1)+O(h^{-2})$ for $h\ge5$. Multiplication by the corresponding factors of $V(R)$ leaves $1+O(h^{-2})$. Any extra primes between $R$ and $M^\kappa$ cost $O_{\kappa,\lambda}(1)$ in the product by Mertens' theorem. If $\rho(h)=2\mathbf1_{h\nmid ac}$, the same bound applies to
$$
 V(R)\sum_{\substack{b_1,b_2\le M^\kappa\\(b_1b_2,ac)=1}}
       W(b_1b_2)/(b_1b_2)
$$
since the first-order terms of the Euler factors are the same. We use the [classical Mertens estimates](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/) throughout.

## 2. One large prime in the remainder

Fix $t\le M^{1-\beta}$, put $Y=M/t$ and $g=(n,t^2)$. Write
$$
 f(z)=n/g-(t^2/g)z^2,\qquad m=gb'r,\qquad f(p)=b'r .
$$
Here $r>M^{2-\eta}$ is the unique such prime, $r\nmid g$, and $gb'\le 2M^\eta$. The polynomial has relatively prime nonzero coefficients. Write $\rho_t(b')$ for its number of unit roots modulo $b'$. These roots are counted multiplicatively. At an odd prime $h$ there are at most two, each simple if present, and their number remains the same at all higher powers. At $2^j$ there are at most four, by the elementary count of square roots of a unit modulo powers of two. Every admissible $p$ gives a unit root since $p>gb'$ for large $M$.

Fix $b'$. Write $A=t\varphi(t)\varphi(gb')$. The expression
$$
 b'F=A p(p-1)(f(p)-b')-b'
 \tag{5}
$$
is quartic in $p$. If $d\mid F$ then $(d,A)=1$, so every prime $\ell\mid d$ is coprime to $t$ and $g$, even when $n$ and $t$ have a common prime factor. Also $2\nmid d$ because $F$ is odd. For $\ell^a\parallel d$ with $\ell\nmid b'$ the leading coefficient is a unit modulo $\ell$. Hence at most four classes modulo $\ell^{\lceil a/4\rceil}$ can contain roots of (5) modulo $\ell^a$.

To verify the last assertion, if five roots $z_i$ were distinct modulo $\ell^{\lceil a/4\rceil}$, Lagrange interpolation would express the leading coefficient as the sum of the five terms $P(z_i)/\prod_{j\ne i}(z_i-z_j)$, where $P$ is the quartic. Each denominator has valuation at most $4(\lceil a/4\rceil-1)<a$. Each term therefore has positive $\ell$-adic valuation, a contradiction.

When $\ell\mid b'$ we have $\ell\parallel b'$ since $\ell\nmid\varphi(gb')$. A valid root must have $p\not\equiv0,1\bmod\ell$, since $A p(p-1)(r-1)\equiv1\bmod\ell$. The derivative of the right hand side of (5) modulo $\ell$ at the root is $A p(p-1) f'(p)$, a unit. Each root class of $f$ at $\ell$ thus has at most one admissible lift to $\ell^{a+1}$, by lifting one digit at a time. Here the extra power of $\ell$ is necessary because (5) represents $b'F$.

Consequently all admissible $p$ lie in at most $\rho_t(b')4^{\omega(d)}$ classes modulo $b'D(d)$. In each class sieve $p$ and $r=f(p)/b'$ simultaneously. At $5\le h\le R$, $h\nmid b'D(d)$, forbid zero and the unit roots of $f$, so $\nu(h)=1+\rho_t(h)$. Any prime $p,r$ in the stated ranges survives if $S=M^\xi$, $R=S^{1/32}$ with $\xi>0$ sufficiently small. Choose $6\xi<\beta-\eta-\gamma$. Then $S^6=o(Y/(b'D(d)\log^3 M))$ uniformly. The sieve product is $\gg(\log M)^{-3}$ even with all $\nu(h)=3$, so this absorbs the error of (3).

Summing (3) over $b'$ using $W(b'D(d))\le W(b')W(d)$ and (4) gives
$$
 \ll \frac{Y}{\log M}\frac{4^{\omega(d)} W(d)}{D(d)}.
 \tag{6}
$$
Finally $\sum_{t\le M^{1-\beta}}Y\ll M\log M$, and $W(d)\le(5/2)^{\omega(d)}$. This proves the first part of (1). It uses the actual divisibility of $m$ at fixed $n$ and only upper bounds its prime conditions.

## 3. Two large primes for square inputs

Suppose $n=N^2$, $N=M+1$. Fix $t$ with $M^{\tau/2}<t\le M^\tau$, put $Y=M/t$ and let $p$ run uniformly over the primes $Y/3\le p\le2Y/3$, $p\equiv5\bmod12$, $p\nmid N$. Their count is $\asymp Y/\log M$ by the prime number theorem for fixed progressions, uniformly for $0<\tau<1/100$. At most two primes in this range divide $N$. Set
$$
 g=(N,t),\quad a=N/g,\quad c=t/g,\quad L_\pm=a\pm cp.
$$
We use $(a,c)=1$, $(L_\pm,ac)=1$ and $M/(3g)\le L_\pm\le 2M/g$. The condition $\tau<1-\beta$ guarantees $p>M^\beta$ for sufficiently large $M$. All appearances of $O(1)$ in the next two bounds have absolute constants unless indicated.

### The upper tail

For either sign and any fixed sufficiently small $\sigma>0$ we claim
$$
 \Pr(P^+(L_\pm)>M^{1-\sigma})\le C\sigma
 \tag{7}
$$
with $C$ absolute, for $M$ sufficiently large depending on $\sigma$. Write $L_\pm=br$ with $r$ that prime, $b\le 2M^\sigma$, $(b,ac)=1$. There is one allowed class modulo $b$. In (3) use $S=M^{1/100}$, $R=M^{1/3200}$ and sieve $p$ and $r$. The local root count is $\nu(h)=1+\mathbf1_{h\nmid ac}$ for $h\nmid b$. The error is absorbed as before for $\sigma<1/6400$. Summing over $b$, the product relative to $Y/\log M$ is bounded by a constant times
$$
 \prod_{\substack{5\le h\le R\\ h\nmid ac}}\left(1-\frac1{h-1}\right)
 \sum_{\substack{b\le 2M^\sigma\\(b,ac)=1}} W(b)/b.
$$
The Euler product for the sum cancels the factors through $2M^\sigma$ up to an absolute constant as in (4). There are $O(1/\sigma)$ primes $h>2M^\sigma$ dividing $ac\le2M^2$, so deleting those factors changes the remaining product by at most $1+o_\sigma(1)$. The product for $2M^\sigma<h\le R$ is $O(\sigma)$ by Mertens' theorem, with an absolute constant. This proves (7) after division by the number of primes $p$.

### Logarithm carried by small factors

Take $0<\delta,\tau<1/100$. For either sign,
$$
 \mathbb E\sum_{\substack{h^j\mid L_\pm\\h\le M^{1/2+\delta},\ j\ge1}}\log h
 \le (1/2+C_2(\delta+\tau)+o(1))\log M
 \tag{8}
$$
with $C_2$ absolute, for fixed $\delta,\tau$. To see this, primes $h\mid ac$ never occur. For $h\ge5$ and $h\le M^{1/2-2\tau}$ use the [Bombieri–Vinogradov theorem, Theorem 17](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/). The condition $h\mid L_\pm$ combined with $p\equiv5\bmod12$ gives one reduced class modulo $12h$. These distinct moduli are at most $Y^{1/2-\tau}$ for sufficiently large $M$. Thus the total from $j=1$ in this range is at most
$$
 (1+o(1))\sum_{h\le M^{1/2-2\tau}}\frac{\log h}{h-1}+o(1)
 \le(1/2+o(1))\log M.
$$
Here the prime-counting form follows by partial summation on the fixed relative interval, using an arbitrarily large logarithmic saving and removing prime powers in the von Mangoldt sum at total cost $O(M^{1/2-2\tau}\sqrt Y\log^2 M)$. The upper bound can include the primes dividing $N$ in the numerator, and deleting them in the denominator changes the ratio by $1+o(1)$. The two small primes $2,3$ cost $O(1)$ for $j=1$.

For $M^{1/2-2\tau}<h\le M^{1/2+\delta}$, apply (3) to the single progression of $p$ modulo $h$ sieving only $p$, with $S=M^{1/100}$. This bounds the probability by $O(1/h)$ since $Y/h\ge M^{0.48}$. Mertens' estimate for $\sum (\log h)/h$ gives $O((\delta+2\tau)\log M)+O(1)$.

For $j\ge2$ the same bound $O(1/h^j)$ works for $h^j\le M^{0.6}$, contributing $O(1)$. Above $M^{0.6}$ use the trivial bound $O((Y/h^j+1)\log M/Y)$ for the probability. There are $O(\sqrt M\log M)$ pairs with $j\ge2,\ h^j\le2M$. Their entire contribution in this last range is $O(\sqrt M(\log M)^3(M^{-0.6}+1/Y))=o(1)$. This proves (8).

### Positive intersection

At most one prime factor of $L_\pm$ can exceed $M^{1/2+\delta}$, and its exponent is one. Write $P_\pm$ for the probability of this event. The logarithm of $L_\pm$ is at least $(1-\tau)\log M-O(1)$. Its expected contribution from such large primes, divided by $\log M$, therefore satisfies
$$
 1/2-\tau-C_2(\delta+\tau)-o(1)
 \le (1-\sigma)P_\pm+C\sigma^2+o(1).
$$
For the upper bound, use $\log h\le(1-\sigma)\log M$ except on the event in (7), and $\log h\le\log(2M)$ there. First fix $\sigma<1/6400$ small enough that $C\sigma^2<\sigma/16$. Next choose $\delta,\tau$ small enough that $\tau+C_2(\delta+\tau)<\sigma/16$, with $\tau<\min(\delta,1-\beta)$. Then $P_\pm>1/2+\sigma/4$ for large $M$. Both events occur together with probability at least $\sigma/2$. No independence between the two forms is used. Finally
$$
 \sum_{M^{\tau/2}<t\le M^\tau}\frac{M}{t\log M}\asymp_\tau M
$$
and no $k=pt$ is repeated. This establishes the claimed size.

## 4. Divisor estimate in the square case

Write $L_\pm=b_\pm r_\pm$ with $r_\pm>M^{1/2+\delta}$ prime. The integers $b_\pm$ are $\le 2M^{1/2-\delta}$ and coprime to $ac$. The two primes are distinct since a common divisor of $L_+$ and $L_-$ divides $2a$ and both forms are coprime to $a$. For the same reason $(b_+,b_-)\le2$. Neither prime divides $g^2 b_+b_-$ since both cofactors and $g$ are smaller. Consequently with $A=t\varphi(t)\varphi(g^2 b_+b_-)$,
$$
 b_+ b_- F=A p(p-1)(a+cp-b_+)(a-cp-b_-)-b_+b_- .
 \tag{9}
$$
Fix $t,b_+,b_-$. The two divisibilities $b_\pm\mid a\pm cp$ give at most one class modulo $B=[b_+,b_-]\ge b_+b_-/2$. If $d\mid F$ then $(d,A)=1$, and hence $(d,cg)=1$. For odd $\ell\mid d$ not dividing $B$, the leading coefficient in (9) is a unit and the interpolation argument of Section 2 applies.

If $\ell\mid(d,B)$ then $\ell$ divides exactly one $b_i$, to exponent one, since $\ell\nmid\varphi(g^2 b_+b_-)$. The factor $a\pm cp-b_i$ for that sign is zero modulo $\ell$. The other factor is nonzero since $\ell\nmid r_{-i}-1$ by $F\equiv0\bmod\ell$, and $\ell\nmid b_{-i}$. Also $p(p-1)$ is nonzero modulo $\ell$. Thus the derivative of the right hand side of (9) at a valid root is a unit. This gives at most one lift as in (5). Since $d$ is odd, the overlap of the two cofactor congruences at $2$ is harmless. The total is at most $4^{\omega(d)}$ classes modulo $BD(d)$.

At primes $5\le h\le R$ not dividing $BD(d)$, sieve $p$ and both prime quotients $L_\pm/b_\pm$. There are $\nu(h)=1+2\mathbf1_{h\nmid ac}$ excluded classes. Choose $0<\gamma<2\delta-\tau$, then $S=M^\xi$ with $0<6\xi<2\delta-\tau-\gamma$. Since $B\le4M^{1-2\delta}$ and $Y\ge M^{1-\tau}$ the error in (3) is absorbed as before. The two-cofactor version of (4) proves (6) for this family also. Summing over $t$ proves (1).

## 5. Filtering and the least prime factor

Put $L=\log\log M$, $y=L/(2\log L)$, $Q=\prod_{h\le y}h$. In the square case impose $Q\mid\varphi(t)$. This loses $o(M)$ indices. Indeed [Pollack–Pomerance, Lemmas 3 and 4, pp. 2–3](https://math.dartmouth.edu/~carlp/ppp7.pdf#page=2), applied at $T$ with $M^{\tau/2}\le T\le 2M^\tau$, bound the proportion of integers $\le T$ missing a specified $h\le y$ from their totient by
$$
 \ll \exp(-(\log\log T)/(h-1))\ll_\tau L^{-2}.
$$
Sum over these primes, then over dyadic intervals of $t$, using the upper bound $O(M/(t\log M))$ on the number of possible $p$. Thus $F\equiv-1\bmod Q$ on the retained set.

For both families the number of indices where $F$ is a proper power is $o(M)$, with a power saving. Even exponents are impossible since $F\equiv3\bmod4$. For $e\ge5$ there are $O(M^{4/5}\log M)$ possible pairs $u,e$ with $2\le u$ and $u^e\le M^4$, each allowing at most $\tau_{\rm div}(u^e+1)=M^{o(1)}$ choices of $k$, where $\tau_{\rm div}$ counts divisors. For a cube $F=u^3$, the prime $p\equiv2\bmod3$ divides $u^3+1$, so $u+1=pj$ for some $j\ll M^{4/3-\beta}$. Since also $p-1\mid u^3+1$, we have $p-1\mid(j-1)^3+1$. This last integer is positive and gives $M^{o(1)}$ choices for $p$ per $j$, hence for $u$, and then $M^{o(1)}$ for $k$. We can remove the entire covering set used in these counts. The divisor bound used here follows from the small and large prime split in [Section 1 of the weighted comparison](https://github.com/PythonProgrammer77/open-math-agents/blob/24064461ece32443c638441f8ddd89ec3499b927/research/oeis-a233542/resume-20261221/analysis/phase4.md).

For the square family the remaining mass is $\gg M$. By (1), for any fixed $c>0$ the number having a prime divisor of $F$ in $(y,L^{1+c}]$ is at most
$$
 C_0 C_1 M\sum_{y<h\le L^{1+c}}\frac1h
 =C_0 C_1 M(\log(1+c)+o(1)).
$$
Here the sum is over primes and the last estimate is Mertens' theorem. Choose $c>0$ sufficiently small.

Also for either family we have
$$
 \sum_k\Omega(F_n(k))\ll M L.
 \tag{10}
$$
Indeed primes $h>M^\gamma$ have total multiplicity at most $4/\gamma$ per output. For $h\le M^\gamma$ put $a_h=\lfloor\gamma\log M/\log h\rfloor$. Since $F\le M^4$, its $h$-valuation is at most $(8/\gamma)$ times the minimum of that valuation and $a_h$. Sum (1) over $d=h^a$, $1\le a\le a_h$, using $\sum_{a\ge1}h^{-\lceil a/4\rceil}=4/(h-1)$. This gives (10). Markov's inequality with a sufficiently large constant now proves the corollary.

## 6. The signed sum

Use either family and further require $Q\mid\varphi(t)$, delete powers by the covering set above and restrict to $F\ge c_0 x$ for a sufficiently small fixed $c_0>0$. In the square case there remain $\gg M$ indices. For the last restriction, $\sum_{k\le M}\sum_{h\mid k(n-k^2)}1/h=O(M)$ with $h$ prime, since $k(n-k^2)$ has at most three roots modulo each $h\le M$ and has few prime factors above $M$. Outside a set of arbitrarily small relative size the inner sum is bounded by a fixed constant. Use $\varphi(v)/v\ge\exp(-2\sum_{h\mid v}1/h)$ and the interval for $k$.

Let $a_j$ count retained indices with $F=j$, let $A=\sum a_j$, and let $b$ be the logarithmic-moment comparison of [Section 2 of phase4.md](https://github.com/PythonProgrammer77/open-math-agents/blob/24064461ece32443c638441f8ddd89ec3499b927/research/oeis-a233542/resume-20261221/analysis/phase4.md), supported on $-1\bmod Q$. Write $h_j=a_j-b_j$ and $B_d=\sum_{d\mid j}b_j$. In particular $A_d$ now refers to the further restricted family. Since $x=M^4$, $F\le n^2/4<x/2$ for large $M$, so the comparison has support in $[c_0x/2,x]$. By the Chinese remainder theorem on the defining intervals,
$$
 B_d=A/d+O(AQ/x)\quad((d,Q)=1),\qquad B_d=0\quad((d,Q)>1).
 \tag{11}
$$
The [Siegel–Walfisz theorem](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/) gives $\sum_j b_j\Lambda(j)=A H_Q+O_D(A/\log^D x)$ for every fixed $D>0$, with $H_Q=Q/\varphi(Q)$. The identity $\Lambda=\mu*\log$, the matching logarithmic moment and $\sum_{d\mid j}\mu(d)=0$ for $j>1$ give the exact signed formulas
$$
 \mathcal E
 =\sum_{\substack{uv\le x\\u>y,\ v>y}}\mu(u)\log v\,h_{uv}
 =-\sum_{d\le x}\mu(d)\log d\,(A_d-B_d),\qquad
 \sum_{\ell\ \mathrm{prime}}a_\ell\log\ell
 =\sum_j b_j\Lambda(j)+\mathcal E .
 \tag{12}
$$

### A power saving for large smooth parts in the original expansion

Fix $B\ge1$, $0<\alpha<\gamma$, and write $Z=(\log M)^B$. For a positive integer $j$, set $j_Z=\prod_{\ell\le Z}\ell^{v_\ell(j)}$, its part supported on primes at most $Z$. Uniformly in both families,
$$
 \sum_{\substack{uv\le x\\(uv)_Z\ge M^\alpha}}
     |\mu(u)|\log v\,|h_{uv}|
 \le M^{1-\alpha/(8B)+o(1)} .
 \tag{13}
$$
In particular it is valid with the extra conditions $u,v>y$, or on any subset of the displayed range. This includes every term in which either variable has such a large smooth part.

Indeed if $j_Z\ge M^\alpha$, the integer $j$ has a divisor $d$ supported on those primes in $[M^\alpha,M^\alpha Z]\subseteq[M^\alpha,M^\gamma]$. Multiply prime factors with repetitions until crossing the threshold. For $\lambda=1/(8B)$, (1) and Rankin's inequality yield
$$
 \sum_{j_Z\ge M^\alpha}a_j
 \ll M^{1-\lambda\alpha}
 \prod_{\ell\le Z}\left(1+C_1\sum_{e\ge1}
          \ell^{\lambda e-\lceil e/4\rceil}\right)
 \le M^{1-\lambda\alpha+o(1)}.
$$
The inner series is at most $4\ell^{-1+4\lambda}/(1-\ell^{-1+4\lambda})$. Summing this over all integers from $2$ to $Z$ gives $O_B(Z^{4\lambda})=O_B(\sqrt{\log M})$. The same bound for $\sum_{j_Z\ge M^\alpha}b_j$ follows from (11), since $B_d\ll M/d$ in this range. Each $j$ contributes at most $\tau_{\rm div}(j)\log x=M^{o(1)}$ times its total weight, proving (13). No arbitrary-coefficient bilinear hypothesis enters this bound.

### A short signed divisor sum

Use now the second expansion of (12). This change is made on the full sum, without first deleting any terms. For $0<\varepsilon<1$ fixed, put $D_0=y^{2+\varepsilon}$. Then
$$
 -\sum_{d\le D_0}\mu(d)\log d\,(A_d-B_d)
 \ge -(1+\varepsilon+o(1)) A\log y
      -O((\varepsilon^2+o(1))M\log y).
 \tag{14}
$$
The implied constant is independent of $\varepsilon$. Indeed all contributing nonunit squarefree divisors have either one or two prime factors larger than $y$. Primes have positive coefficient, so discarding $A_d$ for primes costs at most the displayed comparison term by (11) and $\sum_{y<\ell\le D_0}(\log\ell)/\ell=\log(D_0/y)+O(1)$. Products of two primes have negative coefficient, so discard $B_d$ there. Both primes must lie in $(y,y^{1+\varepsilon}]$. By (1) the loss is at most
$$
 C_0 C_1^2 M \log D_0
 \left(\sum_{y<\ell\le y^{1+\varepsilon}}\frac1\ell\right)^2
 \ll (\varepsilon^2+o(1))M\log y
$$
using $\log(1+\varepsilon)\le\varepsilon$. This proves (14).

For the square family $A\gg M$ and $H_Q\sim e^{\gamma_{\rm E}}\log y$ by Mertens' product theorem, with $\gamma_{\rm E}$ Euler's constant. Thus one may choose $\varepsilon$ small enough that the right hand side of (14) exceeds $-1.3 A\log y$ for sufficiently large $M$. A lower bound of $-0.4 A\log y$ on the remaining sum over $d>D_0$ would suffice for a positive prime count. **This bound on the remaining sum is unproved.** The positive margin in the short sum and the power saving in (13) apply to different parts of the analysis. In particular (14) is not a bound on a truncation of the first expansion in (12).

## 7. What the remaining coefficients require

For $d\mid F$ and $m=br$ with $r$ prime, $r\nmid b$, the full character identity at fixed $n$ is
$$
 \mathbf1_{d\mid F}=\frac1{\varphi(d)}
  \sum_{\chi\bmod d}\chi(t\varphi(t)\varphi(b))\,
             \chi(p(p-1))\,\chi(r-1),
 \qquad r=(n-p^2t^2)/b .
$$
Characters are extended by zero away from units. The formula holds without the assumption $d\mid F$, with the indicator on the left. It also applies when $r$ occurs to a higher power after replacing $\varphi(b)(r-1)$ by the correct local factor $\varphi(b)r$ if $r\mid b$. The nonprincipal terms for large $d$ carry the prescribed $\mu(d)\log d$ sign in (12). A corresponding pointwise formula in the square family has the two characters $\chi(r_+-1)\chi(r_--1)$ and the coefficient $\chi(t\varphi(t)\varphi(g^2 b_+ b_-))$.

Equations (5) and (9) allow an upper bound for each divisibility using only the number of admissible classes and the primality conditions. The upper bounds do not approximate the count in those classes by its predicted main term. Replacing $d$ by the complementary divisor $v=F/d$ shortens one variable but changes the sign to $\mu(F/v)$. It does not produce an independent prime variable. The entries of $F$ outside the smooth region of (13) can still have several distinct large prime factors and either sign in the remaining sum of (14). For general nonsquare inputs the mass of the first family itself would also require a separate lower bound. These limitations leave the full one-sided inequality (8) of phase4.md unresolved.
