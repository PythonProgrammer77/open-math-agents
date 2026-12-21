# How much of the counting problem can be removed?

For $n>5$ and $1\le k\le M=\lfloor\sqrt{n-1}\rfloor$ set $m=n-k^2$ and
$F=F_n(k)=k\varphi(k)\varphi(m)-1$. All counts include multiplicities of indices. Write $A$ for the number with $F$ prime. We have $F\ge1$ and $F$ odd since at least one totient argument exceeds two. Let $p=P^-(F)$ when $F>1$.

## Exact comparisons

In the [earlier R2](https://github.com/PythonProgrammer77/open-math-agents/blob/c7b940b8ed129f9e7205ba983e772a122bdc1dc0/research/oeis-a233542/reductions/oeis-a233542.R2.lean) one counts $S$ indices with $2\le F<2p^2$, and $T$ with $F=pq$ for primes $p\le q<2p$. A surviving composite has $q<2p\le p^2$, whereas each prime factor of $q$ is at least $p$, so $q$ is prime. Every prime passes the test. Consequently $A=S-T$.

For a more general comparison, take the interior $I$ of indices with $k\ge2,m\ge3,F>1$. Write $E$ for the indices outside $I$ with $F>1$. There are at most two such indices since consecutive positive squares differ by at least three. Neither a square output nor two equal prime factors are possible on $I$ because $F\equiv3\bmod4$.

Choose $c_k=F^{\alpha_k}$ with $1/3\le\alpha_k<1/2$ independently at each index, $z_k=\lfloor c_k\rfloor$. More generally any $1\le z_k<F<(z_k+1)^3$ works. Put $U=\{k\in I:P^-(F)>z_k\}$. For arbitrary nonnegative weights the exact identity is

$$
\sum_{k:F_n(k)\ {\rm prime}}w_k
=\sum_{\substack{k\in E\\F_n(k)\ {\rm prime}}}w_k
 +\sum_{k\in U}w_k
 -\sum_{\substack{r\ {\rm prime}\\r\equiv1\bmod4}}
       \sum_{\substack{k\in U\\ r\mid F_n(k)\\z_k<r,\ z_k r<F_n(k)}}w_k.
\tag{1}
$$

Indeed three prime factors counted with multiplicity would give $F\ge(z_k+1)^3$. A surviving composite thus has exactly two prime factors, one in each odd residue class modulo 4. The marked factor is unique whether it is the smaller or the larger one. For $r\mid F$, the last two inequalities say exactly $c_k<r<F/c_k$ because $F/r$ is integral. In particular equality at the lower cutoff is excluded, including the prime cube case. Every prime on $I$ survives and contributes no marked divisor. These pointwise statements prove (1) by a finite rearrangement. The [Lean proof](../lean/Variable233.lean) gives the weighted identity before rearrangement for natural-number weights. The pointwise proof works also for real weights. The R2 cutoff is $c_k=\sqrt{F/2}$, which satisfies $c_k^3\ge F$ for $F\ge8$. For smaller interior outputs $3,7$ are the only possibilities and both are prime.

The outer sum can be subdivided into $2^i\le r<2^{i+1}$, the inner sum into $2^a\le k<2^{a+1}$, and one can further sort by the largest prime of $m$. Each marked pair belongs to exactly one box. If $m=vt$ with $t$ prime and $t\nmid v$, each term requires $t\equiv 1+(k\varphi(k)\varphi(v))^{-1}\bmod r$ with invertible coefficient. This permits genuine progress when averaging over inputs, as in [the switched sieve](chen.md). With $n$ fixed, $t=(n-k^2)/v$ must also be prime and the residue varies with $k,v$. No independent prime variable remains for that argument.

A precise limitation of moving the cutoff follows from (1). Changing $z_k$ from one admissible value to another changes the two interior counts by exactly the same weighted amount. Averaging the choices or taking a difference between levels with constant weights cannot create more prime mass. If the weights vary with the cutoff then the result after averaging is the prime sum with the averaged weights. One needs an inequality sensitive to how those weights select primes. A budget depending on $b=\lfloor M/\lfloor\log_2 n\rfloor\rfloor$ alone fails for the cube choice, even on the interior. At $n=46565$ the marked count is 53, while at $46052$ the survivor count is 43, and $b=14$ for both. See the [factorizations](../compute/slice.cert.log).

## A narrow additive window and its error

Put $L=\lfloor\log_2 n\rfloor$, $G=\lfloor\log_2 L\rfloor$ with base-two logarithms in this section. Set $b_j=\lfloor Mj/(LG)\rfloor$, and let

* $S_j$ count $2\le F<p(p+2j)$,
* $C_j$ count indices admitting $F+h^2=t^2$, $0\le h<j$, $t\ge h+2$.

The [submitted R3 proof](../reductions/oeis-a233542.R3.lean) uses $S_j>b_j$ for some allowed $j$, and $C_j\le b_j$ for every allowed $j$. For $n\le8192$ only $j=0$ is allowed and $S_0=A$, covered by the [earlier certificate and new bridge](../lean/Conclusion233.lean). Otherwise $3\le j\le G$. A composite survivor has $F=pq$ with $p\le q<p+2j$. Its factors are odd, so $h=(q-p)/2$ and $t=p+h$ qualify. This proof allows a composite cofactor. Conversely $F=(t-h)(t+h)$ in the square test is always composite, although its least prime factor may be smaller than $t-h$. Thus, writing $U_j$ and $D_j$ for the two sets,

$$
 A=|U_j\setminus D_j|,\qquad S_j-C_j\le A\le S_j.
\tag{2}
$$

Counting the intersection instead of all of $D_j$ gives an exact coupled comparison. At $11700$, for example, $S_3=A=30$ and $C_3=8$. The eight square indices are all outside $U_3$.

**Uniform upper bound.** For all sufficiently large $n$, uniformly over $3\le j\le G$,

$$
 C_j\ll 1+ M\exp(-c(\log M)^{1/3})
       +\frac{M G\log^3(3G)}{\log^{3/2}(2M)}
       =o\left(\frac M{LG}\right).
\tag{3}
$$

Here $\log$ without a base is natural. For even $h$, $F+h^2$ is $3\bmod4$ except at the two possible boundary indices. For $h=1$ the [square-product bound](square.md) applies. It controls the square divisor of $k\varphi(k)$ and confines the remaining $k$ to short intervals in fixed residue classes. For $h\ge2$ use the [character bound](../compute/character.md) with $H=G$. In this case $h^2-1$ is nonsquare and must be a square modulo all prime divisors of $\varphi(k)$. This restricts the prime divisors of $k$ even after dropping the dependence on $m$. The last equality in (3) follows from $L=O(\log M)$ and $G=O(\log\log M)$. Together the estimates give **R3.H2 for every sufficiently large input**, on paper. The formal statement asks for every $n>8192$. The argument gives no explicit starting point here.

At level three all interior composite survivors have gap two. The other possible gaps zero and four would give $F\equiv1\bmod4$. Thus in fact
$0\le S_3-A\le C_3\ll 1+M\exp(-c(\log M)^{1/3})$.
On the other hand $C_3$ is unbounded even on square inputs by [the Lean construction](../lean/Family233.lean). [A quantitative construction](../compute/square-families.md) supplies a lower bound on an infinite sequence of inputs.

For $j>3$, $b_j-b_3\ge\lfloor M/(LG)\rfloor$, while $0\le S_j-S_3\le C_j$. Hence eventually, if any level satisfies the lower bound, level three does. From (2) and (3), the large-input part of this stronger route requires

$$
 S_3>\left\lfloor\frac{3M}{LG}\right\rfloor .
\tag{4}
$$

This would already force $A\ge(3-o(1))M/(LG)$, far more than mere existence. Nothing here shows that (4) is necessary for Sun's conjecture. The saving in (3) controls a much narrower band than the full R2 window $q<2p$. No bound of this quality for the full window at fixed $n$ has been obtained.

## Propagation and the remaining gap

For odd $m$ the equality $\varphi(2m)=\varphi(m)$ transports the output at index $k$ from $n$ to $2n-k^2$. Conversely for $m\equiv2\bmod4$ a failed $k$ at a minimal counterexample also fails at $(n+k^2)/2<n$. Different $k$ give distinct smaller inputs. Minimality requires some successful index at each smaller input, so it is compatible with every transported failure. Scaling by $r^2$ for $r\mid n$ prime preserves square products by [the scaling identity](../compute/square-families.md). Prime outputs need not survive. At $n=6,k=1$ the output is 3, and at $n=24,k=2$ it is 15. These relations do not propagate a counterexample to a set of positive density.

After the kernel certificate through 100000, the exact remaining assertion is $S(n)>T(n)$ for every $n>100000$, equivalently positivity in (1) with unit weights, or nonemptiness of $U_3\setminus D_3$. There is no proven estimate controlling this sign uniformly. A sufficient analytic alternative for large inputs is the one-sided signed inequality (8) in [the weighted comparison](phase4.md), applied to a restricted set with higher powers removed. It still requires uniform cancellation and an effective finite bridge. The [positive-proportion result](chen.md) both averages over $n$ and permits products of two primes. Its surviving two-prime products have widely separated factors, so they do not generally survive either of the narrow windows.

