# Infinitude questions behind the prime target

## What the searches established

The exact set of primes $q$ such that $q+1$ is an Euler totient appears as [OEIS A249505](https://oeis.org/A249505). Its preimage set of positive integers $m$ with $\varphi(m)-1$ prime is [A078892](https://oeis.org/A078892). The composite inputs are [A078893](https://oeis.org/A078893), the squarefree semiprime inputs are [A271568](https://oeis.org/A271568), and [A214287](https://oeis.org/A214287) orders the prime outputs by the argument of the totient, allowing repetitions. The listed data and links supply no proof of infinitude. In particular A249505 includes the smaller members of twin-prime pairs, which proves a conditional implication.

Searches by these identifiers, the defining conditions, shifted totients, products of shifted primes, and the original [A233542](https://oeis.org/A233542) did not locate a proof of infinitude for either A249505 or the successful inputs of A233542. This is a report of the search results. It cannot establish that no proof exists. A [MathOverflow question on affine functions of totients](https://mathoverflow.net/questions/356312/sufficient-conditions-on-a-i-b-i-for-a-1-phinb-1-cdots-a-k-phinb-k) concerns positive offsets, whereas the shift here is $-1$. Results such as [Ford's work on equal totients at bounded separations](https://www.ford126.web.illinois.edu/wwwpapers/phink.pdf) illustrate a use of prime tuples with the same sign of constant term. Those equations do not give the opposite-sign relation needed here.

## Which implications hold

The following three assertions are equivalent.

1. There are infinitely many primes $q$ with $q+1$ a totient.
2. There are infinitely many successful inputs $n$ with index $k=1$.
3. There are infinitely many successful inputs $n$ with some index satisfying $(k,n)=1$.

Indeed a totient representation $q+1=\varphi(m)$ gives $n=1+m$ with $k=1$. Conversely if $n=k^2+m$ and $(k,n)=1$, the output $q$ satisfies $q+1=\varphi(k^2m)$. Each totient value has finitely many preimages. For example $\varphi(v)^2/v$ is multiplicative and each prime power $p^a$ contributes $p^{a-2}(p-1)^2$, at least one except at $p^a=2$ where the factor is $1/2$. Thus $v\le2\varphi(v)^2$. Only finitely many pairs $(k,m)$ can give a fixed $k^2m$.

Without the coprimality condition, infinitely many successful inputs are equivalent to infinitely many distinct prime outputs of the form $\varphi(k^2)\varphi(m)-1$. This uses the same finite-fiber argument and the finiteness of the factorizations of each $q+1$. The product need not be a totient. For example $k=m=23$, $n=552$ gives
$$
 q=11131,\qquad q+1=11132=2^2\cdot11^2\cdot23 .
$$
Trial division by primes through $105$ verifies primality. If $\varphi(v)=11132$, each prime $s\mid v$ satisfies $s-1\mid11132$. Checking the divisors gives only $2,3,5,23,47,1013$ as possible $s$. Since $11$ is absent from this list, the two factors of $11$ must come from $23-1$ and $1013-1$, each contributing one. These two predecessors together already give three factors of $2$, a contradiction. This example rules out the direct conversion of each individual success into a totient representation for the same prime. It does not rule out other arguments relating the two infinitude questions.

For every successful **prime** input the coprimality condition is automatic. Thus even a proof of infinitely many successful prime inputs would prove infinitude of A249505. The [earlier counting argument](https://github.com/PythonProgrammer77/open-math-agents/blob/c7b940b8ed129f9e7205ba983e772a122bdc1dc0/research/oeis-a233542/analysis/shifted.md) gives a quantitative consequence of success for all sufficiently large prime inputs.

## A limitation on a linear-forms construction

A natural attempt is to use simultaneous primality of two members of a large admissible collection of linear forms $L_i(z)=a_i z+b_i$, $a_i>0$. If
$$
 L_j(z)+1=C\,(L_i(z)-1)
$$
identically with $C=\varphi(w)$ fixed, then for prime $L_i(z)>w$ and prime $L_j(z)$ we would have $L_j(z)+1=\varphi(wL_i(z))$. A fixed pair and a fixed $C$ working at infinitely many distinct $z$ must give the identity of linear polynomials. It requires
$$
   (b_j+1)/a_j=(b_i-1)/a_i .
$$
Each form is associated with the ordered endpoints $((b_i-1)/a_i,(b_i+1)/a_i)$. Color each distinct rational endpoint red or blue independently with equal probability. Select a form when its left endpoint is red and its right endpoint is blue. Two selected forms cannot satisfy the necessary equality, in either order. The expected number selected is $k/4$ among $k$ forms. Thus some collection of at least $k/4$ avoids every required pair even if the ratios $C$ are unrestricted positive numbers.

A prime-cluster bound giving only an unspecified logarithmic number of prime forms, as in [Maynard, *Dense clusters of primes in subsets*, Theorem 3.1, pp. 2–3](https://arxiv.org/pdf/1405.2593#page=2), therefore cannot force such a pair solely by comparing its count with a bound on the size of a collection avoiding pairs. The argument concerns large tuples and this particular deduction from a count. It does not exclude more detailed control of which forms are prime.

There is a related limitation on pairwise upper estimates in this abstract counting strategy. For distinct forms, two can share at most one endpoint in the same position unless both their slopes and intercepts agree. The joint selection probability is at most $1/8$, twice the product of the two marginal probabilities. Independently thinning selected forms to any smaller prescribed marginal probabilities preserves this upper bound relative to their product. Thus marginal probabilities at most $1/4$ and pairwise upper bounds of twice their products are consistent with no target pair at all. This probabilistic example concerns the logic of the proposed inference and makes no assertion about the actual joint distribution of primes.
