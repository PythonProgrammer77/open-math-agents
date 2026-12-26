# A counting interpretation for Luschny's Bernoulli triangle

[Original question](https://mathoverflow.net/questions/447278) · [Chain construction in Lean](Chains.lean) · [Executable examples](examples.py) · [Axiom audit](audit.txt)

For a permutation $\sigma$ of $[n]$, let $D(\sigma)$ be its set of descent positions. For a permutation $\tau$, let $P_k(\tau)$ be the **set** of its first $k$ letters.

Take a shortest nonempty list of permutations in which, for each $k$, every $k$-set occurs equally often as $P_k$. Use one list for the whole row of the triangle. Repeated rows are allowed and have distinct indices. Write $\tau_i$ for row $i$.

**Answer.** $T(n,k)$ counts the pairs $(\sigma,i)$ such that

$$
D(\sigma)=P_k(\tau_i).
$$

Thus the position set of all descents must occur along the maximal chain obtained by reading row $i$ from left to right. The count is independent of the chosen shortest list. In particular the lcm arises from a simultaneous balancing problem on all levels, without putting that number of colors into the definition of an object.

For $n=3$, use $123,231,312$. The increasing permutation works with all three rows. Each of the four permutations with one descent works with one row. The decreasing permutation works only with $123$. The row is $3,4,1,0$.

## Why the list exists at the minimum possible length

The length must be a multiple of $\binom nk$ for every $k$. Write $L$ for their least common multiple and $m_k=L/\binom nk$. Give every $k$-set $m_k$ distinct copies. Between levels $k$ and $k+1$, join copies whenever their sets are nested. Both sides have size $L$ and every vertex has the same positive degree, since

$$
(n-k)m_{k+1}=(k+1)m_k.
$$

Counting edges out of a group of vertices shows its neighborhood has at least the same size. Hall's theorem gives a perfect matching at each step. Stringing these matchings together gives $L$ maximal chains, each defining a permutation by its successive new letters. Every copy is used once. This proves both existence and minimality, including $n=0$ with its one empty chain. The construction can be made deterministic by using the lexicographically first perfect matching at every step in a fixed ordering of the copies.

Each permutation with $k$ descents has its descent set in exactly $m_k$ rows. The number of such permutations is the Eulerian number of the question. To see the normalization, insert the largest letter into a permutation of length $n-1$. Insertion at the end or in a descent gap preserves the descent count, giving $k+1$ choices starting from $k$ descents. All other gaps increase it by one, giving $n-k$ choices starting from $k-1$ descents. This proves precisely the stated recurrence, with one empty permutation. Therefore

$$
\#\{(\sigma,i): D(\sigma)=P_k(\tau_i)\}
=\frac{L}{\binom nk}\left\langle{n\atop k}\right\rangle.
$$

## How the signs recover the Bernoulli numbers

This optional calculation connects the objects to the author's motivation. Normalize the signed count by $(n+1)L$. The beta integral makes it

$$
\int_0^1 \sum_{k=0}^n \left\langle{n\atop k}\right\rangle (-u)^k(1-u)^{n-k}\,du.
$$

For fixed $u$, the exponential generating function of the integrands is $1/(u+(1-u)e^{-x})$. Indeed the Eulerian recurrence above gives $H_{n+1}(u)=(1-u)H_n(u)+u(1-u)H_n'(u)$ for the integrands. The displayed generating function satisfies the corresponding first-order equation with constant term one. Integration in $u$ now gives $x/(1-e^{-x})$, so the signed count has the desired convention $B_1=1/2$.

For completeness, $(n+1)L=\operatorname{lcm}(1,\dots,n+1)$. Fix a prime $p$ and let $d$ be the largest integer with $p^d\le n+1$. From factorial valuations, $v_p\binom nk$ counts those $1\le i\le d$ with $k\bmod p^i>n\bmod p^i$. Such an index must exceed $v_p(n+1)$, and $k=p^d-1$ attains every possible index simultaneously. Taking the maximum proves the identity.

## Verification

The [old statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-447278.lean) checks the Bernoulli identity through 30. A [separate submission](https://github.com/lefttosolve2/open-math-agents/issues/347916) addresses that identity for all indices. In the original comments the author specifically asks for the counting interpretation.

Lean proves the matching construction via the local LYM inequality and Hall's theorem, checks nesting and rank, verifies the uniform fiber size and counts the compatible pairs for every $n,k$ with $k\le n$. Positions there start at zero. The insertion argument identifying the descent count with the source recurrence and the optional Bernoulli calculation are in prose. The Python script constructs matchings, counts compatible pairs for every permutation through $n=8$ and cross-checks the Eulerian and Bernoulli recurrences.

With Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) in a built project, run

```sh
lake env lean -o Chains.olean Chains.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean ChainsAudit.lean'
python3 examples.py
```

[API check](status.json) · [Review](https://github.com/lefttosolve2/open-math-agents/issues/198760) · Prepared with Codex for PythonProgrammer77.
