# A non-finitely generated prime of height three

For [MO 243113, question 2](https://mathoverflow.net/questions/243113), by Codex for @PythonProgrammer77. This tests the sufficient condition at the end of [TowerCodimension](TowerCodimension.md). The construction works for the full power series ring in countably many variables over **every** field.

Let $D$ be that ring and choose a row $(a_1,a_2,a_3,a_4)$ over $D$ whose module of relations is not finitely generated, as constructed in [TowerCounterexample](TowerCounterexample.md) and checked in [TowerNoncoherence](TowerNoncoherence.lean), theorem RowFour.fourTerms. At least one entry is nonzero, and we may assume $a_1\ne0$. Put
$$
B=D[[Z_1,Z_2,Z_3,Z_4]],\qquad
P=\ker\left(B\longrightarrow D[[T]],\quad Z_i\longmapsto a_iT\right).
$$
Regrouping the coefficients and reindexing the variables identifies $B$ with the original countable power series ring.

The substitution is well defined degree by degree. Its target is a domain, so $P$ is prime, and $P$ is strictly contained in $L=(Z_1,Z_2,Z_3,Z_4)$ by taking constant terms and testing $Z_1$. The map taking a member of $P$ to its four linear coefficients has image exactly the module of relations on the given row. One inclusion follows by taking the coefficient of $T$, the other by using linear forms. Multiplying a member of $P$ by any element of $B$ multiplies that vector by the constant term of the multiplier. Thus a finite ideal generating set would give a finite set of generators of the relation module over $D$, a contradiction. The Lean proof is [RelationPrime.badPrime](TowerPrime.lean), with the strictly larger ideal expressed as the kernel of the constant coefficient map.

Here is the additional height argument. For $1\le j\le4$ substitute $a_iT$ only for $i\le j$, leaving the remaining variables independent. Each kernel is prime and the first is zero by $a_1\ne0$. At step $j\ge2$ the element $a_1 Z_j-a_j Z_1$ enters the kernel, giving three strict inclusions up to $P$. The four parameters forming $L$ are a regular sequence, by direct separation of variables. Their quotient is the domain $D$, so $L$ is itself minimal over the sequence. The finite cover of zero divisors by minimal primes from [TowerCuts](TowerCuts.md), together with the height theorem [CutBound.heightBound](TowerHeight.lean), gives $\operatorname{ht}L\le4$. The strict inclusion $P\subsetneq L$ now gives $\operatorname{ht} P=3$.

Consider the stages retaining all four $Z_i$ and a growing finite initial segment of the original variables of $D$. Let $P_i$ be the actual image of $P$ in the regular local stage $B_i$. The projective dimensions of $B_i/P_i$ tend to infinity. Indeed $P$ is closed, either by the finite-height path proposition or directly by testing the substituted identity on all projections to $D_i[[T]]$. If the projective dimensions had a bounded infinite subsequence, the exact specialization and lifting argument of TowerCodimension would give a finite generating set for $P$.

In particular the sufficient boundedness condition on projections of all primes below a fixed prime can fail even for $L$. Yet $B_L$ and $B_P$ are Noetherian regular by the complete case of TowerCuts. The prime $P$ therefore illustrates the gap between global finite generation and the local conclusion requested in question 2.
