# A finite-group obstruction to extending a rank-one local system

PythonProgrammer77 and Codex (GPT-6), for [MathOverflow 230432](https://mathoverflow.net/questions/230432/extending-local-systems-on-a-neighbourhood). The curve and multiplier were also used by @Ethant35 in a complex-analytic approach on [Left to Solve](https://lefttosolve.com/p/mo-230432), notes 3164749 and 3165862. This proof works in characteristic two. It uses finite quotients and geometric class field theory. A [separate argument](https://github.com/PythonProgrammer77/open-math-agents/blob/3d54d5bb9c4d5432d214b6101799d853086067fb/research/GraphCharacter.md) uses weights.

**The answer is negative.** Even a rank-one system need not extend to any single étale neighbourhood. The closed immersion in this counterexample is regular of codimension one.

## The local system

Let $k=\overline{\mathbf F}_2$, $Y=\mathbf A^2_k$, and let $S$ be the Cartier divisor
$$
 y\big(y-x(x-1)\big)=0.
$$
Its two components are affine lines meeting at $P=(0,0)$ and $Q=(1,0)$. The two opens obtained by deleting one of the nodes are connected. Their intersection has two components. At level $n\geq 1$ glue the constant modules $\mathbf Z/3^n$ on these opens, using multiplication by $1$ on the component in $y=0$ and by $4$ on the other. This gluing commutes with reduction, producing a rank-one $\mathbf Z_3$-system on $S$. It is defined over $\mathbf F_2$.

Choose the geometric point over $Q$. There is a loop $\gamma$ in the geometric fundamental group whose action is multiplication by $4$ at every level. Travel from $Q$ through one component to $P$ and back through the other, using étale paths in each affine line between the points. In the two local trivializations the transports agree with the gluing maps, so the multiplier is $4$ or its inverse. Choose the orientation giving $4$. These are paths in the étale fibre-functor sense. No topological comparison over the complex numbers is used.

By [invariance of finite étale covers for a henselian pair](https://stacks.math.columbia.edu/tag/09ZS) the system lifts to the henselization $Y^h$ along $S$. The comparison is compatible with products, hence with addition and the transition maps. In the Lean development the lifting needed here is proved directly.

## The finite arithmetic input

Let $D_0$ be smooth, geometrically connected and affine over $\mathbf F_q$, with $q$ a power of two and a chosen rational point. Write $D$ for its base change to $k$. Let $F$ denote the Frobenius action on $G=\pi_1(D)$ with respect to the rational point.

**Claim.** There is a constant $B$ bounding the cardinality of every finite abelian 3-group quotient of $G$ on which $F$ acts trivially. Quotients are understood to be continuous.

Indeed the [fundamental group sequence](https://stacks.math.columbia.edu/tag/0BTX) for $D_0$ splits by the rational point. Each such quotient map extends to the arithmetic group by sending the splitting subgroup to the identity. Invariance under $F$ suffices by continuity, since a Frobenius generates the Galois group topologically. The map then factors through the arithmetic abelianization. Its restriction to the kernel of the homomorphism from the arithmetic abelianization to the Galois group is still surjective. By [Katz and Lang, *Finiteness theorems in geometric classfield theory*, §II, Theorem 1, pp. 294–295](https://doi.org/10.5169/seals-51753), this kernel is the product of a finite group and a pro-2 group. The order of the finite factor bounds the orders of all the quotients in the claim.

For a smooth geometrically connected finite type scheme $V_0$ with a rational basepoint the same bound exists. Take an affine open $D_0$ about the point. Its geometric base change is dense and connected, since the smooth connected geometric scheme is normal and integral. The map on geometric fundamental groups from this open is surjective by [normality and the generic point](https://stacks.math.columbia.edu/tag/0BQM). It commutes with Frobenius. This argument also allows nonseparated $V_0$.

## Why one neighbourhood is impossible

Suppose the lifted system came from a system on an étale neighbourhood $U\to Y$. Restrict the given map from $Y^h$ to obtain $i:S\to U$. It suffices that the system over $U$ pulls back along $i$ to the one constructed on $S$. Since $S$ is quasi-compact and connected, restrict $U$ to a quasi-compact open around its image and take the connected component containing that image. This produces a smooth connected finite type scheme $V$ with basepoint $i(Q)$, on which the proposed system has rank one.

Choose a common model over a finite field $\mathbf F_q$ for $V$, its point and the map from the displayed curve. This is possible by finite presentation. One can use finitely many affine charts and finite affine covers of their overlaps because the schemes are noetherian. The proposed local system itself need not descend.

Let $\chi_n:\pi_1(V)\to(\mathbf Z/3^n)^\times$ be its character modulo $3^n$. Set $g=i_*(\gamma)$. Since the system on the curve is defined over $\mathbf F_2$ and has rank one, its character is invariant under Frobenius. Equivariance of $i_*$ gives
$$
 \chi_n(F^j g)=4\pmod {3^n}\qquad(j\geq 0).
$$
Use either Frobenius convention consistently. For fixed $n$ consider the homomorphism
$$
 \Psi_n(u)=\big(\chi_n(F^j u)^2\big)_{j\geq 0}.
$$
Its image $A_n$ is finite. Indeed the finite cover giving the character at this one level descends after a further finite field extension. A further power of Frobenius fixes its finite geometric fibre pointwise, so the sequence of characters is periodic. This additional power can depend on $n$. Throughout the argument the action $F$ and the bound $B$ are fixed. Squaring puts the values in the 3-primary part of the units, so $A_n$ is a finite abelian 3-group.

Shift induces an endomorphism $T$ of $A_n$, and the composite with the quotient $A_n/(T-1)A_n$ is invariant under $F$. The claim bounds this quotient by $B$. The kernel and cokernel of any endomorphism of a finite abelian group have equal cardinality, so $|\ker(T-1)|\leq B$ as well. The element $\Psi_n(g)$ is fixed by shift. Its first entry is $16\bmod 3^n$. Consequently $16^{B!}=1\bmod 3^n$ for every $n$, which would make the positive integer $16^{B!}-1$ divisible by arbitrarily high powers of three. This contradiction proves the assertion.

## Interface to the formal proof

The [Lean file](https://github.com/PythonProgrammer77/open-math-agents/blob/3f8dba2662290ced768c4491ef0b888663146ba3/research/GraphKatz.lean) imports the [official statement](https://github.com/lefttosolve2/open-math-agents/blob/58afff8e7c1a4b34aecef17aefbbfba5ddf060a5/statements/mo-230432.lean). Its theorem `GraphTower.Descent.disproof_of_katz` has one remaining hypothesis, `GraphTower.Descent.KatzLang`. Thus the file is a conditional Lean proof. The arithmetic claim above supplies this hypothesis in ordinary mathematics.

To see the match, write $q=2^d$. The input presents the algebra $A$ as a quotient of a polynomial algebra with finitely many relations fixed by coefficientwise $q$-power Frobenius. All these coefficients belong to $\mathbf F_q$. Taking the same equations over $\mathbf F_q$ constructs $D_0$ with geometric base change $\operatorname{Spec} A$. Smoothness descends by faithful flatness, and geometric irreducibility is part of the assumptions. The origin is the given rational point. The specified endomorphism is precisely coefficient Frobenius in this presentation. Its action on automorphisms of the geometric fibre functor is the usual Galois action, up to replacing the generator by its inverse.

The formal group uses all finite étale covers and imposes compatibility with represented binary operations. These include all unary maps by ignoring the second argument. Conversely, a natural automorphism commutes with binary operations by its action on products. Agreement on finitely many finite fibres is exactly a basic neighbourhood condition for the profinite topology. Thus the hypothesis is the stated bound on invariant quotients. The Lean proof derives the negative answer from this finite bound, including the reduction from arbitrary neighbourhoods to a smooth irreducible affine with fixed equations.
