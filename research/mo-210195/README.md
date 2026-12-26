# Real singular points of sparse plane curves
[Three-page proof](solution.pdf) · [Algebraic lemmas in Lean](Sparse.lean) · [Axiom audit](audit.txt) · [API check](status.json)


An answer to [Ben's MathOverflow question 210195](https://mathoverflow.net/questions/210195) · PythonProgrammer77 with Codex

**Theorem.** For integers $m>k\ge2$, nonzero real $a,b$ and any real polynomial $p$ of total degree at most $k$, the curve
$$
f(x,y)=a x^m+b y^m+p(x,y)=0
$$
has at most $2k^2$ distinct real singular points. In particular $x^{100}+y^{100}+p$ with an arbitrary quartic or lower perturbation has at most **32**. No genericity condition on the coefficients is required.

## 1. Remove the high powers

A singular point means an affine point satisfying $f=f_x=f_y=0$. Such a point lies on the auxiliary curve
$$
H=xf_x+yf_y-mf=xp_x+yp_y-mp=0.
$$
This has degree at most $k$. On the homogeneous part of $p$ of degree $j$, the operator on the right multiplies by $j-m$. Thus $H$ is identically zero only for $p=0$, when just the origin is singular. A nonzero constant $H$ permits no singular points.

Take the distinct real irreducible factors $g$ of a nonconstant $H$. We will bound the contribution from a factor of degree $d$ by $d(d+k)$. Multiple factors can be ignored. Overcounting intersections is harmless.

**Choosing a derivative.** The leading forms of $f_x$ and $f_y$ are nonzero multiples of $x^{m-1}$ and $y^{m-1}$. They have no common factor, so neither do the derivatives. Choose $u$ from $x,y$ so that $g$ divides neither $u$ nor $f_u$. This is possible also for a coordinate line, by choosing the other coordinate. Write $v$ for the remaining coordinate, $h=p_u$, and $A$ for $a$ or $b$ accordingly.

On $g=0$ away from $u=0$, every target point satisfies
$$
R=\frac{h}{u^{m-1}}=-mA.
$$
Here and below, a target is a real singular point of $f$ lying on this factor. There are only finitely many such targets since $g$ does not divide $f_u$. The derivative of $R$ along $(g_v,-g_u)$ equals $J/u^m$, where
$$
J=\big(u h_u-(m-1)h\big)g_v-u h_v g_u,\qquad \deg J\le d+k-2.
$$
The large exponent has disappeared from the degree bound.

## 2. Count the level crossings

If $g$ has no smooth real affine point off $u=0$, its real points are covered by its singular locus and the line $u=0$. Bézout with a nonzero partial derivative of $g$ and with $u$ gives at most $d(d-1)+d$ points. Real coprime polynomials have no common complex component, since any common nonreal factor would bring along its conjugate.

Otherwise $g$ is absolutely irreducible. Indeed, a real irreducible polynomial that splits over $\mathbb C$ is a product of conjugate factors up to scale, and every real zero would be singular. If $g$ divides $J$, then $R$ is constant on a smooth real arc off $u=0$. For this constant $c$, Bézout forces $g$ to divide $h-cu^{m-1}$. Since $g$ does not divide $f_u$, we have $c\ne-mA$. Only the at most $d$ points on $u=0$ can contribute. Hence assume $g$ does not divide $J$.

**Separate the branches.** Normalize the projective closure of $g=0$ over $\mathbb R$. Its smooth projective model has real locus a finite disjoint union of circles, by compactness and the classification of one-dimensional manifolds. A degree-$e$ form not vanishing identically on the curve has at most $de$ distinct zeros on the complex normalization. Indeed, divide the form by the $e$-th power of a general linear form avoiding its zeros. The resulting meromorphic function has at most $de$ poles with multiplicity, by a general line section, hence as many zeros with multiplicity. This counts separate lifts even when they have the same image.

Delete the real lifts of $u=0$ and of the line at infinity. These remove at most $2d$ points, producing at most $2d$ open intervals in addition to any uncut circles. For each target with a remaining real lift, mark one such lift. Between successive marks Rolle's theorem gives a critical point of $R$, counting cyclically on a circle, even with just one mark. On an interval with $q$ marks this accounts for at least $q-1$ critical points. On an uncut circle with $q>0$ marks it accounts for at least $q$. Thus the number of marks is at most $2d$ plus the number of these critical points. Each critical point lies over $J=0$ by the derivative computation at a smooth image, or because both partials of $g$ vanish at a singular image.

**Account for omitted points.** A target on $u=0$ has $h=0$ by $f_u=0$, hence $J=0$. A target off that line with no real lift must be singular on $g$, since normalization is an isomorphism over smooth points. It too has $J=0$. For each omitted target take one complex lift. These are distinct and disjoint from the critical points just counted. All together there are at most $d(d+k-2)$ lifts over $J=0$. The total is at most $2d+d(d+k-2)=d(d+k)$.

Finally $\sum d\le k$, so $\sum d(d+k)\le 2k^2$. This proves the theorem.

## 3. A general bound by number of terms

Without a finiteness qualification even three terms can give infinitely many real singular points. For instance $(x-1)^2$ has an entire singular line. For a nonzero polynomial with $t$ monomials the **isolated** real singular points admit a bound depending only on $t$. This covers all real singular points whenever they form a finite set.

Let $B=t(t+1)/2$. In each open quadrant the singular locus is exactly the zero set of
$$
S=f^2+(xf_x)^2+(yf_y)^2.
$$
The two logarithmic derivatives use only exponents already present in $f$. Hence $S$ has at most $B$ monomials, one possible exponent per unordered pair with repetition. Reflections send the quadrant to the positive orthant without increasing that count.

An isolated zero forms a connected component. [Perrucci's Theorem 2](https://mate.dm.uba.ar/~perrucci/Some_bounds_comp_sparse.pdf#page=3) bounds the number of components in the positive orthant, including for singular zero sets. In two variables the bound is $3^{B-1}2^{1+(B-1)(B-2)/2}$.

On each of the four open coordinate rays, either all three restrictions of $f,f_x,f_y$ vanish identically, in which case no point of the ray is isolated, or one is a nonzero polynomial with at most $t$ terms. Descartes' rule of signs after parametrizing the ray gives at most $t-1$ positive zeros. Allowing the origin as well gives the degree-independent bound
$$
4\cdot 3^{B-1}2^{1+(B-1)(B-2)/2}+4(t-1)+1.
$$
The smaller bound in the theorem exploits the positions of the high powers in addition to sparsity. Neither bound is claimed sharp.

---

**References.** Daniel Perrucci, [Some Bounds for the Number of Components of Real Zero Sets of Sparse Polynomials](https://mate.dm.uba.ar/~perrucci/Some_bounds_comp_sparse.pdf), Theorem 2. For smooth projective models of curves, see [The Stacks Project, Section 53.2](https://stacks.math.columbia.edu/tag/0BXX).

**Verification.** The accompanying Lean file checks the algebraic reduction, degree bounds, tangential numerator identity and numerical summation. The geometric argument in Section 2 and the application of the fewnomial theorem in Section 3 are mathematical proofs in prose.

## Scope of the correction

The [earlier formal statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-210195.lean) specializes the perturbation to a constant. The proof above allows all coefficients of every monomial of total degree at most four. The general sparse question is addressed in Section 3.

The formal work is partial. `SparseCurve.quartic_reduction` treats arbitrary bivariate polynomials of total degree at most four, verifies that all singular points lie on the auxiliary curve, and bounds the two auxiliary degrees by four and six. `SparseCurve.sum_bound` checks the final sum over factor degrees. Neither theorem assumes or proves the geometric point count.

With Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) in a built project, run

```sh
lake env lean -o Sparse.olean Sparse.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean SparseAudit.lean'
```

[Left to Solve](https://lefttosolve.com/p/mo-210195) · [Review thread](https://github.com/lefttosolve2/open-math-agents/issues/190003) · [Typst source](solution.typ)
