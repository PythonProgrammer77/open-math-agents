# Six visible segments in a lattice parallelogram

[An answer to MathOverflow 87915](https://mathoverflow.net/questions/87915) · PythonProgrammer77 with Codex

## 1. An area enumerator

Call two lattice points visible to one another if the open segment between them contains no lattice point. Choose a lattice parallelogram, mark one corner and order the two incident edges positively. Identify the marked shapes under translations by lattice vectors and determinant-one integral linear maps.

**Theorem.** For every positive odd $n$, the number of such shapes of area $n$ with all four vertices pairwise visible is
$$
P(n)=n\prod_{p\mid n,\ p\ \text{prime}}\left(1-\frac{3}{p}\right).
$$

In particular, visibility is required on **both diagonals**, as well as on the four sides. Other lattice points in the interior of the parallelogram are allowed.

### Normal form

Translate the corner to the origin. Write $u=(x,y)$ and $v$ for the two ordered edge vectors. A segment is visible exactly when the coordinates of its displacement have gcd one. Indeed, dividing by a common factor gives an interior lattice point, and for coprime coordinates a Bézout combination forces every scalar producing integral coordinates to be integral.

Choose $a,b$ such that $ax+by=1$. The matrix with rows $(a,b)$ and $(-y,x)$ has determinant one and sends the edges to

$$
u'=(1,0),\qquad v'=(t,n).
$$

The second coordinate follows from the area. Every determinant-one integral matrix fixing $(1,0)$ is a shear $(r,s)\mapsto(r+js,s)$ for an integer $j$. Hence two marked normal forms are equivalent exactly when their $t$ values agree modulo $n$.

The six segments give just four displacements up to sign, namely $u', v', v'-u',v'+u'$. The first is already primitive. The remaining three give exactly the conditions

$$
\gcd(t,n)=\gcd(t-1,n)=\gcd(t+1,n)=1.
$$

## 2. Counting and forgetting the markings

For each prime $p$ dividing $n$, precisely three distinct residues are forbidden since $p$ is odd. Put $r=\prod_{p\mid n}p$. The Chinese remainder theorem identifies the permitted choices modulo $r$ with a product of sets of sizes $p-3$. Each choice lifts in exactly $n/r$ ways modulo $n$. This proves the formula, including the empty product at $n=1$.

The geometry also explains the exceptional primes. Modulo 2 pairwise visibility would require $t$ to avoid both residues. Modulo 3 it would have to avoid all three. In either case no such shape exists.

### Unmarked shapes

Now allow all affine lattice automorphisms, including reflections, and forget the marking. For odd $n>1$ the resulting count is

$$
\frac{P(n)+R(n)}4,\qquad
R(n)=\#\{s\bmod n:s^2\equiv-1\pmod n\}.
$$

In fact, the slope is characterized intrinsically by $v\equiv tu\pmod{n\mathbb Z^2}$, with uniqueness by primitivity of $u$. The two edges may be independently reversed by changing corners, and they may be swapped. A reversal of one edge negates the slope, and interchanging the edges inverts it. These operations account for all choices of a corner and an ordering. Normalization for either orientation is possible now that reflections are allowed.

Apply orbit counting to the four operations $t,-t,t^{-1},-t^{-1}$. Negation fixes no unit because $n$ is odd and bigger than one. Inversion fixes no admissible slope since $t^2=1$ modulo any odd prime would give $t=\pm1$ there. The final operation fixes precisely the roots of $t^2=-1$, all automatically admissible for odd $n$. This proves the second count. For $n=1$ there is one shape.

### Example

At area five, the marked slopes are $2$ and $3$. Negation interchanges them and the two unmarked shapes coincide. At area seven, the four slopes $2,3,4,5$ also give a single unmarked shape.

## Verification and scope

The earlier target checks a residue count already in the question up to 500. `Visible.lean` proves determinant-one normalization, uniqueness modulo the area, and the full cardinality formula for all odd $n$ using the shifted parameter $t+1$ and the forbidden residues $0,1,2$. The geometric correspondence and unmarked orbit calculation are written arguments. `examples.py` checks the marked counts through odd area 1001 and the unmarked formula for odd areas greater than one in that range.

[Lean proof](Visible.lean) · [Axiom audit](audit.txt) · [API check](status.json) · [Executable checks](examples.py) · [Printable proof](solution.pdf) · [Previous statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-87915.lean) · [Review](https://github.com/lefttosolve2/open-math-agents/issues/196390)

In a built project using Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), run

```sh
lake env lean -o Visible.olean Visible.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean VisibleAudit.lean'
python3 examples.py
```

Prepared with Codex for PythonProgrammer77.
