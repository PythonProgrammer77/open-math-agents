# Two Catalan triangles, plane trees and connected heaps

[Original question](https://mathoverflow.net/questions/453695) · [Left to Solve](https://lefttosolve.com/p/mo-453695) · [Lean proof of the composition formulas](Animals.lean) · [Exact checks](examples.py)

Both identities hold for every $N\ge1$. The second recurrence counts connected heaps of dimers by the number in the leftmost column. This gives a short finite formula as well as a derivation of the generating function for [A059715](https://oeis.org/A059715).

## A common finite formula

For a composition $r=(r_1,\ldots,r_k)$ of $N$ into positive parts, put

$$
W_d(r)=\prod_{i=1}^{k-1}\binom{r_i+r_{i+1}+d-2}{r_{i+1}}.
$$

Use the empty product one. For $d=1,2$ we have

$$
L_d(N-1,j)=\sum_{\substack{r\models N\\r_1=j+1}} W_d(r),
\qquad
a_d(N)=\sum_{r\models N}W_d(r).
$$

For the entry formula, a one-part composition gives the specified diagonal value. Otherwise put $r_2=p+1$. Deleting the first part leaves a composition of $N-j-1$ beginning with $p+1$. Its weight must be multiplied by $\binom{j+p+d}{p+1}$, exactly the recurrence. This proves the entry formula by induction. It remains to identify the row sums.

**First triangle.** Take a rooted ordered tree with $N$ edges. Write $r_i$ for the number of vertices at positive depth $i$. The root has $r_1$ children. At each subsequent step split $r_{i+1}$ children among the $r_i$ ordered parents by a weak composition. This gives $\binom{r_i+r_{i+1}-1}{r_{i+1}}$ possibilities. These data reconstruct the tree, so the first sum counts plane trees with $N$ edges. Their generating series $C$ including the single vertex satisfies $C=1/(1-xC)$ by the ordered list of children. The coefficients are the Catalan numbers.

**Second triangle.** Use the correspondence of Bousquet-Mélou and Rechnitzer between triangular-lattice multi-directed animals and general connected heaps of dimers, with one dimer per cell. See [Lattice animals and heaps of dimers](https://doi.org/10.1016/S0012-365X(02)00352-7), Section 2.3 and Propositions 3 and 7 in the [authors' version](https://www.labri.fr/perso/bousquet/Articles/Klarner/article.ps.gz). We give the counting argument from here.

Record a heap by a word of dimer positions, identifying words under swaps of consecutive letters whose positions differ by at least two. Equal and neighboring positions interact. A connected nonempty heap, up to translation, uses precisely the positions $1,\ldots,k$ for some $k$. Let position $i$ occur $r_i$ times. Each neighboring pair has a binary interleaving with $\binom{r_i+r_{i+1}}{r_{i+1}}$ choices.

These interleavings are independent and complete. Given a word on positions through $i$, insert copies of $i+1$ into the gaps between successive copies of $i$, including the initial and terminal gaps, according to the next binary interleaving. Inside each gap the copies commute with all older letters there. Conversely, after deleting the last position its interleaving tells exactly how many copies to restore in every gap. Inductively, this gives a unique heap. More explicitly, any swap relating two shorter representatives lifts after moving new letters out of the way inside their gaps. If the swap involves $i$, the other letter commutes with $i+1$ and can pass the inserted copies. Thus the product $W_2$ counts exactly these heaps, proving the second identity.

## Deriving the generating function

Write $A(x)=\sum_{N\ge1}a_2(N)x^N$. With $q=x(1+q)^2$ and $q(0)=0$, the result is

$$
A(x)=\frac{q}{(1-q)\left(1-\displaystyle\sum_{j\ge1}
\frac{q^{j+1}}{1-(1+q)q^j}\right)}.
$$

Here is a derivation from the composition model. Let $C_k$ count heaps using all $k$ positions, with $C_0=1$, and $H_k$ count arbitrary heaps on those positions, including the empty heap. Both series use $x$ per dimer. For $C(y)=\sum C_k y^k$ and $H(y)=\sum H_k y^k$, splitting at the first unused position gives

$$
H(y)=C(y)+yC(y)H(y),\qquad A(x)=C(1)-1.
$$

In fact $H_k=1/F_k$ with $F_0=1$, $F_1=1-x$ and $F_k=F_{k-1}-xF_{k-2}$. To see this, weight a heap by the signed sum over subsets of its minimal dimers. Only the empty heap survives cancellation. Such a marked subset can equally be chosen first as a set of nonneighboring positions, then followed by any heap. The signed generating polynomial of these sets is $F_k$ by considering the last position. Hence $F_k H_k=1$.

Solving the two-term recurrence and expanding geometrically yields

$$
H_k=\frac{(1-q)(1+q)^{k+1}}{1-q^{k+2}},\qquad
H(y)=(1-q^2)\sum_{j\ge0}\frac{q^{2j}}{1-y(1+q)q^j}.
$$

To substitute $y=1$ rigorously, put $D=1-y(1+q)$ and $B=DH$. Separating the $j=0$ term shows $B\in\mathbb Q[y][[q]]$. This also holds for $C$ since a full heap of width $k$ has at least $k$ dimers. Thus $C(D+yB)=B$ can be evaluated at $y=1$ even though the initial width sum for $H$ cannot. This gives

$$
A(x)=\frac{q}{B(1)-q},
\qquad B(1)=(1-q^2)\left(1-q\sum_{j\ge1}\frac{q^{2j}}{1-(1+q)q^j}\right).
$$

Use $(1+q)q^j/(1-(1+q)q^j)=1/(1-(1+q)q^j)-1$ to obtain the stated formula. It agrees with the published connected-heap series.

## Verification

The [old declaration](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-453695.lean) treats only the first triangle. `AnimalRows.entries` and `closed_sum` prove the composition formulas for the general recurrence. `second_triangle` identifies the omitted row sum with the cardinality of composition data carrying a shuffle at each interface. The interpretation of those records, the plane-tree count and the generating-function derivation are in prose. This is a proof of the recurrence's identification with a known sequence. The animal–heap correspondence and the final generating function are established literature.

With Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) in a built project, run

```sh
lake env lean -o Animals.olean Animals.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean AnimalsAudit.lean'
python3 examples.py
```

The Python script checks both recursions against Catalan numbers and the generating function through size 100 and directly sums compositions through size 15.

[API check](status.json) · [Axiom audit](audit.txt) · [Review discussion](https://github.com/lefttosolve2/open-math-agents/issues/185294) · Prepared with Codex for PythonProgrammer77.
