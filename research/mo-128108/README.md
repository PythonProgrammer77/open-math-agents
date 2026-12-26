# A Schubert divisor for the block commutator determinant

[Four-page proof](solution.pdf) · [Readable source](solution.md) · [Lean proof](Incidence.lean) · [Audit](audit.log) · [Examples](examples.py)

[J. M. Landsberg's MathOverflow question](https://mathoverflow.net/questions/128108) asks for a geometric interpretation of the determinant on the Grassmannian of even-dimensional subspaces of traceless endomorphisms.

## Answer

Adjoin the identity to the plane $E$ to get $F=\mathbb C I\oplus E$. Let $W=\operatorname{End}(V)\otimes V$ and let $\tau$ exchange the two copies of $V$ in $W$, leaving the dual factor fixed. Use the bilinear trace pairing for $F^\perp$. The two subspaces

$$P_E=(F\otimes V)\oplus(F^\perp\otimes V),\qquad \Gamma=\operatorname{graph}(\tau)$$

have dimension $n^3$ in $W\oplus W$. The commutator determinant vanishes exactly when $P_E$ meets the fixed graph $\Gamma$ nontrivially. The dimension of the intersection gives the corank. The equation is the pullback of a Schubert divisor, including its multiplicities.

The proof computes the local equation by eliminating the identity block. Section 2 gives a second description using the split Casimir for the adjoint and standard representations. Sections 3 and 4 give nonvanishing examples in every positive even dimension $k\le n^2-1$. For $0<k<n^2-1$ this yields a nonempty divisor of class $2n$ times the Plücker hyperplane class. At the full-space endpoint there are no zeros.

## Relation to Left to Solve

[The problem page](https://lefttosolve.com/p/mo-128108) flags the [original formalization](https://github.com/lefttosolve2/open-math-agents/blob/cd4476e06abe2d40772036019a0513e6e0d4b63c/statements/mo-128108.lean) as mis-stated. Its theorem in an associative algebra proves only that the commutator of two linear combinations scales by the two-by-two coefficient determinant. The [review thread](https://github.com/lefttosolve2/open-math-agents/issues/189465) concerns that mismatch.

The new independent theorem `MO128108.grassmannian` quantifies over complex matrix subspaces $E$ with trace zero and a basis indexed by $\operatorname{Fin}(2q)$. This is a point of the required Grassmannian together with a choice of frame. Its conclusion identifies vanishing of the full scalar block determinant with a nonzero intersection of subspaces. The right side depends only on $E$.

## What was verified

| Lean declaration in the namespace `MO128108` | Result |
| --- | --- |
| `grassmannian` | The fixed graph criterion for the original even-dimensional problem |
| `graph_dimension`, `paired_dimension` | Both planes have the dimension of the tensor space |
| `kernelEquiv`, `grassmannian_corank` | An explicit kernel isomorphism and equality of the corank with the dimension of the graph intersection |
| `incidence_det` | Equality of the augmented and original determinants up to $(-1)^{kn}$ |
| `change_det` | The full frame change factor $(\det P)^{2n}$ |

The linear algebra was checked locally in Lean. The passage from local determinants to divisors, the Casimir description, the two-plane examples and the general nonvanishing construction are proved in the paper. This is an independent submission for review with no claim of acceptance by Left to Solve.

## Reproduction

The proof imports only Mathlib. The recorded run used Lean 4.33.1 with [Mathlib at 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). With dependencies built, place the files at the root of a project with those dependencies and run

```sh
lake env lean -o Incidence.olean Incidence.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean Audit.lean'
python3 examples.py
sha256sum -c SHA256SUMS
```

The audit printed only `propext`, `Classical.choice` and `Quot.sound` for the listed declarations. The optional Python 3.10+ script uses standard libraries and exact arithmetic modulo 2521. It checks every admissible positive even dimension for $2\le n\le9$, including the exceptional diagram sizes via trace complements. Its 136 tests supplement the general proof. See [test output](examples.log).

The [Typst source](solution.typ) is self-contained and compiles with Typst 0.15.2 using DejaVu Sans and the default fonts.
