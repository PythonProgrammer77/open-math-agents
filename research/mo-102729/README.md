# Axioms for the zeta function of a scheme

[Three-page proof](solution.pdf) · [Lean source](Zeta.lean) · [Lean output](verification.txt) · [Original MathOverflow question](https://mathoverflow.net/questions/102729) · [Left to Solve](https://lefttosolve.com/p/mo-102729)

Both results apply to every scheme of finite type over a finite field, including nonreduced and nonseparated schemes. They characterize the assignment sending a scheme to its zeta series. Classifying which rational functions can occur as the scheme varies is a separate problem.

## Theorem 1 — Positivity and the affine line

Pages 1–2 give a written proof. For isomorphism-invariant power series with constant term one and nonnegative real coefficients, three rules suffice.

* A rational point has series $1/(1-t)$.
* The series of a scheme is the product of the series of any closed subscheme and its open complement.
* Taking a product with the affine line replaces $t$ by $qt$.

The key is that near a point of degree greater than $n$, the affine line admits $q^n+1$ disjoint sections. Positivity forces the first $n$ coefficients on that neighborhood to vanish. Applying the rules to affine spaces of varying dimensions then separates the contributions from closed points of different degrees. The disjoint sections adapt an argument of [Ellenberg and Larsen, Proposition 7](https://arxiv.org/pdf/0907.0488).

## Theorem 2 — Closed points and residue degrees

Page 3 and the standalone Lean file give a second characterization. Write the candidate series as

$$ F_X(t) = \exp\left(\sum_{r\geq 1} w_r(X) t^r/r\right). $$

Require $w_r$ to vanish if no closed point has degree dividing $r$, to be additive upon removing a closed point, and to equal $d$ on a degree-$d$ residue field when $d$ divides $r$ and zero otherwise. Lean proves the unique weights are the cardinalities of the extension-valued point sets.

* `FTScheme` packages a scheme with a quasi-compact and locally finite-type structure morphism to the spectrum of a field.
* `Pts` uses morphisms over that field. The proofs `pointsFinite`, `excision`, and `residue_count` establish finiteness, the decomposition under removal of a closed point, and the finite-field calculation.
* `LocalRules` and `Satisfies` state the axioms without point counts. `weight_unique` determines the weights by induction.
* `SchemeZeta.characterization` proves the equivalence with the point-count exponential. `SchemeZeta.unique_assignment` proves existence and uniqueness. Index `n` in the assembled series represents extension degree `n + 1`.

## Scope for editorial review

The [catalogue wording](https://lefttosolve.com/p/mo-102729) asks for uniqueness of the assignment. The [review of the previous formalization](https://github.com/lefttosolve2/open-math-agents/issues/187862) also discusses the inverse problem. Neither theorem here classifies the image of the zeta map. The empty scheme has series one, and a single point of degree two has series $1/(1-t^2)$. A series with weights $w_1=1$ and $w_2=0$ is excluded because a rational point also contributes to the second weight.

This work is supplied for review of the assignment formulation. It leaves the existing statement, proof, and credit unchanged. No claim of novelty or project acceptance is made.

Prepared for @PythonProgrammer77 with OpenAI Codex (GPT-6).

## Reproduce the checks

With Elan installed, run these commands in this directory. The first command downloads Mathlib's compiled cache on a fresh installation.

```sh
lake exe cache get
lake env lean -DwarningAsError=true Zeta.lean
lake build Zeta
```

The files pin Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Both the standalone check and the Lake build passed locally with the dependencies already cached. The reported dependencies for both final results are `propext`, `Classical.choice`, and `Quot.sound`. The positivity argument in Theorem 1 is outside the Lean file.

To typeset the note, run `typst compile solution.typ solution.pdf`. The PDF was generated with Typst 0.15.2.
