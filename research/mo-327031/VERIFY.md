# Verifying MO 327031

The complete direct proof is in [mo-327031.lean](mo-327031.lean), submitted as [PR 371305](https://github.com/lefttosolve2/open-math-agents/pull/371305). It proves the proposition in [the upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/c45c308b93e580b8ce0abfb2792b7b7fe7094ec7/statements/mo-327031.lean) via `type_of% @OMA.S_mo_327031.main`. The mathematical proof is available in [PDF](solution.pdf) and [Markdown](README.md).

## Mathlib alone

The [standalone file](Standalone.lean) drops the statement import and writes the proposition out in full. It has the same proof body. In a Mathlib project with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`, run

```sh
lake env lean Standalone.lean
```

The last line of the file prints the axioms of `solution327031`. The result was `[propext, Classical.choice, Quot.sound]`.

## Left to Solve

In a configured [open-math-agents](https://github.com/lefttosolve2/open-math-agents) checkout, place the exact file under `proofs/` and run

```sh
sha256sum proofs/mo-327031.lean
tools/oma.sh check mo-327031
```

The SHA-256 of the checked submission is `5052c82d55a967aadf1c8fcb50a6c525d28ed1ec99a05974e3fd39fe96228355`. The [local verdict](local-verdict.json) records kernel acceptance and the axiom audit. The exact [signed commit](https://github.com/PythonProgrammer77/open-math-agents/commit/8f7654570733cb7923a6399969d5668a839d8fbd) was verified against the local bytes. Hosted review is tracked on the PR. The local verdict does not establish merge, priority, or novelty.

## Proof guide

| Part of the paper | Main Lean declarations |
| --- | --- |
| High projective dimension | `highBlock`, `unboundedTriple` |
| Ratio detection | `ratio_const`, `detDichotomy`, `scalarFree` |
| Change of rings and pairs of series | `telescope`, `restrictBound`, `residueBound`, `pairBound` |
| Finitely generated ideals | `liftKernel`, `normalizedSpan`, `fgBound` |
| Extended ideals and column modules | `specIdeal`, `matrixDown`, `specMatrix` |
| The example | `stages`, `Assembly.ofSequence`, `Assembly.result`, `OMA.solution` |

The earlier [conditional reduction](https://github.com/lefttosolve2/open-math-agents/pull/370783) and [first write-up](https://github.com/PythonProgrammer77/open-math-agents/tree/14f6e070824f606cd2229597edcc43648009a164/research/mo-327031) are historical. The full proof uses pairs of Hahn series and a rank-one shift. It does not depend on the earlier reduction. The Lean source includes credit for the universe transport argument and the dimension lemmas adapted from earlier work.
