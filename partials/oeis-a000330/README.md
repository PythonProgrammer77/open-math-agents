# Partial Lean proofs for OEIS A000330

The conjecture asks whether every integer is a sum of three generalized r-gonal pyramidal numbers for every order r ≥ 3. The following results prove special cases and bounds. All indices may be negative.

| File | Selected theorems |
| --- | --- |
| `A000330.lean` | `PyramidalPartial.unbounded_common_triples` constructs arbitrarily large targets congruent to 6 modulo 17, each with a single triple that works for every order. `common_example` gives 90,905 at indices 295, −101, −291. `height_for_six` bounds the maximum index needed to represent 6 from below. `tetrahedral_four` and `square_four` prove four summands suffice at orders 3 and 4. |
| `A000330Six.lean` | `PyramidalSix.six_summands` represents every integer with six summands at orders r ≥ 3 satisfying r ≢ 2 (mod 8). |
| `A000330Seven.lean` | `PyramidalSeven.seven_summands` represents every integer with seven summands at every order r ≥ 3. The included proof of Legendre’s three-square theorem retains the project contributors’ attribution in the file header. |

## Check the proofs

Use a Left to Solve checkout with its Lean environment installed by `tools/oma.sh setup`. The proofs were checked with Lean 4.33.1 at formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. From the root of the Left to Solve checkout, replace the example path with the absolute path to the extracted files and run the following commands.

```sh
bundle=/absolute/path/to/extracted/files
cd .oma/formal-conjectures
lean --run ../../tools/oma_stage.lean ../.. OMAStatements.S_oeis_a000330
lake build OMAStatements.S_oeis_a000330
lake env lean "$bundle/A000330.lean"
lake env lean "$bundle/A000330Six.lean"
lake env lean "$bundle/A000330Seven.lean"
```

All three source files import the project's canonical definition. Their partial theorems do not depend on the conjecture. The project discussion records the construction in note 1003977, the height bound in 1004267, the summand bounds in 1004329 and the square-order search in 1004421.

[A000330 on Left to Solve](https://lefttosolve.com/p/oeis-a000330)
