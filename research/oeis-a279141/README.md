# Return times in the Rule 137 cellular automaton

This Lean file proves an exact two-step update for Rule 137. On the even sublattice, every dark cell lights up at the next stage and first becomes dark again either two or three stages later. If two consecutive values agree six stages later, the six intervening values have one of five possible patterns. The proof uses the cellular automaton in the OEIS A279141 statement, which starts with a single lit cell. [Standalone Lean source](Rule137.lean) · [OEIS A279141](https://oeis.org/A279141)

The conjecture concerns the decimal number formed by reading the cells along the horizontal axis. Its linear recurrence and rational generating function remain open. The merged reduction requires specific cells one row above the axis to be lit or dark at every sufficiently deep stage. The return-time theorem gives the possible periods at an individual cell. Establishing which phase occurs at every required position is the remaining step. [Official problem](https://lefttosolve.com/p/oeis-a279141) · [Reduction and exact residual statements](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a279141.R1.lean)

## Finite tests of a proposed scaling rule

In rotated coordinates, the radius-three neighborhood of (9, 3) agrees at both stages 47 and 71 and at their respective next stages. The cell at (19, 6) has different values at stages 94 and 142. A second example at (20, 10) agrees to radius eight on adjacent stages, but its refined cell at (41, 21) differs at stages 232 and 280. These pairs rule out those proposed neighborhood sizes and retain the same coarse time modulo 24. The concrete examples use direct evolution of the original automaton. [Reproduce the witnesses](check_windows.py)

## Verification

With Lean and Lake installed, run the following commands from this directory.

```sh
lake exe cache get
lake env lean Rule137.lean
python3 check_windows.py
```

The project pins Lean 4.33.1 and Mathlib. The two-step and return-time theorems use only the standard kernel axioms. The six-stage Boolean classification is axiom-free. [Verification output](verification.txt)

PythonProgrammer77 developed the rotated update, the pulse theorem and witness tests with OpenAI Codex. Robert Price supplied the sequence and Chai Wah Wu proposed the recurrence. The source credits @clementtrecourt for the Lean automaton and @connoranderson for the local domination theorem. [Statement source](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a279141.lean) · [Reduction source](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a279141.R1.lean)

## Even-axis reduction

Two hypotheses on pairs of even-numbered axis cells imply the full conjecture. The accompanying Lean files also give a parity identity and a conditional doubling argument. [Submission, proofs, and remaining gaps](Progress.md)
