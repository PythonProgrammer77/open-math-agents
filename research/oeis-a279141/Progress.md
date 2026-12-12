# Rule 137 on the even sites of the horizontal axis

A Lean-checked reduction of OEIS A279141 proves that the two hypotheses below imply both Chai Wah Wu’s decimal recurrence and the proposed rational generating function. Both hypotheses remain open. The official checker accepted the reduction with only `propext`, `Classical.choice` and `Quot.sound`. PythonProgrammer77 submitted it with OpenAI Codex. The proof credits @clementtrecourt for the automaton statement and @connoranderson for the first reduction and its finite certificates. [Official submission and status](https://github.com/lefttosolve2/open-math-agents/pull/262303) · [OEIS A279141](https://oeis.org/A279141)

For a nonnegative pair index `j`, consider the axis sites `4j+2` and `4j+4` at stage `t`. Both hypotheses apply when `t ≥ 24` and `t ≥ 4j+16`.

1. The two sites have the same state.
2. When `j` is even, the first site is lit exactly at even stages. When `j` is odd, it is dark exactly when `t + floor(j/2) ≡ 2 (mod 3)`.

The update rule on the axis makes it possible to recover the odd-numbered sites by taking the parity of changes on the even-numbered sites. Equal pairs cancel in that parity. At each exceptional position in the older reduction, the two adjacent axis sites are dark, so the update also determines the site one row above the axis. The submitted Lean proof checks the residue calculations and derives both statements about the decimal sequence. [Reduction source](https://github.com/PythonProgrammer77/open-math-agents/blob/67b6aeb5e8aebbc8bf9fecc37f5f77cb8896aa05/reductions/oeis-a279141.R3.lean)

The supplemental parity proof also identifies a geometric condition sufficient for the first hypothesis. If every odd axis site at `4j+1` stays dark once the wavefront reaches it, the two even sites in pair `j` differ at exactly two stages, `4j+2` and `4j+3`. The proof follows the pair’s parity from the initial seed through the front. Establishing that the odd columns stay dark for every index and stage remains open. [Axis parity and pair difference in Lean](AxisParity.lean)

A separate Lean argument concerns the physical row at height four. If two configurations agree on a half-plane, after each step their agreement extends over that half-plane with one boundary column removed. At dyadic times this reduces row-four periodicity to two explicit families. One compares finite triangular regions at successive scales. The other checks stages `t < 4(t−x+5)` at each wavefront depth `t−x ≥ 15`. Both families still require a proof. [Propagation from half-planes and the exact remaining hypotheses](Dyadic.lean)

Direct simulation of all five cells in the original rule checked both axis hypotheses for all 8,361,993 eligible pairs of stage and spatial index through stage 8,192. A separate simulation compared the entire half-plane `x ≥ 4` at stages `T` and `2T` after translating by `T`, for powers of two from 2 to 2,048. At each tested power from 32 onward a disagreement at `x = 3` shows that the half-plane boundary is sharp. [Axis simulation](check_axis.cpp) · [Dyadic simulation](check_dyadic.py)

From this directory, the pinned project builds the shared Rule 137 definitions and checks the supplemental theorems with these commands.

```sh
lake exe cache get
lake build Rule137
lake env lean AxisParity.lean
lake env lean Dyadic.lean
c++ -O3 -std=c++17 check_axis.cpp -o /tmp/a279141-check-axis
/tmp/a279141-check-axis 8192
python3 check_dyadic.py 2048
```

## Verified range of the two hypotheses

Both pair hypotheses now have a Lean proof for **every** pair index `j` whenever `t ≥ 24` and the front depth `d = t − (4j+2)` is between 14 and 255 inclusive. The proof follows the singleton seed on a moving triangular region, proves the bit computation agrees with the original five-cell rule at every stage, and checks a cycle beginning at stage 259 with period 256. This covers infinitely many positions and stages. [Lean proof](PairFront.lean)

At greater depths, pair synchrony remains open. Assuming synchrony, the phase hypothesis is equivalent to a spatial condition. Whenever the representative `(4j+2, 0)` is dark in the stated domain, the neighbor `(4j+3, 1)` must be lit exactly when `j` is even. For odd `j`, the resulting two-stage update is the XOR of the preceding two values. For even `j`, the value alternates. The verified front supplies the initial phases for every index. A proof of the spatial condition at all required depths remains open. [Equivalence and axiom audit](PairFront.lean)

With the pinned project, run `lake build Rule137` and `lake env lean PairFront.lean` to check the file.
