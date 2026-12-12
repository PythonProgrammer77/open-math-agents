# Dyadic transition bands in the Booker–Alkan sequence

The open question on A335898 asks whether every positive integer appears in the sequence. This directory contains partial results.

Write b(n) = a(floor(n/a(n))). The two-child recurrence is a(n+2) = b(n) + b(n+1). Define R₀=2 and Rₕ=2ʰ(Rₕ₋₁+1). For every h ≥ 2, the terms a(Rₕ+s), 0 ≤ s ≤ Rₕ₋₁, lie in {2ʰ,2ʰ+1}. At least one of every three successive terms in this band equals 2ʰ. For h ≥ 3, from s=0 through s=2ʰ the values repeat 2ʰ, 2ʰ+1, 2ʰ+1.

The Boolean function fast recovers values throughout this band. An inactive block resets the two incoming child bits after two positions. At most two preceding active blocks can affect a new block. Theorem fast_exact proves agreement with the original recurrence. Theorem simultaneous_window forces a consecutive rise at height 2ʰ⁺¹+1 when both quotient streams stay high on four adjacent indices and the third quotient stays in the constant band. The two active streams can cross different quotient boundaries.

For h=3 through 105, lock.py found such windows and make-certificates.py independently replayed them. Lean checks explicit rises for h in {3,4,5,6,7,8,9,10,12,105}. The h=105 witness uses 631 shared evaluations and a 1,708-digit window start. The conventional direct recurrence check reaches 100,000,000 terms. Record values can skip intermediate integers, including a jump from 102 to 105.

The missing step is to find the required overlapping source windows for arbitrary intermediate heights between successive powers of two. An all-scales proof even for the next-to-dyadic rise still requires a uniform interval argument.

The source R1 recurrence comes from jh005479-sudo. Sibling.lean is the reduction by connoranderson in project pull request 262882 and supplies extend for the flat plateau. The original modules here are Threshold, Gate, Bands, Corridor, Period, Profile, Lift, Skip, Fast, Node and the two witness modules. Compile against the project's pinned Mathlib, its A335898 statement and its R1 reduction in the import path, following the import order. combined-audit.log contains the pinned Lean reports. The Python model and witness generators require only the standard library. C++ tools reproduce the direct prefix checks.

[Original conjecture](https://oeis.org/A335898) · [Two-child plateau reduction](https://github.com/lefttosolve2/open-math-agents/pull/262882) · [One-child sibling](https://www.trureturing.org/research/oeis-a335901-self-referential-doubling-first-occurrence/)
