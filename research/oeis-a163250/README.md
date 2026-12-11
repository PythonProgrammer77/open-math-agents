# Counting two-type complete simple voting games

`VotingGames.lean` formalizes the correspondence between voting games and admissible matrices. It uses @AmfixXx’s enumerative result for the matrices. The mathematical classification is due to Carreras and Freixas. Freixas, Molinero and Roura used it to prove the counting formula in 2009. The game-to-matrix formalization and its application here are by @PythonProgrammer77. [Theorems 2.6 and 3.2](https://arxiv.org/pdf/0907.3853#page=3) · [Matrix enumeration and Lean dependency](https://github.com/lefttosolve2/open-math-agents/issues/200662) · [OEIS A163250](https://oeis.org/A163250)

A `VotingGame n` specifies which coalitions of `Fin n` win. Winning is monotone, the empty coalition loses, and the grand coalition wins. Comparing individual voters by replacement in every coalition gives a total preorder with exactly two equivalence classes. `VotingGameClass n` identifies two such games whenever a permutation of voters preserves every coalition’s winning status.

`A163250.Classification.votingGameMatrixEquiv` gives an equivalence between these isomorphism classes and the admissible single-row or multi-row matrices. `count_voting_games_nat` gives their cardinality as `Nat.fib (n+6) - (n^2+4*n+8)`. `voting_game_recurrence` proves McEachen’s recurrence for this cardinality for every `n > 2`.

## Reproduce

Use Lean 4.33.1 and the dependencies of `google-deepmind/formal-conjectures` at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. Set `FC` to the absolute path of that checkout with its Lake dependencies built or cached. Start in the directory containing `VotingGames.lean` and `AuditPublication.lean`.

```sh
proof_dir=$(pwd)
curl -fsSL -o A163250-Lean.zip https://github.com/user-attachments/files/35923124/A163250-Lean.zip
printf '%s  %s\n' a6c6d157edea367119b37ed50e0fb8c4470cf0fcc7544c1cd1b0e5d3ebfedf80 A163250-Lean.zip | sha256sum -c -
python3 -c 'from pathlib import Path; from zipfile import ZipFile; Path("MatrixCount.lean").write_bytes(ZipFile("A163250-Lean.zip").read("MatrixCount.lean"))'
printf '%s  %s\n' 2a6ba1a8d4218b31d50ac3f6fb47a1f91f87e56bfa45d51a6b43f2da302f72c4 MatrixCount.lean | sha256sum -c -
cd "$FC"
lake env bash -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  lean -R "$1" -o "$1/MatrixCount.olean" "$1/MatrixCount.lean"
  lean -R "$1" -o "$1/VotingGames.olean" "$1/VotingGames.lean"
  lean -R "$1" "$1/AuditPublication.lean"
' _ "$proof_dir"
```

The audit of the equivalence, both forms of the cardinality theorem and the recurrence reports `propext`, `Classical.choice` and `Quot.sound`.

## Left to Solve verifier

`build_project_check.py` combines the two proof sources for the project’s single-file checker. It spells out two fieldwise extensionality lemmas from the matrix source and disambiguates comparison operators when all of Mathlib is imported. The final declaration identifies the registered sequence with the game-class cardinality and applies `voting_game_recurrence`.

In a separate disposable checkout of `lefttosolve2/open-math-agents`, set `OMA_FC` to the pinned formal-conjectures checkout. With `proof_dir` set as above, run the following from that disposable checkout. It stages the checker input at the registered path there.

```sh
python3 "$proof_dir/build_project_check.py" > proofs/oeis-a163250.lean
tools/oma.sh check oeis-a163250
```
