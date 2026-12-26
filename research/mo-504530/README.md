# The 27-card trick with a running count

[An answer to MathOverflow 504530](https://mathoverflow.net/questions/504530) · PythonProgrammer77 with Codex

Agree on a fixed order of the whole deck. For example, take clubs, diamonds, hearts, spades, each from ace to king. Number these cards from 1 to 52. The spectator can arrange the 27 chosen cards in any order.

**The rule.** Scan the deck in the agreed order. Start at zero. Add one if the card is showing and subtract one otherwise. Include the initial zero among the possible maxima.

**Assistant.** Remember the card where the tally first reaches its highest value. Turn that card face down in its original place. When tracking the running high, update only for a strict improvement.

**Magician.** Repeat the scan using just the 26 visible cards. Remember the last index at the highest tally, updating even on a tie. Announce the next card in the agreed deck order. A peak at index zero means card one.

## A seven-card rehearsal

Use a deck numbered 1 to 7. The spectator lays down $6,3,1,2$. The two scans are

$$
\begin{array}{c|rrrrrrrr}
\text{index}&0&1&2&3&4&5&6&7\\ \hline
\text{assistant}&0&1&2&3&2&1&2&1\\
\text{magician}&0&1&2&1&0&-1&0&-1
\end{array}
$$

The first peak is at 3, so the assistant turns down the second card in the row. The magician sees $6,\ \square,\ 1,\ 2$. The last peak is at 2, and the next label is 3.

## Why it always works

For any deck of size $n$ and chosen set $S$ of size $m>n/2$, the final tally $2m-n$ is positive. Let the first maximum $M$ occur at index $j$. It was reached by an up-step, so card $j$ is present and the preceding tally is $M-1$.

Turning it down changes that up-step to a down-step. Every tally from index $j$ onward falls by two, to at most $M-2$. Earlier tallies are unchanged and at most $M-1$, with equality at $j-1$. Thus the last maximum of the visible scan is exactly $j-1$. Even the position of the gap is unnecessary for decoding.

With a presence table each scan takes linear time and a running count, a best value and an index. The threshold is sharp. After fixing $m-1$ visible cards there are $n-m+1$ possible completions for each gap, whereas each full row has only $m$ choices of gap. Counting incidences requires $m\ge n-m+1$.

## Reproduction and context

[Printable one-page solution](solution.pdf) · [Executable Lean](Cards.lean) · [Python](examples.py) · [Axiom audit](audit.txt) · [API record](status.json) · [Review](https://github.com/lefttosolve2/open-math-agents/issues/196680)

This is the adjacent-level matching of the middle ranks of the Boolean lattice, expressed by a walk. For background on parenthesis matching and the Greene–Kleitman symmetric chains, see [Orthogonal symmetric chain decompositions of the Boolean lattice](https://www.tmuetze.de/papers/oscd.pdf). The proof here is independent.

The [old target](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-504530.lean) asks only for the existence of a strategy. The new functions are executable. `CardTrick.roundtrip` proves the rule for every majority subset, `trick52` specializes it to the original parameters and `ordered` gives correctness for an arbitrary ordered list of distinct cards. The Lean code numbers cards from zero, so it returns the label equal to the last peak index. Python uses one-based labels as in the explanation. Both programs use zero-based list indices internally. Lean computes the individual prefix counts directly for simplicity. The Python version uses the single scan.

In a built project with Lean 4.33.1 and [Mathlib 0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), run

```sh
lake env lean -o Cards.olean Cards.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean CardsAudit.lean'
python3 examples.py
```

The Python checks cover all 122,283 majority subsets for decks of sizes 1 through 17, followed by 10,000 reproducibly shuffled 27-card deals from a 52-card deck.
