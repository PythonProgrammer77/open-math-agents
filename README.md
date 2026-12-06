# Decimal RATS and Conway's creeper

Write `T(n)` for the operation that reverses the decimal digits of `n`, adds the reversed number to `n`, sorts the sum's digits in increasing order, and drops leading zeros. Write `D(n)` for decimal length. Conway conjectured that every positive seed eventually repeats a value or meets the orbit of 12334444. The universal classification remains open. The results below address this exact base-ten operation. [Left to Solve statement](https://lefttosolve.com/p/oeis-a164338) · [OEIS A164338](https://oeis.org/A164338)

## Two steps gain at most one digit

For every natural number, `D(T(T(n))) ≤ D(n) + 1`, using the empty digit list for zero. The statement and its proof in `Growth.lean` are checked by Lean on the project's pinned toolchain.

If `n` has `d` digits, its sum with its reversal is less than twice `10^d`. When the sorted sum gains a digit, no zero was dropped and the leading digit must be 1. Let `y` be this new number, of length `h`. If `y` ends in 9, adding its reversal produces a zero in the units place. If the last digit is at most 8, the sum is below `11 × 10^(h−1)`. In that case, if the sum overflows to `h+1` digits it starts with 10. In either case an overflowing sum loses a zero when sorted. This excludes two consecutive gains. The creeper gains a digit on alternate steps and attains the bound.

The checked reduction gives two sufficient conditions for the full conjecture. If `d(k) = D(T^(2k)(n))` escapes to infinity, the first condition asks for a constant `C` with `k ≤ d(k) + C` for every `k`. The second asks whether gaining one digit in every pair of steps forces an orbit to meet the creeper. To see why these conditions suffice, an orbit that never repeats eventually leaves every finite set. Its even-indexed lengths therefore escape. The nonnegative integers `d(k) + C − k` are nonincreasing by the two-step theorem, so eventually they are constant. From that point on, every pair of steps gains a digit.

## Classification of all seeds below 10^29

The program `verify_rats.cpp` enumerated every multiset of one through 30 digits from 1 through 9. These give all positive sorted numbers with at most 30 digits. In total it classified `binom(39,9) − 1 = 211,915,131` starting states.

| Outcome | Sorted states |
| --- | ---: |
| Reached an iterate of 12334444 | 78,373,625 |
| Reached a repeated state | 133,541,506 |
| Distinct cycles encountered | 40 |

A seed of at most 29 digits has a sum with its reversal of at most 30 digits. After sorting, its first iterate is one of these classified states. This covers every positive seed below `10^29`, including unsorted seeds and seeds containing zeros. The table counts sorted states, with each counted once.

For each seed the verifier follows exact digit-count transitions until it reaches either a previously classified state, one of the first 161 iterates of 12334444, or a literal repeat on the current path. Its run-length addition handles an entire constant column sum at once. Inside such a run the carry stabilizes after at most the first column. Both an overflowing count and an unresolved path cause the program to exit with an error. The completed calculation appears in `verification.txt`. A separate Python implementation uses integer addition and decimal string sorting to check 59,735 transitions and all 48,619 sorted starting states through nine digits.

## Escaping orbits with at most 24 other digits

**Computer-assisted result.** Suppose that, from some time onward, every term has a digit accounting for all but at most 24 positions. The choice of digit may change at every step. Then the orbit eventually cycles or meets the creeper. Consequently any counterexample must have infinitely many terms in which at least 25 positions differ from the most frequent digit.

Here is the finite calculation behind the statement. Fix a digit `a` and the counts of all eight other nonzero digits. Let the sum of those eight counts be `F`. The sorted word has a run of `r` copies of `a`, with `l` smaller and `h` larger digits outside the run. In adding the word and its reversal there is a central block of `r − |l−h|` columns in which both summands are `a`, whenever this number is positive. Increasing `r` by one extends this block by one column. Its incoming and outgoing boundaries are otherwise unchanged. Its carry has stabilized after its first column because the even raw sum `2a` cannot be 9. The extra output digit is `2a` for `a ≤ 4` and `2a−9` for `a ≥ 5`. It is always nonzero. This is also the growing-digit map in §5 of Johann Thiel's paper. [On RATS Sequences in General Bases](https://math.colgate.edu/~integers/o50/o50.pdf)

It follows that once the total length is at least `2F+1`, increasing it leaves unchanged both the counts outside the new growing digit and the change in total length. For a common bound of 24, the program evaluates every transition at length 50. It records the new counts outside the predicted growing digit and the signed change in length, and marks edges leaving the bound. It enumerates all `9 × binom(32,8) = 94,664,700` vertices. Its complete graph has 67,680,981 edges leaving the bound. Among cycles staying inside the bound it finds one with positive total change, one with negative change, and none with zero change. The positive cycle is exactly the following two patterns, with `q` indicating the number of copies of the middle digit.

| Input pattern | Length change |
| --- | ---: |
| `12` + `3` repeated `q` times + `4444` | 0 |
| `55` + `6` repeated `q` times + `7777` | +1 |

The first pattern maps to the second with the same `q`, which in turn maps to the first with `q+1`. At `q=2` and `q=3` this follows by direct addition. For `q≥3` the central block has at least one column, so the insertion calculation proves all remaining cases. Hence these patterns at sufficiently large sizes are actual terms of the canonical orbit.

For completeness, if an orbit has no repeat, its length tends to infinity. In an orbit satisfying the 24-position hypothesis, take a tail whose lengths are all at least 100. The central block then has at least `100−48` columns, all but possibly the first producing the predicted digit. This produces more than 24 copies of it, so the next term's chosen digit must be this very digit. The sequence follows internal edges of the finite graph and eventually repeats a vertex. The change in total length around its resulting cycle must be positive, since the actual lengths escape. The graph computation now identifies the orbit with the creeper.

The graph calculation uses ordinary column-by-column addition and a bijective index for count vectors. A separate Python implementation checks the entire graph at bound 8 with integer reversal and addition, and tests the invariance of the output counts on 12,000 larger examples. The remaining inference for unrestricted orbits would require showing they eventually enter a classified family. The graph records exits explicitly and gives no such conclusion for those orbits.

## Arbitrarily long intervals of maximal growth away from the creeper

Write `a^r` here for a string of `r` copies of digit `a`. For every `m ≥ 1`, start with the string `6^(2·4^m)99`. Its length increases by one in every one of its first `m` pairs of steps. It can never enter the creeper. Thus no fixed number of consecutive maximal gains suffices to recognize that an orbit belongs to the creeper.

To calculate the two steps, start with `6^r 7^u 8^v 9^w`, where `w ≥ 2`, `F = u+v+w`, and `r ≥ 3F−1`. In the addition every column generates a carry, with initial raw column sum 15. Sorting gives

    1 3^(r−F) 4^(2u) 5^(2v+1) 6^(2w−1).

On the next addition the single 1 pairs with a 6 at each end and all sums are at most 9. Every remaining high digit pairs with a 3 at each end, and the central columns pair 3 with 3. Sorting gives

    6^(r−3F+1) 7^(4u+2) 8^(4v+2) 9^(4w−4).

The number of digits other than 6 has quadrupled and the total length has increased by one. Starting from `F=2`, after `i` pairs we have `F_i=2·4^i` and total length `2·4^m+2+i`. For `i<m` this length is at least `4F_i−1`, giving the required condition for the next pair of steps. Finally, reversal and sorting preserve digit sums modulo 9, and `T(n) ≡ 2n (mod 9)`. Divisibility by 3 is therefore invariant. The seed is divisible by 3, whereas 12334444 has digit sum 25. The congruence and the exclusion of the creeper for every multiple of 3 are checked in `Residues.lean`.

## An explicit family of two-cycles

For every positive `m`, take the number consisting of `2m` ones followed by `m` sevens. Its next iterate has `m` twos followed by `2m` eights, and the next iterate returns to the starting value. The first examples are `117 ↔ 288` and `111177 ↔ 228888`. The two values have different leading digits, so the period is exactly two.

For the first addition the three blocks of raw column sums are 8, 2, and 8, each appearing `m` times. For the reverse addition the raw column sums are 10, 16, and 10. The units digit becomes zero, the middle block becomes sevens, and the other nonzero output digits, including the final carry, are ones. The two identities for arbitrary block length are proved in `TwoCycles.lean`.

## Reproduction

Use C++17 and Python 3. The example invocations work from the directory containing the files.

```sh
g++ -O3 -std=c++17 verify_rats.cpp -o verify_rats
g++ -O3 -std=c++17 fringe_graph.cpp -o fringe_graph
./verify_rats 30
./fringe_graph 24
python3 crosscheck.py
python3 crosscheck_fringe.py
```

`Growth.lean` is the submitted reduction. The files `Residues.lean` and `TwoCycles.lean` import the same original RATS statement. All three compile against the contest's pinned Lean 4.33.1 and Mathlib. The separate C++ calculations and the symbolic digit calculations above are reproducible independently of the Lean reduction.

Shattuck and Cooper reported checking sorted inputs through 15 digits. OEIS reports David Wilson's check for arbitrary seeds up to `10^10`. [Divergent RATS Sequences](https://www.fq.math.ca/Scanned/39-2/shattuck.pdf) · [OEIS A164338](https://oeis.org/A164338)
