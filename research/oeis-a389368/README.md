# Integer cycles of the iteration in A389368

The target asks whether every positive starting index eventually reaches 1. The theorem remains open.

For regular x (positive and coprime to 6), the official map sends x to the odd part of 5x−3. The first five lemmas of Cycle.lean reuse Air-crypto's exact edge formulas in the upstream R2 reduction. The subsequent induction gives an explicit bound for every cycle. Write t for its number of odd steps, E for the total power of two removed, and m for its least odd member. Then E is at most floor(log₂(5ᵗ−1)), and the kernel-checked theorem computable_ceiling in Bound.lean gives

    m ≤ floor(3t 5^(t−1) / (5^t − 2^floor(log₂(5^t−1)))).

The ordinary single-step map divides an even argument by 2 or sends an odd x to (5x−3)/2. Block.lean proves the affine parity jump over any block length and proves that from x > 2^k m none of its first k states can be at most m. All six principal results were compiled against the official statement. See the axiom log.

The Python range generator computes the ceiling by arbitrary-precision arithmetic. The separate GMP C++ traversal checked every eligible odd minimum for all t from 1 through 10,000. Its minimum bound reached 37,704,657, and it found no nontrivial cycle among 10,054,574 possible minima. The largest bounded-word operations use at most 5 × 2^18 × 37,704,657, which fits in an unsigned 64-bit integer. The longer running values use GMP. No upper cap on trajectory height is imposed. The parity jump is applied only above the threshold proved in Block.lean. An independent scalar program checked all periods through 300. The numerical result comes from running the programs.

A disproof still needs an actual nontrivial positive cycle or an orbit proved never to reach 1. The inequalities constrain future cycle searches but leave arbitrarily large periods possible. Divergence on the positive integers does not follow from ergodicity of the 2-adic extension.

- Official target and reduction history at https://lefttosolve.com/p/oeis-a389368
- Original OEIS conjecture at https://oeis.org/A389368
- Matthews discusses the ordinary (5x−3)/2 mapping and empirical occupation measures in Example 5.8 of Generalized 3x+1 Mappings: Markov Chains and Ergodic Theory, in The Ultimate Challenge. https://ru.djvu.online/file/CLfwAaZnf0qMX
- Simons studies the general cycle method in https://research.rug.nl/en/publications/on-the-non-existence-of-m-cycles-for-generalized-syracuse-sequenc/
- The published cycle dataset at https://zenodo.org/records/19005058 was inspected for the sign and domain. Its positive 5n+3 cycles do not give the required positive cycle of 5n−3.
