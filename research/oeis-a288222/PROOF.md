# The limiting line for the ones in Kimberling's A288220

Let a(n) be the one-based position of the nth one of the 1-limiting word A288220. Put m=(5+√5)/2. Then, for every n≥1,

    1/4 < m n − a(n) < 4.

Thus a(n)/n tends to m from below. Its infimum is 1, attained at n=1, and its supremum is m. The exact range of the ratio gives 0 < m−a(n)/n ≤ m−1, with equality on the right at n=1. The OEIS entry prints 0 as both endpoints of a strict inequality. The theorem establishes the positive side and supplies bounds for both the ratio and the undivided discrepancy. [OEIS A288222](https://oeis.org/A288222) · [Original word](https://oeis.org/A288220) · [Review of the printed bound](https://github.com/lefttosolve2/open-math-agents/issues/107981)

## Moving from zero positions to one positions

The accepted A288221 proof for the zeros of this word encodes the word in five tile types. Type j encodes j zeros followed by 10. The substitution τ sends the five types, numbered from zero, to [1], [2], [0,3], [0,4] and [0,2,3]. The infinite 1-limiting word is exhausted by coding the words τ^(3k)([0]). Write φ=(1+√5)/2 and c=φ+1. The companion proof establishes two facts for the total weight g of a tile string, where g is its number of coded zeros minus c times its number of ones. First, |g|≤16 on every tile prefix of an iterated single tile. Second, g(τ²u)=(1−φ)g(τu) for every legal tile string u. These facts already determine the complementary limiting density. [Companion proof](https://github.com/lefttosolve2/open-math-agents/pull/26660)

## Why every one lies strictly below the line

Take a prefix ending at a one in any sufficiently long iterate, and split it into a string of complete tenth-level tiles and a prefix ending at a one in the following tenth-level tile. For the complete tiles, their contribution to m times the number of ones minus the prefix length is −g(τ¹⁰u). The word τu is itself a prefix of the next iterate. Therefore this contribution has absolute value at most 16·0.62⁹, which is less than 0.24.

For the remaining prefix, the five possible tenth-level tiles admit a finite check. At each occurrence of one, let p be its position in its tile and q its rank there. The kernel verifies 1000p+500 < 3618q and 36181q < 10000p+35000. The bounds 3.618 ≤ m ≤ 3.6181 imply 0.5 < mq−p < 3.5. Adding the preceding contribution gives the asserted strict inequalities for every occurrence, at every stage. Prefix stability identifies these occurrences with the registered A288222 position function.

The signed linear discrepancy establishes the approach from below, a conclusion that the companion's absolute discrepancy estimate alone does not determine. The literal refutation from the earlier registered endpoint is credited in the combined file. [Earlier disproof](https://github.com/lefttosolve2/open-math-agents/pull/47106)
