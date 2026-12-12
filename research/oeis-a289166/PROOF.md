# Sharp bounds for the positions of zeros in A289165

Let a(n) be the one-based position of the nth zero in Kimberling's replacement word A289165. The minimum of a(n)/n is 1, attained exactly at n=1,2. The maximum is 16/11, attained at n=11. The ratio tends to a number m in [1.42,1.43). The lower inequality −1 < m−a(n)/n holds at every positive index. The upper inequality m−a(n)/n < m−1 holds at every n≥3 and becomes an equality at 1 and 2. [OEIS A289166](https://oeis.org/A289166) · [Review of the earlier disproof](https://github.com/lefttosolve2/open-math-agents/issues/115853)

## A uniform prefix estimate

Give each one weight 11 and each zero weight −5. For a finite binary word v its total weight is 11|v|−16Z(v), where Z counts zeros. Keep its total and the largest weight of a prefix, including the empty prefix. If the summaries of two words are (s,h) and (t,k), their concatenation has summary (s+t, max(h,s+k)).

MattGaiser's proof for companion A289167 supplies a 150-letter primitive substitution F, a root letter and a binary coding. Its coded iterates are nested prefixes of the required infinite word. This proof uses the same certified substitution and shows that its sampled word agrees pointwise with the A289166 definition. [Companion proof and attribution](https://github.com/lefttosolve2/open-math-agents/pull/112588)

For each of the 150 letters, the coded seventh iterate has total weight at most −5 and maximum prefix weight at most 19. For the root letter the two values are exactly −51 and 5. Lean checks these finite calculations using its kernel. Concatenation preserves the bounds of total at most zero and maximum prefix weight at most 19. Every higher root iterate begins with that seventh root tile. A prefix extending into later tiles therefore has weight at most −51+19, while a prefix inside the root tile has weight at most 5. Every prefix of the infinite word has weight at most 5.

Immediately before the nth zero the prefix has length a(n)−1 and n−1 zeros. Its weight is 11(a(n)−1)−16(n−1) ≤ 5, which gives 11a(n) ≤ 16n. The word has a(11)=16, proving optimality. The lower bound a(n)≥n follows from counting positions. The third letter is one, so a(n)>n for n≥3. The word starts with two zeros, yielding both exceptions.

## The limit

The companion proof establishes a density ρ for ones in [29765/100000,29796/100000]. The two prefix counts sum to the prefix length, so zeros have density 1−ρ. Inverting the counting function at the nth zero gives a(n)/n → 1/(1−ρ), which is in [1.42,1.43). The sharp bounds prove the two claimed discrepancy inequalities and classify every equality. The limit is a consequence of the companion result. The seventh-level certificate and the sharp global upper bound are the additional results. [Source of the density estimate](https://github.com/lefttosolve2/open-math-agents/pull/112588)

The file credits the existing disproof of the printed strict inequality, which the registered endpoint still requests. The corrected theorem and the certificate are also audited directly. [Earlier proof](https://github.com/lefttosolve2/open-math-agents/pull/48195)
