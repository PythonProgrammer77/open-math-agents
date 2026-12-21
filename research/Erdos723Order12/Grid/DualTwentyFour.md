# Integer line coefficients of a balanced ternary kernel word

Let x have twelve positive and twelve negative points and sum zero modulo three on every line. The integer vector y=Nx/3 satisfies ∑y=0, ∑y²=32 and Nᵀy=4x. The equations follow from NNᵀ=NᵀN=12I+J. Fix a line with coefficient m>0 and let a,b count its two signs, so a−b=3m. The other lines partition according to their intersections with this line. Summing absolute values within each part gives

    a|4−m| + b|4+m| + (13−a−b)m ≤ ∑_{k≠l}|yₖ| ≤ 32−m².

The energy equations and the absolute-value pencil bound are both kernel-replayed from the projective-plane axioms in DualTwentyFour.lean. Sign reversal covers m<0. For 1≤m≤4 the residual slack equals 32−25m+5m²−(8−2m)b. In particular m=2 forces b=0, m=3 forces b≤1, and m=1 forces b≤2.

If m=4 all twelve positives are on one line L. There is a unique unmarked point z on L. The 144 lines missing z have one positive each and at least one negative each. The twelve negatives contribute exactly 144 incidences to them. Thus each of these lines has one negative, forcing every pair of negatives to lie on a line through z. The word is a difference of two lines. For m≤3, each other coefficient u consumes u²−|u| of the residual slack. A coefficient 2 or 3 leaves slack at most two. Thus there are at most two coefficients of absolute value two, a coefficient of absolute value three is unique, and absolute values two and three cannot coexist (use the absolute-two pivot). A unique coefficient +3 would leave ten other positive unit coefficients. The line of +3 has at least nine positives. Each of the ten unit lines requires at least two of at most three positives off that line, repeating a pair. This excludes magnitude three.

Two coefficients +2 would leave ten positive unit lines. Outside the first pure six-positive line there are only fifteen positive pairs. The second six-positive line uses at least ten pairs and the ten unit lines each use at least one, which is impossible. The same argument applies to two negatives. Every balanced kernel word of weight 24 other than a line difference therefore has precisely one of the following dual multisets, up to sign.

| Coefficients of magnitude two | Positive units | Negative units | Binary even-set size |
|---|---:|---:|---:|
| none | 16 | 16 | 32 |
| one positive | 13 | 15 | 28 |
| one positive and one negative | 12 | 12 | 24 |

The binary even set consists of the lines with odd coefficients. The reduction of Nᵀy=4x modulo two proves that it has even multiplicity at every point. This restriction concerns the same labeled incidence matrix in two characteristics. The final three-case classification is a written proof using the Lean lemmas above.

In the last case let L and M carry +2 and −2. They are pure six-secants of opposite signs, meeting at an unmarked point. On the six positives of L the remaining coefficients must sum to two each. Consequently every one of the twelve positive unit lines meets L at one of those six points, twice per point, and no negative unit line meets them. The analogous conclusion holds for M. The intersection of L and M meets no unit line, and the other six unmarked points on each heavy line have two unit lines of the opposite sign. Each positive unit line has two or three positives outside L, according as it contains zero or one negative. The latter can occur at most once, since at least 12 of the 15 possible exterior positive pairs are already required and a third positive uses two extra pairs. The number of mixed positive and mixed negative unit lines is the same by summing Nᵀy over all positives. When all units are pure, both sets of six exterior points carry the graph K₆ minus a perfect matching from their twelve units. A geometric contradiction in the three rows has not been obtained. For comparison, hull words of weight twice the order can exceed the line differences in known Hall planes. [Key, McDonough and Mavron](https://users.aber.ac.uk/tpd/papers/hall-even-order-codes-postprint.pdf)
