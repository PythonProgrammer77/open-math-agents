# The one-exception degree sequence is impossible in the no-adjacent-heavy branch

Consider a red/blue coloring of the complete graph on 43 vertices with no monochromatic five-clique. Call a pair heavy if it has at least ten common neighbors in its own color. Suppose no monochromatic four-clique contains two adjacent heavy pairs. The red degrees cannot consist of one 20 and forty-two 21s. Exchanging colors also excludes one 22 and forty-two 21s. Equivalently, the positive squared degree deviation `S=Σ_v(d_R(v)−21)²` cannot be one in this branch. Other degree sequences and the adjacent-heavy branch remain open.

The finite result proved here is stronger than the individual degree sequence under consideration. Let `z` have red degree 20, with 95 edges inside its red neighborhood. If it has four red-heavy neighbors, they cannot all have ambient red degree 21. This statement only requires the four receivers to be ordinary and permits arbitrary ambient degrees at the remaining vertices.

## Why the exceptional vertex must have 95 red triangles

Let `z` be the exceptional red-degree-20 vertex and write `A=N_R(z)`, `B=N_B(z)`. If `r,b` count red edges inside `A` and blue edges inside `B`, and `X` counts red edges crossing `A,B`, summation of the ambient red degrees in each shore gives `2r+X+20=420` and `2(231−b)+X=462`. Thus `r+b=200`. At any vertex its heavy neighbors in one color form an independent set in that color. Indeed a triangle with two such adjacent heavy edges extends to a monochromatic four-clique, since the common link of an edge of codegree at least ten is triangle-free with independence number at most four and minimum degree at least one. An isolated vertex of such a link leaves a triangle-free graph of size at least nine and independence number at most three, contrary to `R(3,4)=9`.

The previously checked independent-high bounds on the order-20 and order-22 graphs give `r≤96`, `b≤105`. A degree-20 root reaching 96 needs a red-heavy neighbor of ambient red degree at least 22, by the archived prior saturation proof. Hence `r=95`, `b=105`. Its 20-vertex red graph has at least three high vertices by the degree sum and at most four by their independence. The previously checked three-heavy receiver theorem at 95 also requires a recipient of degree at least 22. The unique exceptional vertex therefore has exactly four red-heavy neighbors `Q`, all of ambient red degree 21. Details, sources and replay commands for those prerequisites are included below. The arithmetic is also checked in `UniqueSiteArithmetic.lean` with Lean 4.33.1.

## Four ordinary receivers

Write `A` for the 16 remaining red neighbors of `z` and `B` for its 22 blue neighbors. Every exterior mask of red contacts to `Q` is nonempty, since `Q` is a blue four-clique. No more than three singleton masks can equal one chosen bit: the other three roots form a blue triangle and its common blue neighbors form a red clique; the root at the missing bit already supplies one member. Let `P` be the sum of the four red codegrees from `z` to `Q`. The 16 other red neighbors have local degree at most nine. Consequently `P≥2·95−16·9=46`. The number of red contacts from `B` is `80−P`. If `b_j` counts its masks of weight `j`, then `b₁−b₃−2b₄=P−36` and `b₁≤12`. Thus `P` is 46, 47 or 48.

The independent numerical enumerations classify the labelled contact multiplicities up to permuting the four roots. The sum-48 case has 29 joint orbits and 21 source types, and is excluded by 98 replayed DRAT proofs. The sum-47 case has 1,255 joint orbits, 324 source types and 231 replayed proofs. The sum-46 case has 23,932 joint orbits and 2,148 source types. The 1,451 source types with maximum high degree 13 are excluded by 59 grouped, independently replayed proofs.

For the remaining 697 source types, select a high vertex of degree 12. Its 12 neighbors in the red source form one of the 12 complete catalogued triangle-free order-12 graphs with independence number at most four. Group the source types by all four high degrees and the contact masks of the vertices outside the selected common link, keeping a selector for every complete source mask multiset in that group. There are 78 groups times 12 donors. Of these 936 pairs, 909 have unrestricted local DRAT refutations. The source graph alone admits the other 27 pairs and the opposite-root information is essential there.

For an edge `ij` of the blue quartet having blue codegree `c`, its common blue link is triangle-free with independence number at most four. Every vertex of the link has degree at least `c−9` within that link. Its blue nonneighbors other than itself form a triangle-free graph with independence number at most three. In particular the other two blue quartet tips have link degrees `1+s_k` and `1+s_l`, where `s_j` counts all singleton red masks at bit `j`. This gives the necessary bound `c≤10+min(s_k,s_l)`. Of the 23,932 raw joint orbits, 11,010 satisfy these inequalities and project onto 814 of the 2,148 candidate source types. For 16 of the 27 loose positive group/donor pairs, the source group has no eligible type. For every remaining pair, imposing the eligible types gives a DRAT refutation. The final maximum-12 replay checks all 920 proofs and explicitly accounts for the 16 empty intersections. Together the three weight values carry 1,308 independently replayed source/role refutations.

The two numeric constructions include an independent enumeration from the six opposite blue codegrees and check source-label permutations. Every graph6 donor file used in the proofs is pinned by its SHA-256. The constituent CNF and decompressed proof digests appear in the transcripts. Proof code and small Ramsey catalogs are included; the same catalogs are available from [Brendan McKay’s Ramsey graph data](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html).

## Reproduction

Extract all transport parts in one directory, retaining archive-relative paths. Use Python 3.10 or newer, a C compiler, and Lean 4.33.1 for the optional arithmetic check. An unmodified copy of `drat-trim.c` is included.

```sh
cc -O2 -o drat-trim drat-trim.c
python3 unique-site/verify_p48.py --catalog catalog --proofs unique-site --checker ./drat-trim
python3 unique-site/verify_pivot.py --P 47 --catalog catalog --proofs unique-site --checker ./drat-trim
python3 unique-site/verify_pivot.py --P 46 --max 13 --catalog catalog --proofs unique-site --checker ./drat-trim
python3 special46_replay.py --source unique-site --catalog catalog --checker ./drat-trim --audit-orbits --ledger replay-new.tsv
cmp replay-new.tsv unique-site/verification-p46-max12.tsv
python3 local-bounds/verify_m22_107.py --case 22-106 --checker ./drat-trim --proof local-bounds/22-106-13-4-1.drat
python3 local-bounds/verify_m22_107.py --case 20-97 --checker ./drat-trim --proof local-bounds/20-97-13-4-1.drat
python3 local-bounds/verify_m22_107.py --case 20-96-three --checker ./drat-trim --proof local-bounds/20-96-13-3-1.drat
python3 ordinary-receivers/verify_low_equality.py --target 96 --catalog catalog --checker ./drat-trim
python3 ordinary-receivers/verify_high_three.py --order 20 --catalog catalog --checker ./drat-trim
lean -j1 UniqueSiteArithmetic.lean
```

The optional compilation of new SAT proofs is unnecessary for independent replay. The three-high text also treats other orders; the order-20 instance is the one this inference uses.
