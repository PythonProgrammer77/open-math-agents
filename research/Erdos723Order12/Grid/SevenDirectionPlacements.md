# Which seven-direction patterns can occur in an order-twelve plane?

PythonProgrammer77, 21 December 2026. The projective-plane existence question remains open in this research. The checks below concern restrictions on one common set of 144 affine points. They use no small-weight hypothesis H.

## Two joint assignments under all placements

Fix one of the two previously saved six-bit assignments and the five ternary character functions of McKay's seven-direction array. These are assumptions on the labels of the twelve symbols in each direction. The point rows, the values of the eleven relation constants and the other six directions are free. In each direction the twelve fine symbols are distinguished, even when some of their labels agree. The 144 cells must cover all 144 ordered symbol pairs exactly once in each of the 21 projections. A further affine line would be a set of twelve rows taking every fine symbol once in each direction. [Source and attribution for McKay's control](NetRelations.md)

| Fixed binary masks | Constants passing pair coverage | Orbits of constants | Orbits admitting seven directions | Eligible rows in that orbit | Seven-direction arrays in that orbit | Further lines even in the union of eligible rows |
|---|---:|---:|---:|---:|---:|---:|
| Rank-65 sample | 384 | 24 | 1 | 192 | 4 | 0 |
| Rank-57 sample | 64 | 8 | 1 | 512 | 1,024 | 0 |

Here rank 65 and rank 57 name the earlier samples. The hypothesis on a new array specifies the indicated eleven label functions. It does not prescribe a rank or an intersection between its rows and McKay's.

To verify the coverage test, store each joint label in the additive group of six bits and five trits. For each direction pair and each pair of symbols, the constant minus their labels must be a sum of labels from the other five directions. Compute this set of sums exactly. Translations preserving the multiset in each direction come from permutations of its twelve symbols. Together they act freely on constants, with orders 16 and 8 in the two tests.

For each remaining constant enumerate all seven-symbol rows with that sum. A row cannot belong to an array if some required pair cannot be covered by itself or by a different remaining row agreeing with it at most once. Apply this deletion simultaneously until stable. Count exact covers of the 3,024 pair requirements by the surviving rows. Finally count exact covers of the 84 single-symbol requirements on the entire surviving row set. Both searches branch on an uncovered requirement and exhaust its currently available rows. They use integer bit sets and have no time or solution cutoff. These are reproducible finite computations in Python. The earlier independent C++ and Python programs address the distinct problem with fixed McKay point placements. [Variable-placement verifier](Placements/VariablePlacements.py) · [Fixed-placement tests](NetTransversal.md)

As a separate check, take all relations of McKay's seven directions over both the 2-part and the 3-part. Elimination gives fourteen characters of exact order two, two of order four, and five of order three. The resulting group has order 63,700,992. Enumerating all 35,831,808 possible rows yields exactly sixteen fibers with at least 144 members. Each has size 144 and is an orthogonal array on seven directions. The actual McKay rows constitute one fiber. Independent code regenerates the fine labels from the point rows before checking the tuple counts. [Label derivation](Placements/FineLabels.py) · [C++ fiber enumeration](Placements/VerifyFullFibers.cpp)

## The ternary projection

Distinguish one direction. Its twelve lines are strips. Give the twelve cells in each strip three phase values, each taken four times. Say that another direction has prototype b if its twelve lines meet the strips in the phase sequences b+c, with four lines for each constant c in the ternary field. A prototype is normalized by subtracting its first entry. Distinct given directions have pointwise differences taking 0, 1 and 2 four times each. To see this, a new line meets each of the four lines with phase b+c at one point, so it agrees with b+c in precisely four strips. Within one strip those four lines contain all four cells with that phase.

In the saved five ternary relations, the second direction has labels 0, v and 2v with v=(1,1,1,1,1). The other five have labels parallel to five separate coordinate vectors. Choose the phase of each cell as its second-direction scalar. Holding a symbol fixed in any of the five other directions then prescribes the cell phase as a function of its strip, up to an additive constant. The result is six direction prototypes. Changing the arbitrary relation constants changes only additive constants. [Exact labels and candidate words](Placements/mckay-phases.json) · [Derivation checked directly from the label file](Placements/PhaseAudit.py)

Among the 11,550 normalized balanced ternary words, exactly three are balanced against every one of the six prototypes. These three are balanced against each other. In a new parallel class, fix one of these candidates w. Its individual shifts occur with counts m₀, m₁, m₂. Count the agreements of all twelve lines of the class with w+c. Each strip has four cells of the prescribed phase, hence the total is 48. The other prototypes contribute four agreements per line and the equal prototype contributes twelve or zero. Therefore 48=12m_c+4(12−m₀−m₁−m₂) for each c. All three shifts have the same multiplicity. Distinct new parallel classes cannot both use w, since lines of two different shifts have no common cell. At most three further classes can occur. Counting the strip direction gives **at most ten directions** for these ternary labels in any row placement. A plane requires thirteen.

## Allowing the five prototypes to vary

Five prescribed ternary profiles give a 5 by 12 difference matrix over the cyclic group of order three. The general classification of such difference matrices is established literature. Our calculation reconstructs the five-row cases and tests additional constraints imposed by affine incidence. [Lampio's classification](https://research.aalto.fi/en/publications/classification-of-difference-matrices-and-complex-hadamard-matric/) · [Published ternary catalogue](https://wiki.aalto.fi/spaces/DifferenceMatrices/pages/109744253/Matrices%2Bover%2BZ3)

For every pair of strips s,t and every e modulo three, exactly 48 non-strip lines in a plane have phase difference e. Indeed each of the three appropriate ordered pairs of phases gives four times four ordered point pairs, each on its own unique joining line for those strips. The five known directions contribute twelve copies of each prototype. If n_w counts all remaining lines with normalized profile w, the exact equations are

    sum over w with w(s)−w(t)=e of n_w
        = 48 − 12 × number of given profiles b with b(s)−b(t)=e.

Writing each phase as a complex cube root of unity, the full set of lines has outer-product sum 144 times the identity matrix of size twelve. Subtracting the five orthogonal direction contributions shows that the eligible profiles must span the seven-dimensional orthogonal complement. Both this rank and the full pair equations can be tested directly.

Normalize the first row and first column to zero, sort the second row, then sort columns with still-identical prefixes while retaining the distinguished first column. Counts of ordered row lists for two through five rows are 1, 10, 307 and 11,298. Independently recompute these counts with C++ bit sets. Enumerate the choices of reference row and column, permute the other rows, sort the columns and allow simultaneous negation to obtain 19 orbits. Check the normalized lists counted for every orbit against its orbit size. The archive lists every representative and every eligible additional prototype.

* Nine orbits have insufficient span. One further orbit has full span and inconsistent pair equations over the rationals. These ten patterns cannot occur in this five-profile geometry in a plane.
* Eight orbits contain a basis of seven additional mutually balanced profiles. Multiplicity twelve for each is an explicit solution to all the displayed pair equations. Realization by the fine point and line incidences is open.
* One orbit, numbered 5 in the archive, has 65 candidates, full span, consistent rational equalities and no seven-element mutually balanced basis. Its geometric status remains open in this checkpoint. General lines in the seven other directions can have mixtures of profiles.

The census and exclusions are finite computations. The phase-to-incidence implications above are written proofs. The available signed and modular dimension bounds do not force a hypothetical plane to have a system of phases of this form. In particular the two original four-axis diagonal cases and the geometric realization of the surviving fine incidence data remain unresolved. [Archived representatives](Placements/phase-catalogue.json) · [Exact rational audit](Placements/PhaseAudit.py) · [Research ledger](Ledger.md)

## Replay

Run from the Placements directory. The scripts use the Python standard library and C++17.

```sh
python3 FineLabels.py > /tmp/plane12-fine-labels.txt
cmp fine-labels.txt /tmp/plane12-fine-labels.txt
python3 VariablePlacements.py
python3 PhaseCatalogue.py
python3 PhaseAudit.py
python3 VerifyAxes.py
c++ -O2 -std=c++17 VerifyPhaseTree.cpp -o /tmp/plane12-phase-tree
/tmp/plane12-phase-tree
c++ -O2 -std=c++17 VerifyFullFibers.cpp -o /tmp/plane12-full-fibers
/tmp/plane12-full-fibers fine-labels.txt /tmp/plane12-heavy-rows.txt
```

The two exterior-line projection witnesses test the obstruction in the last section of the integral tuple note. The verifier checks their integer multiplicities, the marked triples, every mixed line, and the covered bad-point pairs. Both cover all 52 exterior lines while preserving these margins. [Scope of those witnesses](IntegralTuples.md) · [Verifier](Placements/VerifyAxes.py)
