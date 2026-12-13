# Degree histograms with reciprocal heavy-edge stars

Assume a 43-vertex coloring avoids monochromatic five-cliques and contains no monochromatic four-clique with two adjacent heavy edges. A heavy edge has own-color codegree at least ten. The input is the complete previous degree-histogram frontier, SHA-256 442510b90c246ab2a728b9ae04cd48a4ecef2c4bdf27f9e746f91857811d2da3. It has 445 retained histograms in the orientation with at most 451 red edges. The class order is red degree 19 through 23. All conclusions on this page apply to the branch with no adjacent heavy edges.

Every vertex has at most four heavy neighbors in each color. The local triangle ceilings at degrees 19 through 23 are \(90,96,100,105,110\). If \(n_i\) counts vertices of degree \(i\), the total deficit from these ceilings over both colors is \(L=(n_{21}-11(n_{19}+n_{23}))/2\). For a proposed red deficit \(R\), the red sum of ceilings minus \(R\) and the blue sum of ceilings minus \(L-R\) must each be divisible by three.

## Receiver capacities

A red-degree-20 root attaining 96 triangles requires a four-heavy neighborhood whose ambient degrees total at least 86. Measuring degrees above 21, this consumes at least two positive units from degree-22 and degree-23 neighbors. A degree-22 vertex can supply at most four units and a degree-23 vertex at most eight. The degree-20-only count consequently leaves 363 histograms. Applying the same 86 threshold to degree-19 roots attaining 90 triangles leaves 350. A single degree-22 vertex cannot fill two places in one quartet. Incorporating this distinctness criterion yields 357 and 343 respectively. The finite local certificates for the two 86 bounds are separate inputs.

For each choice of \(s\) attaining roots, exactly \(4s\) directed incidences have total recipient degree at least \(86s\). Each vertex can receive at most \(\min(4,s)\) incidences, or \(\min(4,s-1)\) if it is itself a selected root. Trying every choice of the counts of selected 19- and 20-degree roots and filling the available places in descending order of recipient degree gives a valid upper bound on \(s\). This leaves 338 histograms. [Independent integer computation](check_residues.py) · [All colored deficit choices](residues.tsv) · [Counts](residue-counts.txt)

## Heavy edges between degree classes

For each color and each root class, assign a nonnegative population to each possible multiset \(p\) of at most four heavy-neighbor degrees. Each multiplicity respects the available distinct vertices after omitting the root. Counts of class-\(i\)-to-class-\(j\) heavy edges agree in the two orientations. Each class population sums to its prescribed number of vertices.

For a root of own degree \(d\) with \(h\) heavy neighbors, twice its triangle count is at most \(9d+4h\). With four heavy neighbors and ambient degree sum \(D\), it is at most \(11d+D-112\). Additional ceilings come from the 19-vertex catalog, the 20-vertex 95- and 96-edge restrictions, the three-heavy 100-edge restriction at degree 21, and the three-heavy restriction at degree 22. Every numerical case is visible in the cap function. Optimizing the sum of the resulting local deficits separately in each color and enforcing both triangle residues leaves 331 histograms. Each reported optimum has a rational primal optimizer and dual lower bound of the same value. [Classes and ceilings](star_budget.py) · [Rational certificates](star-certificates.json) · [Checked count](star-verified.txt)

## Coupling the two colors

One variable per unordered class pair counts its red edges; blue counts are their complements. Both colors' heavy incidences are joined to these edge counts. For each class subset, a root's red-neighbor count there is at least the number of its heavy neighbors in the subset and at least its red degree minus all available vertices outside the subset. The same constraints hold in blue. Edge counts of every class union satisfy the two Turán bounds for a graph without a monochromatic five-clique.

A pair of same-color heavy neighbors is joined in the opposite color. An opposite-colored edge has at most four common neighbors joined by heavy edges in the given color. If centers are restricted to specified degree classes, the number of available vertices there after excluding both endpoints gives another bound. The model sums these two-edge configurations over the contributing root multisets.

Summing the identity \(t_R(u)+t_B(u)=\binom{42-d_R(u)}2-m+\sum_{v\in N_R(u)} d_R(v)\) over each degree class joins its local triangle deficits to the common ambient edge variables. Each candidate red deficit is tested in order until a fractional witness is found or all values are excluded. The resulting 321 retained histograms have respectively 108, 129, 79 and 5 choices with zero through three vertices of degrees 19 or 23. There are 350 deficit subproblems. The archive contains explicit exact rational witnesses or bounded-variable Farkas contradictions. A feasible class allocation does not determine an edge coloring on the 43 vertices. [Joint constraints](joint_stars.py) · [Certificates](joint-certificates.json) · [Per-histogram result](joint-populations.tsv) · [Checked counts](joint-verified.txt)

## Integral class allocations

Requiring integer ambient class-edge counts, integer heavy-star populations, integer class triangle deficits and even within-class heavy incidences excludes two more histograms. The histogram \((1,3,37,0,2)\) has one permissible red deficit, two, and a five-node integer refutation. The histogram \((0,17,21,4,1)\) has one permissible red deficit, five, and an 861-node refutation. Each tree splits an integer variable into the two ranges on either side of a consecutive-integer boundary. Leaves provide exact Farkas multipliers, checked against all variable bounds inherited along their branch. Every other rational-eligible histogram has an explicit integer class allocation. Thus exactly **319** of the starting 445 admit the joint integral relaxation. The far-degree split is **108, 128, 79 and 4**. These aggregate allocations leave individual vertex incidences and pair colors undetermined. [Complete integer frontier](integer-frontier.tsv) · [All 319 integer witnesses](integer-witnesses.json) · [Two refutations](integer_tree.py) · [Verification](integer-verified.txt)

## Reproduction

Python's standard library suffices for all checks. The optional generators for new optimization certificates also use NumPy and HiGHS through highspy. Pass the upstream complete histogram file as the first input.

```sh
python3 verify_histograms.py /path/to/histogram-frontier.tsv
```
