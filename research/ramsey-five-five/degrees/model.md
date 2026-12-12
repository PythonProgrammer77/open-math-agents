# A simultaneous integer model for order 43

The program accepts any degree histogram on 43 vertices with degrees from 18 to 24. This version imposes independence of the full-degree set in both colors as the strongest preprint filter. Its additional upstream-completeness premise is explicit in each output. Complementation permits working in the 407–451 edge range. Two opposite-color endpoint sets and two catalogs around neighboring roots refer to the **same** binary matrix. [Full-degree-set preprint](https://rstation.ai/problems/ramsey_5_5/papers/33) · [Published degree and local edge extrema](https://arxiv.org/html/2409.15709v2)

For each root i the program takes integer local edge counts tᵢ and t′ᵢ, equal in a true graph to incident red and blue triangle counts. With dᵢ its fixed degree, bᵢ = 42 − dᵢ, and m the edge count, the exact identity is

$$t_i+t'_i=\binom{b_i}{2}-m+\sum_j A_{ij}d_j.$$

It also imposes the two triangle incidence divisibilities, Goodman's total, four-clique incidence divisibilities and the local edge-to-triangle capacities in each monochromatic link. Each degree-24 root selects a class from a partition of all 352,366 catalog entries by edge count, triangle count and verified degree-deficit requirement. The degrees of its actual neighbors must pay that deficit. Compatibility of degree-23 and degree-24 endpoints, and its complement, is imposed as a restriction on the same edge variables. [Catalog partition](catalog-groups.tsv) · [Partition generator](catalog_groups.cpp) · [Compatibility rules](compatibility.tsv)

At a root of degree 23 which lies in at most 103 triangles, every degree-24 vertex lies outside its neighborhood at order 43. Let L be all such roots and W all full-degree vertices. Then α(L)+α(W) ≤ 4 since the two sets have no red cross-edges. Under the full-degree independence premise, the upper bounds on |L| are 18, 13, 4 and 0 when |W| is 1, 2, 3 and 4 respectively. For |W|=1, use its 18 nonneighbors. For |W|=2, apply R(5,3)=14 to L. For |W|=3, L is a clique; for |W|=4 it is empty. The unconditioned identity in terms of the two independence numbers also applies without the preprint.

The optional three-root step fixes the **actual** triangle count of each selected root from the shared matrix and enforces signed common-neighborhood capacities. For disjoint root sets A, B, with A a red clique and B a blue clique, the vertices red to all A and blue to all B contain neither a red clique of order 5−|A| nor a blue clique of order 5−|B|. This generalizes the triangle-slot argument to both colors at once. A 3–0 cell holds at most four vertices. A 2–1 cell holds at most eight. For a 3–3 cell even two vertices would force a five-clique of one color. [Small Ramsey numbers](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf)

**Feasible relaxations.** Under the preprint filter the histogram of three degree-18 vertices and forty degree-19 vertices has 407 edges. The regular degree-20 histogram has 430. Both admit integral witnesses to the stated system. Each saved witness is rechecked by a standalone integer program, which also reports the actual monochromatic fives and the actual triangle incidence counts. Requiring triangles at three selected roots and adding 48 previously violated five-set clauses still leaves the regular model feasible. These files have no status as Ramsey counterexamples. [407-edge witness](profile-407.json) · [430-edge witness](profile-430.json) · [Model](global_model.py) · [Independent arithmetic check](global_check.py)

There is a stronger diagnostic in the middle range. Both Russell near-colorings satisfy the degree and edge ranges, actual local triangle and four-clique counts, their two-color identities, and the endpoint rules. They have 448 and 449 edges, respectively, and only two forbidden five-sets each. The signed-cell audit finds violations even at three roots and identifies the offending tuples. Such rooted information is necessary to remove these concrete assignments from an incidence-only relaxation. [Signed-cell audit](cell_audit.py) · [448-edge example](russell-448.txt) · [449-edge example](russell-449.txt) · [Russell source and prior work](https://rstation.ai/problems/ramsey_5_5/papers/36)

```sh
python3 global_model.py '18:3,19:40' candidate.json
python3 global_check.py candidate.json --add-cuts cuts.json
python3 global_model.py '18:3,19:40' refined.json --roots 0,1,2 --cuts cuts.json
python3 global_check.py refined.json
```

HiGHS is used to generate candidate integer points. Mathematical exclusions require a proof or an independently checked infeasibility certificate. The supplied JSON files record feasible points only. A full model would couple every selected root to its entire actual labeled neighborhood and control higher-order compatibility across all roots. The full degree-20 and irregular existence questions remain open.
