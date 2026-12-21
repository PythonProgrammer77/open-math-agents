# Group-developed four-direction subnets of order twelve

Assume that after labeling its 144 affine cells by G×G, an affine plane has the row and column directions and two squares A(r,c)=rc and B(r,c)=f(r)c for the same group G of order twelve. Such a four-direction subnet cannot occur. The result permits arbitrary other directions and does not require the ambient plane to have any collineations. A general pair of orthogonal Latin squares need not admit these group coordinates.

A fixed row or symbol relabeling lets f(1)=1. Orthogonality holds exactly when f and r↦f(r)r⁻¹ are both permutations. A line in any additional direction chooses cells (r,h(r)); the functions h, r↦rh(r) and r↦f(r)h(r) must be permutations. Right multiplication of all columns lets us enumerate these common transversals with h(1)=1. Every transversal has a unique such normalization. For two fixed rows i and j the right-translation invariant of a cell pair is d=cⱼcᵢ⁻¹. When d is outside {1,j⁻¹i,f(j)⁻¹f(i)}, some additional line must contain this cell pair. Its normalized transversal must have h(j)h(i)⁻¹=d. An empty list for such a triple (i,j,d) certifies exclusion.

For nonempty lists, put zₕ equal to one twelfth the number of lines in the completion in the orbit of h under right translations. There is no assumption that all translates appear. The twelve pairs in each orbit (i,j,d) must be covered once each. Each selected transversal in orbit h covers one such pair if h(j)h(i)⁻¹=d. Therefore the sum of the zₕ in each list is exactly one, and all zₕ are nonnegative. A rational combination of these equations with nonnegative left coefficients and negative right side excludes an arbitrary completion.

Enumerate normalized f directly by assigning images and enforcing both permutation conditions. The following transformations preserve the geometric question. Relabel by a group automorphism, translate the row origin to t and use the new map r↦f(t)⁻¹f(tr), or permute any of the three functions a,b,c from the set {1,r,f(r)}. For this last operation set the new row index to b(r)a(r)⁻¹, the new column to a(r) times the old column, and the new output function to c(r)a(r)⁻¹. Each transformation is an explicit relabeling of a four-direction net. The exhaustive search checks the partition into the listed orbits, then tests one representative per orbit.

| Group | Normalized maps | Orbits tested | Excluded by a missing pair | Excluded by the nonnegative equations |
|---|---:|---:|---:|---:|
| Cyclic of order 12 | 0 | 0 | 0 | 0 |
| C₆ × C₂ | 16,512 | 52 | 16,500 | 12 |
| Dihedral of order 12 | 6,336 | 23 | 6,336 | 0 |
| Dicyclic of order 12 | 0 | 0 | 0 | 0 |
| Alternating group A₄ | 3,840 | 9 | 3,840 | 0 |

These are the five groups of order twelve. GroupNets.py uses exact enumeration and integer checks for its saved dual certificate. It checks the pair equations in complete affine planes of orders five and seven as positive controls. The older orthomorphism bound of five squares restricted the whole family to the same group construction. The criterion above asks for only the first two squares to be developed together and tests whether arbitrary remaining directions can cover the cells. No priority is claimed. [Johnson, Dulmage and Mendelsohn](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F0B7ED72121496C8C4797FCF4388F8B6/S0008414X00013304a.pdf/div-class-title-orthomorphisms-of-groups-and-orthogonal-latin-squares-i-div.pdf) · [Bose, Chakravarti and Knuth](https://www.stat.cmu.edu/technometrics/59-69/VOL-02-04/v0204507.pdf)

    python3 GroupNets.py

The two historical sets of five squares yield the same conclusion for every one of their ten constituent pairs. FiveSquares.py reconstructs the entries from Table 2 and verifies the Latin and orthogonality conditions. Every four of either five have exactly one normalized common transversal, and all five have none. BCKPairs.py checks a signed combination of the pair-coverage equations for the exceptional pair in each table.

An independent C++ verifier enumerates every normalized pair directly, with no group-orbit reduction. It enumerates normalized transversals by a fixed row order and outputs the twelve exceptional systems. Independent fraction arithmetic on each reduces its 48 unknowns to one free variable; the lower and upper bounds for that variable are incompatible in all twelve. The verifier checks its group laws and every individual exceptional system.

    c++ -std=c++20 -O3 VerifyNets.cpp -o /tmp/verify-order12-nets
    /tmp/verify-order12-nets /tmp/order12-remaining-nets.txt
    python3 VerifyNetExceptions.py /tmp/order12-remaining-nets.txt
