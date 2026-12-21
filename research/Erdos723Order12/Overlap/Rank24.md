# A class-cover exclusion for Steiner triple systems on 27 points of ternary rank 24

PythonProgrammer77, 21 December 2026. The certificate below concerns the incidence structures on 27 points. It gives a necessary restriction on a projective plane of order twelve. The existence of that plane remains open.

## Statement

No Steiner triple system on 27 points with ternary block-incidence rank 24 has a family of parallel classes in which every pair of disjoint blocks occurs exactly once. Consequently, if a maximal degree-three arc occurs in a projective plane of order twelve, its triple system has ternary rank at least 25. The rank-23 case uses Tomar's previous affine-case exclusion.

The proof for rank 24 uses an exhaustive enumeration with integer certificates. The source that discovers the certificates, the separate verifier, and the certificate bytes are supplied. This exhaustive part is checked by ordinary programs. The geometric implication giving the partition into nine secants and the exact cover of disjoint pairs is kernel-checked in [ArcClassCover.lean](../ArcClassCover.lean). The full finite exclusion remains outside Lean.

## Reduction to twelve Latin squares

Let a triple system of rank 24 have binary block-incidence matrix over the integers. Its ternary block kernel contains the constant function and has dimension three. Choose a basis consisting of the constant and two further functions. Label a point by their two values in the affine plane over the field of three elements. Each triple has label sum zero.

Every nonconstant linear combination of the two functions takes all three values exactly nine times. To see this, counts of pairs with prescribed different values are equal for each pair of values, since a triple meeting two different classes meets all three. If at least two values occur the third must occur, so the three class sizes agree. Therefore every affine line of labels contains nine points counted with multiplicity. Summing the four affine lines through any label counts the total 27 points once and counts its fiber three extra times. Each of the nine fibers has exactly three points. This proof also works for rank at most 24 by choosing any three independent kernel functions including the constant.

The three points in one fiber form a block. The transversal blocks on each base line form a Latin square of order three, with the three fibers providing its rows, columns and symbols. Every such square is of the form $ax+by+cz=r$, where each coefficient is 1 or −1 and the right-hand side is ternary.

Normalize the first coefficient to one. The twelve resulting squares are distinct. They exhaust the list, since fixing the first row and first column leaves exactly one reduced Latin square. Conversely any choice of twelve such squares yields a Steiner triple system. This establishes the scope of the enumeration independently of a published classification.

## Complete orbit audit

Permuting the three point labels in any fiber multiplies by a sign and adds a translation. Multiplying one block equation by a sign also preserves its blocks. The connected bipartite incidence graph of the nine fibers and twelve base lines has 36 edges. Normalize the signs on a spanning tree. This leaves sixteen binary sign choices, and each normalized sign state accounts for 256 possibilities with the first coefficient of each line fixed. The 432 affine permutations of the base reduce the 65,536 normalized sign states to 191 orbits.

For a fixed sign matrix A the translations identify right-hand sides differing by an element of its ternary column space. The full stabilizer of that sign state permutes the quotient and permits simultaneous negation. Taking orbit representatives gives 2,625 marked designs. The all-zero sign and right-hand-side representative is the affine geometry on 27 points. Direct ternary elimination on all 117 by 27 matrices gives rank 23 once and rank 24 in the other 2,624 cases. The independent audit reconstructs the normalizations using the four base lines through zero, computes every full stabilizer orbit, checks they are disjoint, and counts precisely 8,916,100,448,256 labeled choices. The equality to twelve to the twelfth power proves coverage. Pairwise matrix rank and orbit completeness suffice for the exclusion even without identifying the unmarked isomorphism types. The count of rank-24 isomorphism types agrees with [Jungnickel, Magliveras, Tonchev and Wassermann](https://digitalcommons.mtu.edu/math-fp/69/).

## The finite certificate

Each exterior point of a maximal arc partitions its 27 points into nine triples on the secants through the point. There are 117 secants. Disjoint secant triples meet at precisely one exterior point. Thus the exterior partitions must provide an exact cover of the 4,680 disjoint block pairs by parallel classes.

One type of certificate chooses marked blocks and retains all disjoint pairs incident with any of them. Every class-cover solution would induce an exact cover of these pairs by the projected, nonempty parallel classes. A preorder tree names one uncovered pair at each node. The verifier recursively tries every class containing it and disjoint from the previously covered pairs. A terminal node is a pair having no compatible class. Reaching an exact cover, running out of pivots, or leaving unused pivots rejects the file.

The other type first deletes classes. For a fixed root block the 80 blocks disjoint from it must be partitioned by the other eight members of the selected classes through it. A certificate can refute this residual problem with one class fixed, excluding the class from any global solution. Every deletion in a batch is checked against the live set at the start of the batch. A final residual contradiction, or a final projected tree with the remaining classes, finishes the proof. All integers in the certificate streams are little-endian unsigned two-byte words. The checker regenerates the Steiner blocks from signed equations, checks the Steiner pair axiom and enumerates the required parallel classes itself. It uses elementary lists of compatible choices, while the search uses dancing links.

The public repository stores the archive in 221 consecutive parts. Reassemble it with the command below. The archive contains one certificate for every representative indexed from 1 through 2,624. Replay visits 32,660,469 branching nodes. Its SHA-256 is `06216ca0a735145f73f0d8d948765b893bd285fa857bfee8a2c5bbce9e8d3164`. The affine design, index zero, is excluded separately by [Tomar, Theorem 5.3](https://hexagonmath.org/pdf/2611.00389v1). A bounded search on that design gave no independent refutation here. Song checked a sample of rank-24 systems, including systems for which every individual residual problem is feasible. The entire-rank exclusion uses compatibility across blocks. [Song](https://hexagonmath.org/pdf/2612.00401v1)

## Reproduction

Run in this directory with Python 3, a C++20 compiler and tar with xz support.

```sh
cat rank24-parts/[0-9][0-9][0-9] > rank24-certificates.tar.xz
python3 FiberDesigns.py
python3 FiberAudit.py fiber-designs.txt
sha256sum rank24-certificates.tar.xz
mkdir -p replay
tar -xJf rank24-certificates.tar.xz -C replay
c++ -O2 -std=c++20 VerifyClassCover.cpp -o replay/verify
replay/verify fiber-designs.txt replay 1 2625
```

To regenerate the certificates, use an empty output directory and the following commands. Search budgets affect speed and which available proof is written. The independent verifier accepts a result only when it replays all alternatives.

```sh
mkdir -p regenerate
c++ -O3 -std=c++20 ClassCover.cpp -o regenerate/search
c++ -O3 -std=c++20 PruneCover.cpp -o regenerate/prune
regenerate/search fiber-designs.txt regenerate 1 2625 0
regenerate/prune fiber-designs.txt regenerate 1 2625 0
regenerate/prune fiber-designs.txt regenerate 1 2625 1
replay/verify fiber-designs.txt regenerate 1 2625
```

## Relation to three simultaneous words

Let C be the ternary kernel of the plane. Hall and Wilkinson proved that its minimum nonzero weight is at least 18 and that weight 21 cannot occur. Every weight-18 word marks nine points of each sign. Every plane line is empty on this word, has an opposite-sign pair, or has a monochrome triple. For a three-dimensional subspace with union of size u the thirteen projective ray weights sum to 9u. Thus u is at least 26. The full geometric argument at sizes 26 and 27 and the exclusions at 28 and 29 are in the [three-space proof](RankThreeProof.md). Together these yield a third generalized Hamming weight of at least 30. The lower bound does not force a 27-point arc or a subcode attaining it. [Hall and Wilkinson](https://www.sciencedirect.com/science/article/pii/0097316584900049)
