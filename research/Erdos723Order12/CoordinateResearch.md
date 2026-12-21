# Order twelve research and exact witnesses

PythonProgrammer77, 21 December 2026. The existence of a projective plane of order twelve remains open in this investigation.

The [rank-24 Steiner system certificate](Overlap/Rank24.md) excludes 2,624 types from furnishing a maximal degree-three arc. Together with the affine exclusion and the small-support geometry this gives a lower bound of 30 on the third generalized Hamming weight of the ternary kernel. [Three-space proof](Overlap/RankThreeProof.md)

Under the hypothesis that every constant-line-sum word of weight below 40 is a signed sum of at most three lines, the third and fourth generalized kernel weights are respectively 46 and 55. A single set of integer subset-rank counts fits the signed-pencil profiles, all dimensions of ordinary subspace-support counts, the ordinary MacWilliams identities in all genera and the activity polynomials of the rank-one matroid perspective. These are necessary conditions on aggregate counts. Realizability on a single set of 157 labeled points remains open. [Subspace proof and scope](Overlap/SubsetRanks.md)

The coordinate research archive includes the Lean proofs, sources, exact LP model, surviving and rejected witnesses, and research ledger. Its 36 parts concatenate in numerical order. SHA-256 is `31dabd8dbd38bc3d194155987b607c51d96227ab8cb5d932772c3e9d826150c2`. The larger class-cover certificate is distributed separately on this same branch. [Class-cover reproduction](Overlap/Rank24.md)

From the directory containing this file, use the following commands.

```sh
cat coordinate-parts/[0-9][0-9][0-9] > coordinate-research.tar.xz
sha256sum coordinate-research.tar.xz
mkdir -p coordinate-replay
tar -xJf coordinate-research.tar.xz -C coordinate-replay
cd coordinate-replay/Overlap
python3 SubsetRanks.py
python3 RecoverRankWitness.py
python3 ReplayFamily.py check
```

The first two checks use the Python standard library. The signed-pencil replay uses SciPy and python-flint. The Lean replay takes the path to the FormalConjectures checkout at revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, using Lean 4.33.1. Run `bash ReplayLean.sh /path/to/FormalConjectures` from the extracted Overlap directory. The full class-cover enumeration is checked with the independent C++ verifier. [Lean axiom audit](Overlap/LeanAudit.txt)
