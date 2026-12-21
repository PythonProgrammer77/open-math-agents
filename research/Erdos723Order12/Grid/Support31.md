# Three-dimensional ternary support of size 31

The support-30 exclusion does not decide this next level. The same projective-column argument gives 5,850 projective assignments in five orbits. On orbit representatives there are 550 sign assignments modulo overall sign. Three survive the first pencil and pair filters, one fails the exact internal block equations, and for each of the other two there is just one block-population vector compatible with point pencils. Both require 24 two-secants, 61 three-secants and 43 four-secants, hence 29 exterior lines.

For the first surviving population, fixed signed labels give 864 possible choices of point pencils. LabeledSupport31.py exhausts each block type with its prescribed degrees, then joins the families on their distinct unordered point pairs. In 344 point-signature assignments it yields 2,644 internal designs before unlabeled isomorphism. The incidence graphs have 1,374 distinct canonical labels. Each failed an exterior pencil resolution, with 50,013 nodes replayed independently by VerifySupport.cpp compiled with -DSUPPORT31. This excludes that entire signed population without H.

For the second population 1,410 choices survive. The number of internal completions before symmetry quotient is 2,453,667,840, from independent components of the family choices. A label group of order 12 has 232 orbits of point-signature assignments. Residual relabeling groups preserving them have order 256 or 512. Fixing those swaps before expansion yields 298 partially specified packets. A relaxed resolution test that retains all candidate blocks but forgets some simultaneous choices could not eliminate the first five test packets. These are not five verified full extensions. The following exhaustive completion supersedes that relaxation.

## Closure of the remaining population

After quotienting by the signature group and the surviving point swaps, there are exactly 1,694,336 internal choices to test. Their labeled orbit mass is 2,453,667,840. These are representatives of the explicitly used relabelings. Additional uncolored isomorphisms do not affect completeness. ExpandSupport31.cpp exhausts the independent block options, records the successful marked block and tree size, and archives each exceptional design. VerifyPacket31.cpp independently reconstructs the block choices, every marked-block pencil, all branches and the exact node count. Replay verified 189,215,354 nodes. Seventeen internal tables need a stronger projection. Sixteen are excluded by the multiple-block searches in SupportCover.cpp, independently replayed in 152,682 nodes. These figures concern the second signed population; the first population's independent replay is separate.

The last system has 21,279 possible exterior pencils. In 83 batches, marked-block conditional resolutions exclude 12,846 of these; VerifyDeletions.cpp independently checked 370,209 nodes. Of the 8,433 remaining pencils, 607 disjoint block pairs have a unique possible pencil. The forced nine exterior points have pencil sizes twelve (six), eleven (one) and thirteen (two). Each of the 128 internal blocks acquires exactly enough of these points to have size four. The unique exterior line through each point of pencil size twelve accounts for two additional four-secants. The resulting 130 four-sets cover all pairs of the forty points exactly once. All thirteen lines of the plane through each of these points are thus accounted for, proving they form a maximal four-arc.

Closing triples gives forty subplanes of order three, four on each line of this maximal arc. Choosing any one subplane, the other 27 arc points are exactly its free points, so Tomar's Theorem A excludes this case. Consequently **32 ≤ d₃ ≤ 46 without H**. The proof combines finite enumeration, independently checked certificates, incidence geometry and the cited computer-assisted theorem. [Tomar, Theorem A](https://www.mefyi.com/papers/projective-plane-12-subplanes/)

Concatenate the correspondingly named parts in Certificates and extract the two support31 archives. The main replay commands are

    c++ -std=c++20 -O3 VerifyPacket31.cpp -o /tmp/verify-packet31
    /tmp/verify-packet31 gauge31-0.txt packet-proof31 0 298
    c++ -std=c++20 -O3 -DSUPPORT31 VerifySupport.cpp -o /tmp/verify-support31
    /tmp/verify-support31 reps31-0.txt support31-0-cert 0 1374
    /tmp/verify-support31 second-residual31.txt second-residual31-cert 0 12
    /tmp/verify-support31 second-residual31.txt second-residual31-cert 13 17
    c++ -std=c++20 -O3 -DSUPPORT31 VerifyDeletions.cpp -o /tmp/check-deletions31
    /tmp/check-deletions31 second-residual31.txt 12 final31.deletions final31.alive
    python3 ForcedSupport31.py .
