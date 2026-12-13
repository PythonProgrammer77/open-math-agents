# Directed neighborhood certificates and inputs

The main results are in marked-loads.md and face-moments.md. The remaining double-extremal neighborhood enumeration is described in extremal-21-gluing.md. The original graph catalogs come from McKay. The four-root table regular.tsv, earlier combined.tsv, and the preceding fusion result alternatives.tsv provide the stable indices needed for the 277-case union. [Ramsey graph catalogs](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

The 109-row triple-load-c6.tsv is written by the exact-fraction implementation. Its independent C++ counterpart must match byte for byte. In the full census a positive result records six triples (h, τ_a, τ_b) in sorted root-pair order, with a<b the complementary tips. A zero substitutes for any unused τ at a marked group of size one or four. For each negative, the reported rational score is the maximum over all marked-link choices. load-audit.log records the independently calculated overlap counts.

The graph6 sources used for the edge-extrema scan are enumerated in union-sources.tsv, including record counts, accepted counts, edge ranges, and SHA-256 digests. The complete official archive r45extreme.tar.gz supplies the (4,5) extrema. For a union of cells whose vertices all have a common red root clique of size a and at least one common blue root, its induced graph avoids a red clique of size 5−a and a blue four-clique. unions.cpp imposes the corresponding integer edge-count extrema on every union inside a signed neighborhood. Its partial version takes a uniform k-subset of one constituent cell and applies the exact expectation of its induced red-edge count. The simple and partially sampled models each refute 10 degree-20 and 93 degree-22 populations, all covered in the earlier 129. union_lp.py also tested the full linear relaxation on all 22 unmarked codegree-six records. The 7,134 face883.tsv profiles remain consistent with that fractional model at case 8059.

The two 15-vertex directed faces in the pilots are labeled graph6 catalog entries, read in file order starting from one. Each 15-face has two marked triangle-free subsets Y_0,Y_1. Bits in their printed integers refer to zero-based graph6 labels. To regenerate the complete enumeration at the symmetric sizes, run the following commands.

```sh
c++ -O3 -std=c++20 face15.cpp -o face15
./face15 r44_15.g6 > face15.tsv
c++ -O3 -std=c++20 facetypes.cpp -o facetypes
./facetypes r44_15.g6 8 8 3 > face883.tsv
```

A one-sided neighborhood in facesat-strong.tsv is checked directly by check_faces.py. It enumerates every red four-set and every blue five-set, recomputes the number of red edges, and measures both marked common-red graphs. A solver UNKNOWN in the same file has no classification meaning. The generator facesat.cpp uses the CaDiCaL C API. The checked positive records can be verified with Python's standard library alone.

```sh
tar -xJf directed-sat-pilots.tar.xz
python3 check_faces.py facesat-strong.tsv 0 0 face-pilot/8059-full.in
python3 explain_face.py face-pilot/8059-full.in
```

For each of the two complete order-43 SAT instances, root_sat.cpp is the earlier symmetry-safe four-root generator. The compact archive contains its inputs, encoding summaries, solver statuses and verified DRAT proofs. The four-step direct graph contradiction in face-pilot/elementary.txt also establishes the full-face example without relying on a preprocessing implementation.

```sh
./root_sat face-pilot/8059.in face-pilot/8059.cnf
drat-trim face-pilot/8059.cnf face-pilot/8059.drat
./root_sat face-pilot/8059-full.in face-pilot/8059-full.cnf
drat-trim face-pilot/8059-full.cnf face-pilot/8059-full.drat
```
