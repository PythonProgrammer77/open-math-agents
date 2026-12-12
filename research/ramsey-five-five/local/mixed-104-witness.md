# The 104-triangle minimum is attained at order 36

In any graph of order at least 36 with no five-clique or independent five-set, a degree-23 vertex adjacent to a degree-24 vertex lies in at least 104 triangles. This bound is sharp at order 36. Attainment at order 43 remains open. [Lower bound and classification at 103](mixed-equality.md)

The explicit graph on 36 vertices has adjacent vertices 0 and 1 of degrees 23 and 24, using zero-based labels. They have 12 common neighbors. The 23 neighbors of vertex 0 span exactly 104 edges. The standalone Python checker inspects all 376,992 five-sets and confirms that every one has both an edge and a nonedge. [Graph6 witness](witness104-36.g6) · [Checker](verify_mixed_witness.py) · [Verification output](witness104-check.txt)

```sh
python3 verify_mixed_witness.py witness104-36.g6 0 1 104
```

The graph6 file has SHA-256 `3065e8e5a60bbb5cdcada95e60fa8cc52b142d5edc0750d8cc644cf6c5c1d86c`. The two marked neighborhoods are record 101135, vertex 22 in `r4523.104.g6`, and record 99397, vertex 23 in `r45_24.g6`. Catalog records are numbered from one. [McKay’s catalogs](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)
