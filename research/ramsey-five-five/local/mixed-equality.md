# Equality at 103 triangles occurs only on 35 vertices

**Theorem, using the published Ramsey graph catalogs.** Suppose a graph with no five-clique or independent five-set has adjacent vertices \(u,v\) of degrees 23 and 24. If \(u\) lies in exactly 103 triangles, then the graph has exactly **35 vertices**, \(u,v\) have exactly **12 common neighbors**, and \(v\) is the only degree-24 neighbor of \(u\). Such a graph exists. Accordingly, in every host of order at least 36, including a hypothetical host of order 43, \(u\) lies in **at least 104 triangles**. [Lower bound at every order and the 35-vertex witness](mixed-degree.md) · [Primary graph catalogs](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

## Classification of the equality case

Color edges red. Let \(G=F[N(u)]\) and \(H=F[N(v)]\). The 103-edge layer of the order-23 catalog contains 4,424 choices for \(G\). The complete order-24 catalog contains 352,366 choices for \(H\). Mark the location of the other root in each graph. All possible equality cases have one of the **1,165 marked graph pairs** in the supplied table. Every listed pair has a graph6 witness that realizes it, with \(u=0\) and \(v=1\). The table covers 28 isomorphism classes for \(G\) and 577 for \(H\). In each of the 28 graphs \(G\), exactly one of its 23 labeled vertices can serve as \(v\). [Marked-pair table](equality103-pairs.tsv) · [Independent witness and table checks](verify_equality_matrix.py)

The table gives an exact parametrization with the accompanying list of **1,365 admissible isomorphisms** between the two common neighborhoods. For each isomorphism, all valid completions of the crossing pairs give equality configurations. Different colorings of the crossing pairs may give different graphs, and changes of labels may identify some of them. In the table, records of each input graph6 catalog are numbered from one and vertices are numbered from zero. Unlisted marked pairs are impossible in the 103-edge layer. The 101- and 102-edge layers have empty relations. The table makes no determinations for higher edge counts. [Alignment list](equality103-compatible-alignments.tsv)

Each alignment line contains the order-23 catalog index, its marked vertex, the order-24 catalog index, its marked vertex and the order of the common neighborhood. The remaining twelve entries give the images of common vertices of the first graph, visited in increasing vertex-label order, as labels in the second graph. The order of these lines also indexes the exterior refutations.

## Exhaustion of both catalogs

The verifier groups the common-neighbor graphs by isomorphism, taking one map from each marked order-23 graph into its representative and all maps from each matched order-24 link. Each relative isomorphism is considered exactly once for a fixed pair of labeled roots. The code checks induced edges and nonedges when constructing each bijection. An independent implementation exchanged the roles of the two catalogs in the map enumeration. The two outputs agree on every one of the twelve images in each admitted alignment. [Full catalog verifier](verify_equality.cpp)

For each alignment, write \(K=N(u)\cap N(v)\), and consider private vertices \(a\) adjacent only to \(u\) and \(b\) adjacent only to \(v\) among the two roots. If \(a,b\) are both blue to an independent triple in \(K\), then \(ab\) is forced red. The verifier tests whether these forced red crossings already produce a red five-clique. For example, a red pair among the private vertices of the first graph needs only a triangle among its forced common red neighbors in the second graph. A red triple needs only a red edge. Any alignment that passes this test goes to a full search on the partly colored union, using the propagation and two-color branching from the original lower-bound proof. [Propagation argument](mixed-degree.md)

| Stage | Exact count |
|---|---:|
| Labeled isomorphisms of the common neighborhoods | 1,959,081,218 |
| Alignments passed to full coloring search | 2,059,448 |
| Alignments admitting at least one completion | 1,365 |
| Distinct ordered marked donor pairs admitting a completion | 1,165 |
| Admissible order-23 graphs, each with one possible marked vertex | 28 |
| Admissible order-24 graphs | 577 |

All 1,365 alignments have \(|K|=12\), so the union of the two neighborhoods has \(23+24-12=35\) vertices. The single possible marked vertex in each order-23 graph proves the uniqueness assertion about the degree-24 neighbor. The Python matrix checker verifies each supplied graph6 witness for forbidden five-sets, endpoint degrees, the triangle count and the two specified marked neighborhood isomorphisms. [Witness and relation checks](verify_equality_matrix.py)

## Excluding a 36th vertex

Any additional vertex is blue to both roots because their full red neighborhoods already occur in the union. For every admissible alignment the CNF generator adds one such vertex while leaving its other incidences and all crossing pairs free. After sound forced-color propagation, it introduces a Boolean variable for each uncolored pair and a clause for every five-set still capable of becoming monochromatic in a specified color. This accounts simultaneously for every crossing matrix realizing the alignment. A host of greater order would contain one of these 36-vertex extensions as an induced subgraph. [CNF generator](exterior_cnf.cpp)

CaDiCaL 2.1.2 returned UNSAT for all 1,365 CNFs. The independent `drat-trim` checker verified all 1,365 refutations. The input CNF hash and proof hash for each case are included with the proof archive. [Proof archive](equality-exterior-proofs.tar.xz) · [Case-by-case digests](exterior1-replay.tsv) · [Proof replay](verify_exterior_proofs.py)

At order 43, let \(S\) contain the degree-23 vertices lying in at most 103 triangles and let \(T\) contain all degree-24 vertices. Every pair between \(S\) and \(T\) is nonadjacent, so \(\alpha(F[S])+\alpha(F[T])\le4\). Four independent vertices in \(T\) force \(S\) to be empty. Three independent vertices in \(T\) force \(S\) to be a clique of at most four vertices. With two independent vertices in \(T\), the bound \(R(5,3)=14\) gives \(|S|\le13\).

## Reproduction

Run these commands from the directory containing the source files. The input hashes for `r45_24.g6` and the archive link are given in the first note. The SHA-256 of `r4523.103.g6` is `d94c69156d7baa23574667a31618087b2fc1d1ff79ca8fe84c1a3ef555c05aa3`. The data page describes the supplied low-edge families as complete. [Primary catalog](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

```sh
curl -fLO https://users.cecs.anu.edu.au/~bdm/data/r45_24.g6
curl -fLO https://users.cecs.anu.edu.au/~bdm/data/r45extreme.tar.gz
tar -xzf r45extreme.tar.gz r45extreme/r4523.103.g6
c++ -O3 -std=c++20 -fopenmp verify_equality.cpp -o verify_equality
./verify_equality r45extreme/r4523.103.g6 r45_24.g6 103 8 recovered
python3 verify_equality_matrix.py r45extreme/r4523.103.g6 r45_24.g6 equality103-pairs.tsv equality103-compatible-alignments.tsv recovered-*.tsv
c++ -O3 -std=c++20 exterior_cnf.cpp -o exterior_cnf
./exterior_cnf r45extreme/r4523.103.g6 r45_24.g6 equality103-compatible-alignments.tsv 1 exterior-cnf
tar -xJf equality-exterior-proofs.tar.xz
curl -fLo drat-trim.c https://raw.githubusercontent.com/marijnheule/drat-trim/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/drat-trim.c
cc -O3 drat-trim.c -o drat-trim
python3 verify_exterior_proofs.py exterior-cnf equality-exterior-proofs exterior1-replay.tsv ./drat-trim --jobs 8
```

Passing `0` in place of `1` to `exterior_cnf` generates a CNF for the complete family of base crossing colorings of each alignment. Uncolored-pair variables are numbered from one in increasing larger endpoint and then increasing smaller endpoint. The common vertices retain their labels in the order-23 graph, the degree-23 root has label 23, and the private vertices of the order-24 graph are appended in its original relative order.
