# Directed edge and triangle counts in the regular order-43 branch

In a hypothetical Ramsey (5,5) graph on 43 vertices with red degree 20 and blue degree 22, the total number of monochromatic four-cliques is at least **1,388**. The degree-22 color alone has at least **621**. The computations below establish these particular conditional inequalities. The regular numerical Ramsey question remains open.

For ordered distinct roots u,v put F(u,v)=N_R(u)∩N_B(v). Each F is a (4,4) graph. Its red four-clique would extend by u and its blue four-clique by v. The red common-neighbor count c_R and blue count c_B for a red edge satisfy c_B=c_R+3. A blue edge satisfies c_R=c_B−1. Thus a red edge of own-color codegree c gives two directed faces of order 19−c. A blue edge gives two of order 21−c. The two orientations have equal order because the graph is regular.

Summing the red edge count of F over all ordered u,v gives Σ c_R(e)c_B(e) over red edges e. Indeed, for each red edge contained in F, u is one of its common red neighbors and v one of its common blue neighbors. These choices are disjoint.

For a red edge e in any d-regular red graph of order n, let L_e be its common-red graph, c_e its order, h_e its number of edges and J_e the sum of its squared vertex degrees. For a red triangle T, let s_T count its common-red neighbors. Inclusion-exclusion gives exactly n−3d+Σ_{e⊂T}c_e−s_T common blue neighbors. Each T occurs in as many directed faces as the product of its red and blue common-neighbor counts. Four-clique incidence gives Σ_T s_T=(2/3)Σ_e h_e and Σ_T s_T·Σ_{e⊂T}c_e=2Σ_e c_e h_e. Finally, 3Σ_T s_T²=Σ_e J_e, because s_T equals the degree of the third vertex of T in each of its three edge links. The resulting identity is

```text
3 Σ_(u≠v) #red triangles in F(u,v)
    = Σ_(red e) [(6c_e + 2(n−3d))h_e − J_e].
```

The same identity for the blue graph counts blue triangles in F after reversing the ordered roots. An independent program checked both incidence identities by direct vertex enumeration on eight small regular colored graphs.

Each L_e comes from the complete (3,5) catalogs. For each possible directed face, the complete (4,4) catalogs give its red edge count and its two triangle counts together. There are 3,599 distinct face profiles in orders 6–17. The 430 red and 473 blue edges account for 1,806 directed faces. Goodman's identity gives 2,881 monochromatic triangles, so the sum of all own-color edge codegrees equals 8,643. The order-20 red and order-22 blue neighborhood edge extrema give the valid bounds 3,741–4,300 for the sum of red codegrees. Both the face and link catalog projections were generated twice, once using the monochromatic-triangle identity and once counting both colors directly. [McKay’s complete Ramsey catalogs](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

In the coupled linear relaxation, six times the number of monochromatic four-cliques is at least 6,134,466/737, hence the integral clique count is at least 1,388. In the blue color the corresponding lower bound is 85,570/23, implying at least 621 blue four-cliques. Dropping the triangle identities gives respective lower bounds of 1,312 and 595 after rounding at the end. The joint relaxation itself has an exact fractional witness. All 48 recorded witnesses and dual bounds were independently checked with rational arithmetic. One unrelated maximum-variance dual has a small explicitly recorded gap. Both four-clique lower bounds come with matching exact primal and dual values. These are finite branch-specific certificates. Asymptotic Ramsey multiplicity is a separate research literature. [Ramsey multiplicity overview](https://teorth.github.io/optimizationproblems/constants/89a.html)

## Reproduction

The graph6 inputs, variable and row conventions are recorded in prepare_moments.py and moment_lp.py. Set RAMSEY_CATALOG to the directory with the (3,5) catalogs and the (4,4) catalogs through 17 vertices. Set RAMSEY_FOUR_ROOT to the four-root project directory containing the small-graph collection. The order 9–12 (4,4) files may be placed beside the scripts. Decompress moment-certs.tar.xz before auditing precomputed certificates. HiGHS and NumPy are needed only to regenerate the linear programs, while the independent checker needs a C++20 compiler and Python's standard library.

```sh
c++ -O3 -std=c++20 moment_catalog.cpp -o moment_catalog
python3 prepare_moments.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 moment_lp.py
c++ -O3 -std=c++20 audit_moment_catalog.cpp -o audit_moment_catalog
python3 audit_moments.py
```
