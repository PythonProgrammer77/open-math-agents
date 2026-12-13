# Reproducing the four-clique frontier

Use Python 3 and a C++20 compiler. The core census and the independent eliminations use integer and rational arithmetic. Generate the files below in this directory. The path `catalogs` should contain McKay's files `r35_6.g6` through `r35_13.g6`. Download `r45_24.g6` separately for the full-degree root. The catalog counts and hashes are in `catalog-check.txt`. The complete order-24 catalog has SHA-256 `83ca4028f206b2fa4315ef219b8c2c57c7835209673dd8183d8fb4353bd4fdd0`. [Ramsey catalogs](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

```sh
mkdir -p catalogs
for n in 6 7 8 9 10 11 12 13; do
  curl -fsSLo "catalogs/r35_$n.g6" "https://users.cecs.anu.edu.au/~bdm/data/r35_$n.g6"
done
curl -fsSLO https://users.cecs.anu.edu.au/~bdm/data/r45_24.g6
python3 link_roles.py catalogs link-roles.tsv > reproduced-catalog-check.txt
python3 link_blocks.py catalogs > link-blocks.tsv
c++ -O3 -std=c++20 four_root_h24.cpp -o full24
./full24 r45_24.g6 > four-root-h24.tsv
c++ -O3 -std=c++20 populations.cpp -o populations
./populations link-roles.tsv regular.tsv example-rows.txt frames.tsv > reproduced-counts.tsv
c++ -O3 -std=c++20 recount.cpp -o recount
./recount link-roles.tsv four-root-h24.tsv > reproduced-audit.tsv
python3 unfixed.py
c++ -O3 -std=c++20 block_propagate.cpp -o propagate
./propagate link-blocks.tsv regular.tsv > propagation.tsv
python3 replay_exclusions.py > reproduced-exclusions.txt
```

The independent shared-matrix calculation and its 98 proofs are described in the [matrix census](triple-result.md). To verify the two-cell projections, provide the CaDiCaL and drat-trim executables. The 36- and 42-vertex controls are separate from the order-43 calculations. For an example of the full graph encoding, build `root_sat.cpp` and run `./root_sat pilot_a.in pilot-a.cnf`. A regular degree in the first line constrains every vertex. A negative degree uses the general good-coloring mode. Within-cell ordering uses symmetries of the originally prescribed graph.

To recreate the single-cell catalog stage, put `graph2.g6` through `graph9.g6` in a directory named `small`. These are the complete graph6 collections for each order. The cell profiler checks their published record counts. The integer-model generator uses HiGHS through `highspy`. Every displayed feasible integer witness can be verified with Python's standard library. [Small-graph catalogs](https://users.cecs.anu.edu.au/~bdm/data/graphs.html)

```sh
c++ -O3 -std=c++20 cell_extensions.cpp -o cell_extensions
./cell_extensions small > cell-profiles.tsv
./propagate link-blocks.tsv regular.tsv cell-profiles.tsv > cell-propagation.tsv
python3 combined.py
python3 check_cells.py regular20-pilot.json regular20-blocks.json regular20-cells.json
python3 aggregate.py 20,20,20,20 2,3,3,4 9,10,9,10,10,9 candidate.json --regular 20 --cell-rows
python3 pair_projection.py regular20-cells.json replay-pairs /path/to/cadical /path/to/drat-trim
```

For Lean 4.33.1 and its matching mathlib, build `Capacity.lean` first and include its directory in `LEAN_PATH` when checking `RootPopulations.lean` and `SignedCells.lean`. The additional HeavyQuartet modules have their own imports. The graph bridge and its numerical lemmas expose their finite incidence hypotheses directly.

## Second covering theorem and independent controls

Put the published `r35_3.g6` through `r35_13.g6` in `catalogs`. The charges and the reconstruction of all allowed one-vertex extensions use the standard Python library.

```sh
python3 verify_matching_bound.py catalogs matching-charges.json
RAMSEY_CATALOG=catalogs python3 marked_equality.py
RAMSEY_CATALOG=catalogs python3 verify_r35_closure.py
python3 marked_frames.py catalogs marked-frame-orbits.tsv
python3 burnside_frames.py catalogs
python3 remaining_cases.py
python3 verify_joint.py regular20-balanced.json joint/layers2-rep1-fix0.g6
```

The aggregate exclusions have independent source-level and proof-certificate verifiers in `fusion` and `anchored-exterior`. The two-cell refutations are in `pair-refutations.tar.xz`, each accompanied by its exact CNF. The proof of the second covering theorem uses the equality charge table `matching-charges.json`. The numerical Lean modules state their own hypotheses. The full small-catalog completeness replay is separate Python code.

```sh
python3 link_roles.py catalogs matching-link-roles.tsv 2
python3 link_blocks.py catalogs 2 > matching-link-blocks.tsv
c++ -O3 -std=c++20 disjoint_cases.cpp -o disjoint_cases
./disjoint_cases matching-link-roles.tsv disjoint-regular.tsv
c++ -O3 -std=c++20 marked_recount.cpp -o marked_recount
./marked_recount matching-link-roles.tsv four-root-h24.tsv
python3 aggregate.py 21,21,21,21 3,3,4,4 12,8,8,8,8,11 trial.json --disjoint --cell-rows
cc -O2 drat-trim.c -o drat-trim
python3 verify_m22_107.py --case 22-107 --proof independent-high-sat/22-107-13-4-1.drat --checker ./drat-trim
```

The other local certificates are individually xz-compressed. Decompress before supplying their paths to the same verifier. The certificate generator contains each uncompressed SHA-256.

## Degree histogram and correlation census

```sh
c++ -O3 -std=c++20 noadj_histograms.cpp -o noadj_histograms
./noadj_histograms noadj-histograms-sharp.tsv sharp21
python3 check_histograms.py noadj-histograms-sharp.tsv --maximum21 100
python3 degree_pairs.py noadj-histograms-sharp.tsv degree-pair-certs.json --verify
python3 exact_degree_pairs.py degree-pair-certs.json degree-exact.tsv --trees degree-pair-trees.json
python3 trace_integer.py degree-pair-certs.json degree-pair-trees.json
python3 histogram_union.py
```

The initial LP/MIP discovery uses HiGHS. All displayed verifications above use exact integer or rational arithmetic without HiGHS and without a SAT solver. Replaying the source lemmas' DRAT certificates separately uses the supplied checker. The directed-face package contains the independent catalog reconstructions and the rational primal and dual moment checks. The live crossing pilot at one fixed pair of 100-edge donors reached UNKNOWN after 45 seconds. Its CNF hash and construction are recorded [in the pilot](extremal-glue/0-0.json).

For the stronger degree-19 and degree-20 receivers, replay the verifiers in their two subdirectories before running the following checks. Both use Python's standard library.

```sh
python3 receiver_supply.py
python3 pooled/verify_four_donors.py pooled/four-donor-family-abstract-dual.json
python3 verify_extremal_stars.py --help
python3 learn_star_cuts.py independent-high-examples.g6 star-learning-0-0 --a 0 --b 0 --check
```

The unconditional coverage theorem has its [own compiler and pinned Mathlib instructions](coverage/coverage.md).

## Simultaneous four-clique and histogram checks

```sh
c++ -O3 -std=c++20 disjoint_cases.cpp -o disjoint_cases
./disjoint_cases matching-link-roles.tsv generated-regular.tsv four-root-h24.tsv all-marked-frames.tsv
python3 blue_core_domains.py catalogs > blue-core-domains.tsv
c++ -O3 -std=c++20 blue_core_census.cpp -o blue_core_census
./blue_core_census blue-core-domains.tsv all-marked-frames.tsv regenerated-blue-keys.tsv 10000
python3 verify_blue_cores.py catalogs all-marked-frames.tsv regenerated-blue-keys.tsv
python3 transversal_cover.py catalogs all-marked-frames.tsv regenerated-transversal.tsv
python3 marked_local_maxima.py noadj-endpoint19/catalog-201.tsv extrema/signatures.tsv > marked-local-maxima.tsv
python3 joint_histogram_inputs.py heavy-histograms > joint-histograms.tsv
c++ -O3 -std=c++20 joined_roots.cpp -o joined_roots
./joined_roots matching-frames.tsv joint-histograms.tsv regenerated-joined.tsv marked-local-maxima.tsv
python3 joined_model.py 21,21,21,21 3,3,4,4 12,9,9,9,9,11 0,1,42,0,0 joined-S1-max.json --marked-maxima --verify
```

## Exact matching characterization and population weights

The score-certificate archive contains the complete primary catalogs, solver inputs and independent verifiers. The separate threshold proof archive contains the 884 binary DRATs. All 884 formulas can be regenerated from the same small catalogs.

```sh
c++ -O3 -std=c++20 reciprocal_groups.cpp -o reciprocal_groups
./reciprocal_groups frames.tsv link-roles.tsv four-root-h24.tsv transversal-audit/score-loss.tsv reciprocal-pending.tsv
./reciprocal_groups frames.tsv link-roles.tsv four-root-h24.tsv transversal-audit/score-loss.tsv reciprocal-24-pending.tsv edgeless24
python3 audit_reciprocal_counts.py transversal-audit/score-loss.tsv
python3 reciprocal_replay.py catalogs transversal-audit reciprocal-pending.tsv reciprocal-threshold-certificate.tar.gz --checker ./drat-trim --verify
python3 transversal_model.py joined-S1-max.json transversal-audit/capacities.tsv joined-transversal.json --verify
```

The private-class classification has a solver-free replay. The catalog-building option uses the published `r44_15.g6` through `r44_17.g6`. The Burnside program independently rebuilds the adjacent-branch ledger and its degree-24 baseline.

```sh
python3 paley_private.py
python3 private_witnesses.py private-witnesses.json
c++ -O3 -std=c++20 private_pairs.cpp -o private_pairs
./private_pairs r44_17.g6 r44_16.g6 r44_15.g6 > private-pairs-rerun.tsv
c++ -O3 -std=c++20 private_burnside.cpp -o private_burnside
./private_burnside all-marked-frames.tsv four-root-h24.tsv recounted.tsv
```

The large all-marked frame file is reproducible with `disjoint_cases.cpp` above. Decompress the per-frame private ledger before comparing its 8,292 records. [All cases and formula](private-classes.md)
