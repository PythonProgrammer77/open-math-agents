# The maximum-13 exclusion

Use this supplement on top of `reroot-source.tar.xz` from the previous independently checksummed bundle. The exact hypotheses and two local branches appear in `reroot-results.md` from that bundle. The previous result removed all P=48 and reduced P=47 to 1,712 near-equality source patterns on 122 opposite four-cliques. Here the P=47 source graph’s four degrees are forced to be **11,12,12,12**. This result does not resolve the unrestricted order-43 question.

For each prior allowed contact multiset whose largest degree is 13, select a largest-degree vertex. Its common red link has exactly 13 vertices and is the unique catalogued `(3,5;13)` graph. The remaining four low vertices have fixed root-contact types. Grouping by those exterior types and the four high degrees preserves each possible multiset within its group. A selector chooses one full row from that group. Fix the common-link donor, forbid a red four-clique and blue five-clique in the resulting 21-vertex red neighborhood, and require all low vertices to have red degree nine. For the fixed donor’s vertex-transitive group, a universally present contact class can be pinned at the first vertex; only its stabilizer is then used for lexicographic symmetry. Reordering equal-type exterior vertices is independent of these contact labels. Every possible graph therefore gives a satisfying assignment of its corresponding group.

The arithmetic source enumeration and nine previously certified extremal signatures are dependencies from the original source bundle. The 138 independently verified unsatisfiable CNFs eliminate all 1,444 eligible source types with a 13. `group13_audit.py` verifies that each original type occurs exactly once up to an explicit permutation of the four marked vertices and that its group fixes the claimed exterior types. `P47-max13-family-drat.tsv` records a digest for every regenerated CNF and DRAT proof. `frontier-P47-max12.tsv` independently projects the remaining 268 local types to the 122 tables. They have 3,852 labelled compatible splits. The included graph in `max-family-47/013-01-root.witness` realizes 100 edges for pattern 22. Its first row gives red contacts to the four high vertices as bit masks, its second row gives red edges among the 17 remaining vertices labelled from zero. `witness47_sources.py` verifies the graph and enumerates its compatible tables.

With Python 3, an independently compiled unmodified `drat-trim` and the preceding bundle extracted in the same directory, reproduce the checks with

```sh
python3 maximum_family_drat.py --max 13 --checker /absolute/path/to/drat-trim
python3 group13_audit.py
python3 max13_frontier.py
python3 witness47_sources.py max-family-47/013-01-root.witness
```

The `max12-partial` line printed by `max13_frontier.py` is a working diagnostic for additional locally installed degree-12 proofs. The portable result is the `max12` line.
