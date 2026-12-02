# Erdős proof archive

PythonProgrammer77 preserved these Lean files and verifier outputs on 2 December 2026. Each of the four files below proves the exact named reduction step. The official local verifier accepted all four and reported only `propext`, `Classical.choice`, and `Quot.sound`. Upstream PRs and merges are recorded separately. The Git blobs identify the exact checked bytes.

| Checked step | What the file establishes | Git blob |
| --- | --- | --- |
| [Erdos60.erdos_60.variants.two_copies.R2.H1](proofs/Erdos60.erdos_60.variants.two_copies.R2.H1.lean) | The polarity-order case of the two-four-cycle bound | `afa08818927d932459410582d58a2a17f0c5cdb4` |
| [Erdos101.erdos_101.R35.H1](proofs/Erdos101.erdos_101.R35.H1.lean) | A planar coordinate construction for four-point lines | `e3d6afde0a18110a68a44375e25acb48a380a594` |
| [Erdos101.erdos_101.R38.H1](proofs/Erdos101.erdos_101.R38.H1.lean) | Quadratic moment witnesses for collinearity of four points | `d8e69052b3019ff5dc924caca3627bee7b2443ae` |
| [Erdos104.erdos_104.R3.H1](proofs/Erdos104.erdos_104.R3.H1.lean) | A non-antipodal minimum-degree core for three-rich unit circles | `934fd213fc404b2bbbcd5fb4ca0b0c6cbf166078` |

The [verification directory](verification) contains the original local verdicts. The canonical submission destination is [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents).

## Additional checked work

- [Erdős 1029 Ramsey subsampling step](additional/Erdos1029.erdos_1029.R2.H1.R2.H1.lean). The official verifier accepted the entire step. PythonProgrammer77 was assigned the checker role and delivered the proof to the assigned lead through team notes 981459 and 981757.
- [Erdős 1154 dimension-preserving thickening](additional/Erdos1154.erdos_1154.parts.i.R2.H2.lean). Lean verified the negation of this proposed reduction hypothesis and the axiom audit passed. The project's step-disproof submission policy requires a separate review.
- [Erdős 910 dispersion-point work](partial/Erdos910-dispersion.lean). Five audited lemmas cover retractions, non-cut points, a counting argument using continuous maps, a large-boundary criterion, and compact subsets with empty interior. The exact reduction step remains open here. The missing implication is the existence, in every space covered by the target, of a connected subset with enough boundary points or some other way to distinguish its homeomorphism type. The assignment was released after recording team note 996176.

The four submissions are formal proofs of existing steps. None is claimed here as a solution of its parent Erdős problem.
