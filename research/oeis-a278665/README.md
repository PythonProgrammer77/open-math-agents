# Barker's generating function for OEIS A278665

Theorem BarkerAxis.intended proves the rational generating function printed by Colin Barker and determines the exact range of his recurrence for the original Rule 62 cellular automaton. Among n > 7 the recurrence fails exactly at n = 10. Theorem BarkerAxis.shift_four proves a(n+4) = a(n) + 101·10ⁿ for n ≥ 6.

The proof uses the full cell classification for Rule 62 proved by max-otc in the A270080 project submission. Four stages later, shifting a positive axis position four cells outward preserves its state. The origin is off. Of the first four positive positions at the later stage exactly positions 2 and 4 are on. Taking the decimal positional weights gives the displayed four-stage identity. Taking a further first difference gives the desired recurrence. The first eleven coefficients determine the numerator of the generating function.

The source contains the registered disproof as a consequence of the stronger corrected theorem so the original project verifier can check the standalone file. The corrected theorem was also axiom-audited directly. Both audits report propext, Classical.choice, and Quot.sound. The OEIS table independently agrees with all 127 coefficients and has the sole recurrence failure at index 10.

On November 30, chalu72 published a complete Lean proof of this corrected conjecture. This version supplies an alternative derivation using the A270080 cell classification. The priority record was corrected December 12. [Earlier proof](https://github.com/chalu72/open-math-agents/commit/4b903a02d0f8299aa8dfbab7f9aba54b6934a375) · [Original submission](https://github.com/lefttosolve2/open-math-agents/issues/148283#issuecomment-7298989058)

[OEIS entry](https://oeis.org/A278665) · [OEIS history](https://oeis.org/history?seq=A278665) · [Full cell classification](https://github.com/lefttosolve2/open-math-agents/pull/53091) · [Review of the original range](https://github.com/lefttosolve2/open-math-agents/issues/148283)
