# Every natural number is a difference of a balanced-ternary palindrome and antipalindrome

Let $P$ be Zhou’s nonnegative balanced-ternary palindromes and $A$ his nonnegative balanced-ternary antipalindromes. A word may have as many leading zeros as trailing zeros. An antipalindrome reverses to the digitwise negative of the original word. For every natural number $n$, there exist $p\in P$ and $a\in A$ with $|p-a|=n$. In particular the least candidate in Zhou’s program exists for every $n$. Its value at zero is zero. The strict condition in the printed title also has a least candidate at every positive index. [Original conjecture](https://oeis.org/A233574) · [Palindromes](https://oeis.org/A233010) · [Antipalindromes](https://oeis.org/A233572)

## Construction

Use units-first words with digits in $\{-1,0,1\}$. Maintain words $p,a$ of equal length whose values $P,A$ have the same weak sign, with $p$ palindromic, $a$ antipalindromic, and $P-A=n$. At zero use two empty words, and at one use the single digits 1 and 0.

For $n\ge2$, choose $e=0,-1,1$ according as $n$ is $0,1,2$ modulo 3. Then $m=(n-2e)/3$ is a nonnegative integer strictly below $n$. Take words for $m$ by induction and write $L$ for their common length. Extend $p$ by a low digit $e$ and a high digit $e$. Extend $a$ by a low digit $-e$ and a high digit $e$. The reversal properties are preserved. Their new values are
$$P'=3P+e+3^{L+1}e,\qquad A'=3A-e+3^{L+1}e.$$
Consequently $P'-A'=3m+2e=n$. A word of length $L$ has value strictly between $-3^L$ and $3^L$. For $e=1$ both new values are positive, for $e=-1$ both are negative, and for $e=0$ both old values are multiplied by three. This completes the induction.

Taking absolute values preserves each symmetry class. Since the signed values have the same weak sign, the difference of the larger and smaller absolute values is $n$. Let $b$ be the larger value. Then $b\ge n$, and $|n-b|$ is the other value, from the opposite class. This witnesses the program predicate $2b\ge n$. For $n>0$, it also gives $|n-b|<b$. Well-ordering supplies the least eligible value for each of the original predicates. At $n=0$, zero itself belongs to both classes.

For example, at $n=19$ the construction gives signed values $-949,-968$. Their magnitudes give a valid witness. Zhou’s table gives the smaller least candidate 13, witnessed by $19=13+6$.

## Prior work checked on December 12, 2026

The OEIS entry and its edit history retain the existence conjecture. The previous project disproof uses only the strict inequality at zero. The issue discussion checks an initial segment and distinguishes the program’s opposite symmetries from the printed union predicate. We found no earlier unrestricted construction in the reviewed submissions, forks, OEIS cross-references, or mathematical searches. The related sum-count sequence A233573 reports 152 zeros in its first 10,000 terms. Our construction uses a difference and applies at every index. The kernel checks the original `program`, `printed`, `palindrome` and `antipalindrome` definitions provided by the project. [OEIS history](https://oeis.org/history?seq=A233574) · [Earlier issue and comments](https://github.com/lefttosolve2/open-math-agents/issues/116075) · [Previously accepted endpoint](https://github.com/lefttosolve2/open-math-agents/pull/46677) · [Companion sum-count sequence](https://oeis.org/A233573)
