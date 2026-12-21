# Stress tests for the A233542 counting estimates

Both R2 inequalities survived all tests. **The same upper bound fails if the factor ratio is increased past $11933/5227\approx2.283$.** With the broader cube-root sieve, even rescaling the comparison by an arbitrary common constant cannot work. The examples below give finite obstructions to these variants. The original universal estimates remain open.

The [separate R3 analysis](R3.md) uses additive gaps and square counts. It covers the same targeted inputs, the earlier interval, and an asymptotic reduction to level three.

## What is counted

Put $M=\lfloor\sqrt{n-1}\rfloor$, $b=\lfloor M/\lfloor\log_2n\rfloor\rfloor$, $m=n-k^2$, $F=\varphi(k^2)\varphi(m)-1$. Each occurrence for $1\le k\le M$ counts separately. Let $A$ count prime $F$, and $T_\alpha$ count $F=pq$ with $p,q$ prime and $p\le q<\alpha p$.

In R2, $T=T_2$ and $S$ counts $F\ge2$ with $F<2P^-(F)^2$, where $P^-$ is the least prime factor. Then $S=A+T$. Indeed if $F$ is composite and $p=P^-(F)$ then $F/p<2p\le p^2$, which forces $F/p$ to be prime. In the range here all $F$ are odd and exceed one. For $1<\alpha\le3$ the same reasoning applies to the cutoff $F<\alpha P^-(F)^2$, since $p\ge3$. For larger ratios the column $T_\alpha$ still counts semiprimes only.

R2 asks for $S>b$ and $T\le b$ whenever $n>32768$. The two data sets overlap and are reported separately.

| Data set | Inputs | Indices | Minimum $A$ | Minimum $S/b$ | Maximum $T/b$ |
|---|---:|---:|---:|---:|---:|
| [Targeted families](summary.log) | 30,940 | 53,489,435 | 17 at 36186 | 23/14 at 46052 | 11/12 at 34889 |
| [Previously tested interval 32769 through 250000](slice.log) | 217,232 | 79,270,233 | 17 at 36186 | 23/14 at 46052 | 12/13 at 42286 |

On both data sets the smallest $S-b$ was 9 at 36186 and the smallest $b-T$ was 1 at 34889. At least one margin is narrow. In the earlier interval the largest $T/A$ was $9/25$ at 48707. For comparison, in the targeted families alone the largest was $1/3$ at 34889. The factor gap $q-p=2$ occurred 4,118 times in the targeted set, with four occurrences at 38236. No prime square occurred.

## Changing the comparison

For each $n$, sort the ratios $q/p$ of the semiprimes in increasing order, counting repetitions. If there are at least $b+1$ terms, write $\rho_n$ for term $b+1$ and otherwise put $\rho_n=\infty$. The condition $T_\alpha\le b$ is equivalent to $\alpha\le\rho_n$ because the window is strict.

* In the earlier interval the minimum $\rho_n$ is $11933/5227$ at $n=36760$. Here $b=12$. The [trial-division log](slice.cert.log) lists 13 indices with ratio at most this value, the last at $k=53$. This one input disproves the upper bound for every $\alpha>11933/5227$.
* Dropping $k=1$ and $m\le2$ while retaining the same $b$ raises the minimum in that interval only to $23041/10079$ at $n=40124$, where $b=13$.
* In the targeted set alone the minimum is $12893/5323$ at $n=35537$ with or without that restriction. The [independent check](cert.log) lists the corresponding 13 pairs.

For the full index set, $2\le\alpha\le11933/5227$ therefore preserves both inequalities throughout the two finite data sets. The lower inequality follows by monotonicity from $\alpha=2$. No assertion about larger untested inputs follows from these extrema.

For the cube-root cutoff define $S_{\rm cube}$ by $F<P^-(F)^3$. Its composite part $T_{\rm cube}$ consists exactly of products $pq$ with primes $p\le q<p^2$. In the targeted families $T_{\rm cube}>b$ on 30,934 inputs and $T_{\rm cube}\ge A$ on 565. In the earlier interval those counts are 217,188 and 6,021 respectively. The [exact rows](slice.cert.log) give

| $n$ | $b$ | $T_{\rm cube}$ | $S_{\rm cube}$ | Interior $T_{\rm cube}$ | Interior $S_{\rm cube}$ |
|---:|---:|---:|---:|---:|---:|
| 46565 | 14 | 53 | 94 | 53 | 94 |
| 46052 | 14 | 21 | 44 | 21 | 43 |

Since the two inputs have identical $b$, **no threshold depending only on $b$** can lie weakly above every $T_{\rm cube}$ and strictly below every $S_{\rm cube}$. The same contradiction holds on the interior $k\ge2,\ m\ge3$. In particular it rules out every constant multiple of $b$. This does not rule out a threshold depending on other information about $n$.

## Choice of inputs

[The generator](families.py) uses $32769\le n\le3\cdot10^9$ and a fixed seed of 233542. The largest generated input was 2,979,767,519. Families overlap. Sparse tests above the prior interval give no consecutive range guarantee.

* The generator enumerates highly composite numbers by strict divisor records on products of consecutive primes with nonincreasing exponents. Rearranging the exponents or skipping a prime can only increase the least integer with a given multiset of exponents. The search also takes neighbors of these records, primorials and factorials, sampling offsets $0,\pm1,\pm2,\pm4,\pm8,\pm16$.
* It includes prime powers, squares and near-squares, points near dyadic boundaries and changes of $b$, and neighborhoods of known extremal inputs for small margins and late first prime witnesses.
* Chinese remainder tests prescribe $n$ modulo the first five to eight odd primes. Nonzero squares permit two roots of $k^2\equiv n$ at each prime. Nonsquares prohibit all such roots. Other patterns target particular $k$ or mix arbitrary residues. The smallest $S/b$ arose in the nonsquare family.
* Another family takes $n=k^2+m$ with $m$ supported on $2,3,5,7$ and several prescribed $k$. This forces a smooth $\varphi(m)$. Totient collisions can occur even outside that family. At $n=58081$, 67 of 240 indices repeat an earlier value of $\varphi(m)$. At $n=57800$, three occurrences in $T$ repeat earlier products. The programs preserve multiplicities in all counts.

## Reproduction and independent checks

Run **bash reproduce.sh** here with CPython, GCC with C++20, OpenMP, unsigned 128-bit integers, and the standard shell utilities. The recorded run used CPython 3.14.4 and GCC 15.2.0, with at most five worker threads. The [script](reproduce.sh) rebuilds in a temporary directory, checks hashes of the full inputs and outputs, and compares the four smaller logs byte for byte. The earlier interval is reanalyzed at different thresholds within its existing endpoints.

[The C++ program](attack.cpp) sieves $\varphi$ up to 12,000,000 and uses trial division above that bound. It uses $k\varphi(k)=\varphi(k^2)$. All values satisfy $F<k^2m\le n^2/4\le2.25\cdot10^{18}$. Primality uses the totient table where available and otherwise deterministic Miller–Rabin with the first five, seven or nine prime bases below the respective strict cutoffs in [Jiang and Deng, page 2](https://arxiv.org/pdf/1207.0063#page=2). Composite values are split by trial division or Pollard–Brent, with a divisibility check and trial-division fallback. A semiprime has only its two prime factors as proper divisors greater than one, so any split suffices to classify it with primality tests on both parts. Multiplications for modular arithmetic and cubing use 128 bits. The ratio comparisons use exact integers. In the output, T101 denotes $\alpha=1.01$, T300 denotes $\alpha=3$, and so on.

[The summary](summarize.py) uses exact rational comparisons. [The independent Python program](certify.py) recomputes both totients by trial division, including $\varphi(k^2)$ directly. It fully factors each $F$ for 35 targeted inputs and 207 in the earlier interval. These include every row with $T_4>b$ and other selected extrema. It recomputes $S$ from the least prime factor, checks the prime, semiprime and cube counts, then sorts the actual ratios. Since the minima found are below four, rows with $T_4\le b$ cannot lower them. This verification is computational. It supplies no proof of the universal estimates.
