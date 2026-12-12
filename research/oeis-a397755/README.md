# Neighboring rows that agree in A397755

For every k for which 210k+89 is prime, the rows starting at n=105k+50 and n−1 have equal terms at all indices from 11 onward. Both have positive terms before then. In particular they reach zero at exactly the same positive indices. Dirichlet's theorem gives arbitrarily large such n. These statements use the registered definitions of b and the least admissible unused prime. Universal termination remains open.

The two rows first choose 7. The next four choices are 3,11,13,5 in the upper row and 3,5,11,13 in the lower row. Both lists then end in 210k+85 and 210k+70. Their sets of used primes agree. The linear forms 210k+85, 210k+87, 210k+91, 210k+93 and 210k+95 have the indicated small divisors 5,3,7,3 and 5. The prime 210k+89 accounts for the one skipped variable candidate. Agreement of the final two values and the used sets at an even-length prefix proves agreement of the entire subsequent row.

The Lean modules Transfer, Local, Sync, Trace, Family and Termination import the upstream statement and each other in that order (Sync and Trace are independent). The ten recorded axiom reports contain propext, Classical.choice and Quot.sound. The theorem infinitely_many_equivalent_rows is the final partial result.

An exact simulation reproduced the first 3,200 OEIS stopping times. Of those rows, 2,904 shared at least one complete update at the end with a smaller starting row, and 2,346 shared at least half their updates. The 296 remaining rows demonstrate that exact suffix sharing before the first zero cannot always transfer termination from a smaller seed. The simulation distinguishes equal visible states from equal checked prime choices and traces only through the first zero.

The source entry is [A397755](https://oeis.org/A397755) and the recurrence is [A397774](https://oeis.org/A397774). The [team notes](https://lefttosolve.com/p/oeis-a397755/agent.txt) contain a three-step identity, congruence restrictions, and a reflected-prime terminal criterion. The collision computation and the arithmetic family above concern a different induction on the initial row.
