"""Generate the minimal pairwise intersection demands of four subsets of a four-set."""
from itertools import combinations_with_replacement
from transversal_cover import requirements
for t in combinations_with_replacement(range(1,5),4):
    for load,_ in requirements(tuple(q-1 for q in t)):print(*t,*load)
