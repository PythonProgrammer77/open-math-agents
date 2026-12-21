"""Enumerate all labeled tuple fibers in two finite-field controls."""
from collections import Counter
from itertools import product
from NetComplement import field_rows

def check(q):
    rows=field_rows(q)
    largest={}
    for t in product(range(q),repeat=q+1):
        scores=[sum(x==y for x,y in zip(t,r)) for r in rows]
        key=bytes((s-scores[0])%q for s in scores[1:])
        largest.setdefault(key,[]).append(t)
    actual=Counter(map(len,largest.values()))
    assert actual=={q*q:1,q:q*(q*q-1),1:q**(q+1)-q**4}
    expected={frozenset(rows)}
    for j in range(q+1):
        for a,b in product(range(q),repeat=2):
            if a!=b:
                expected.add(frozenset(r[:j]+(b,)+r[j+1:] for r in rows if r[j]==a))
    assert {frozenset(fiber) for fiber in largest.values() if len(fiber)>1}==expected
    return dict(sorted(actual.items()))

if __name__=='__main__':
    for q in (4,5):print('Order',q,'fiber size and multiplicity',check(q))
