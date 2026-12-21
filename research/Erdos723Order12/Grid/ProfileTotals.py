"""Exact internal block-type equations for the signed inputs at the next support level."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from collections import Counter
from pathlib import Path
from math import comb
import json,sys
def linear(o):
    n=o['multiplicities'];b=o['patterns'];pts=[i for i,x in enumerate(n) if x]
    F=lambda k:[comb(k[i],2) if i==j else k[i]*k[j] for i,j in combinations_with_replacement(pts,2)]+[k[i] for i in pts]
    M=[F(Counter(k)) for k in b];rhs=F(n);rhs[-len(pts):]=[13*n[i] for i in pts]
    return [list(row)+[v] for row,v in zip(zip(*M),rhs)]
def certificates(o):
    from flint import fmpq_mat
    M=linear(o);A=fmpq_mat(M);B,r=A.rref()
    n=len(M[0])-1;rr=[[Q(str(B[i,j])) for j in range(n+1)] for i in range(r)]
    for row in rr:
        if not any(row[:n]) and row[n]!=0:return 'inconsistent',[]
    piv=[next(i for i,v in enumerate(row) if v) for row in rr]
    free=[i for i in range(n) if i not in piv]
    fields=[]
    for j,i in enumerate(piv):
        if all(not rr[j][k] for k in free) and (rr[j][n]<0 or rr[j][n].denominator!=1):fields.append([i,str(rr[j][n])])
    return (len(free),fields)
if __name__=='__main__':
    for i,l in enumerate(Path(sys.argv[1]).read_text().splitlines()):
        o=json.loads(l);print(i,certificates(o))
