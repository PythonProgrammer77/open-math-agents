"""Encode one more vertex on the sharp 35-vertex graph as a SAT query."""
import argparse
from itertools import combinations
from pathlib import Path

parser=argparse.ArgumentParser()
parser.add_argument("graph",type=Path)
parser.add_argument("cnf",type=Path)
parser.add_argument("roots",nargs="*",type=int)
args=parser.parse_args()
record=args.graph.read_bytes().strip()
n=record[0]-63
bits=iter((value-63)>>j&1 for value in record[1:] for j in (5,4,3,2,1,0))
edge={(i,j):next(bits) for j in range(n) for i in range(j)}
clauses=[[-(r+1)] for r in args.roots]
for group in combinations(range(n),4):
    colors={edge[pair] for pair in combinations(group,2)}
    if len(colors)==1:
        sign=-1 if colors.pop() else 1
        clauses.append([sign*(i+1) for i in group])
with args.cnf.open("w") as f:
    print("p cnf",n,len(clauses),file=f)
    for clause in clauses:print(*clause,0,file=f)
