"""Refine the surviving regular population with checked two-cell obstructions."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import sys
from aggregate import run as solve
from pair_projection import run as test

root=Path(__file__).resolve().parent
solver,checker=sys.argv[1:3]
rounds=int(sys.argv[3]) if len(sys.argv)>3 else 4
verified={}
folder=root/"pair-certs";folder.mkdir(exist_ok=True)
for l in (root/"pair-results.txt").read_text().splitlines():
    if l[0].isdigit():
        *raw,status=l.split()
        if status in ("SAT","UNSAT"):verified[tuple(map(int,raw))]=status
for i in range(1,rounds+1):
    cuts=sorted(k for k,v in verified.items() if v=="UNSAT")
    (root/"pair-cuts.json").write_text(json.dumps(cuts,indent=1)+"\n")
    dest=root/f"regular20-pair-{i}.json"
    solve([20]*4,[2,3,3,4],[9,10,9,10,10,9],20,dest,100,False,True,cuts)
    record=json.loads(dest.read_text())
    if "witness" not in record:break
    w=record["witness"];x=record["populations"];counts=Counter()
    for p,q in combinations(range(15),2):
        if not x[p]*x[q]:continue
        case=(p,q,x[p],x[q],w.get(f"e_{p}_{p}",0),w[f"e_{p}_{q}"],w.get(f"e_{q}_{q}",0))
        if case in verified:status=verified[case]
        else:
            status=test(case,solver,checker,folder,8 if max(x[p],x[q])==8 else 3)
            if status!="UNKNOWN":verified[case]=status
        counts[status]+=1
    print(i,counts,len([q for q in verified.values() if q=="UNSAT"]),flush=True)
    (root/"pair-iteration-cache.tsv").write_text("".join(" ".join(map(str,k))+" "+v+"\n" for k,v in sorted(verified.items())))
    if counts["SAT"]==sum(counts.values()):break
