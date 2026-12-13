"""Test the exact, simultaneous block totals of three or more nonempty cells.
SAT and UNSAT answers are checked independently. Timeouts stay in the ledger.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import argparse
import hashlib
import json
import shutil
import subprocess
import tempfile
from pair_projection import Formula


def one(data,cells,solver,checker,dest,seconds):
    w=data["witness"]
    labels=[p for p in cells for _ in range(data["populations"][p])]
    n=4+len(labels); f=Formula();free={};fixed={}
    blocks={p:[] for p in combinations_with_replacement(cells,2)}
    for a,b in combinations(range(n),2):
        if a<4:fixed[a,b]=(b<4 or bool(labels[b-4]>>a&1))
        else:
            key=labels[a-4],labels[b-4]
            v=f.fresh();free[a,b]=v;blocks[key].append(v)
    for group in combinations(range(n),5):
        pairs=list(combinations(group,2));colors={fixed[p] for p in pairs if p in fixed}
        variables=[free[p] for p in pairs if p in free]
        if True not in colors:f.clauses.append(variables)
        if False not in colors:f.clauses.append([-z for z in variables])
    for (a,b),vs in blocks.items():f.exact(vs,w.get(f"e_{a}_{b}",0))
    key='-'.join(map(str,cells))
    with tempfile.TemporaryDirectory(dir=dest) as tmp:
        folder=Path(tmp);cnf=folder/"input.cnf";proof=folder/"proof.drat";cnf.write_bytes(f.bytes())
        try:res=subprocess.run([solver,str(cnf),str(proof)],capture_output=True,timeout=seconds)
        except subprocess.TimeoutExpired:return key,n,"UNKNOWN",None
        if res.returncode==10:
            literals={int(z) for l in res.stdout.splitlines() if l.startswith(b"v ") for z in l.split()[1:]}
            assert all((v in literals)^(-v in literals) for v in free.values())
            color=dict(fixed);color.update({p:v in literals for p,v in free.items()})
            assert all({color[p] for p in combinations(group,2)}=={False,True} for group in combinations(range(n),5))
            for (a,b),values in blocks.items():assert sum(v in literals for v in values)==w.get(f"e_{a}_{b}",0)
            # Encode the actual labeled verification graph as a graph6 record.
            bits=''.join(str(int(color[i,j])) for j in range(n) for i in range(j));bits+='0'*(-len(bits)%6)
            g6=chr(n+63)+''.join(chr(63+int(bits[k:k+6],2)) for k in range(0,len(bits),6))
            return key,n,"SAT",g6
        assert res.returncode==20
        verified=subprocess.run([checker,str(cnf),str(proof)],capture_output=True,timeout=90)
        assert b"s VERIFIED" in verified.stdout and verified.returncode==0
        save=dest/key;save.mkdir(exist_ok=True);shutil.copyfile(cnf,save/"input.cnf");shutil.copyfile(proof,save/"proof.drat")
        return key,n,"UNSAT",hashlib.sha256(proof.read_bytes()).hexdigest()


if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("point");ap.add_argument("folder");ap.add_argument("solver");ap.add_argument("checker")
    ap.add_argument("--count",type=int,default=3);ap.add_argument("--seconds",type=float,default=3)
    ap.add_argument("--jobs",type=int,default=2);ap.add_argument("--only")
    a=ap.parse_args();data=json.loads(Path(a.point).read_text());dest=Path(a.folder);dest.mkdir(exist_ok=True)
    groups=list(combinations((q for q,n in enumerate(data["populations"]) if n),a.count))
    if a.only:groups=[tuple(map(int,s.split('-'))) for s in Path(a.only).read_text().split()]
    counts=Counter()
    def run(g):return one(data,g,a.solver,a.checker,dest,a.seconds)
    with ThreadPoolExecutor(a.jobs) as pool:
        for key,n,status,cert in pool.map(run,groups):
            counts[status]+=1;print(key,n,status,cert if cert else "-",flush=True)
    print(dict(counts))
