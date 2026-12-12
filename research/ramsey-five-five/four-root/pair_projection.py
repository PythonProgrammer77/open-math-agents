"""Exact two-cell projection of a four-clique integer witness; stores checked exclusions."""
from itertools import combinations
from math import comb
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

class Formula:
    def __init__(self): self.variables=0;self.clauses=[]
    def fresh(self): self.variables+=1;return self.variables
    def exact(self,bits,k):
        n=len(bits)
        if not 0<=k<=n:self.clauses.append([]);return
        if k>n//2:bits=[-x for x in bits];k=n-k
        if k==0:self.clauses.extend([[-b] for b in bits]);return
        # s[i,j] is equivalent to "at least j of the first i are true".
        prev=[]
        for i,v in enumerate(bits,1):
            cur=[]
            for j in range(1,min(k+1,i)+1):
                z=self.fresh();cur.append(z)
                a=prev[j-1] if j<=len(prev) else None
                b=prev[j-2] if j>1 else None
                if a:self.clauses.append([-a,z])
                self.clauses.append(([-b] if b else [])+[-v,z])
                self.clauses.append([-z]+([a] if a else [])+[v])
                if b:self.clauses.append([-z]+([a] if a else [])+[b])
            prev=cur
        self.clauses.extend([[prev[k-1]],[-prev[k]]])
    def bytes(self):
        return (f"p cnf {self.variables} {len(self.clauses)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in self.clauses)).encode()

def setup(p,q,n,m,ep,epq,eq):
    colors={};unknown={};blocks=[[],[],[]];labels=[p]*n+[q]*m;N=4+n+m
    f=Formula()
    for a,b in combinations(range(N),2):
        if b<4:colors[a,b]=True
        elif a<4:colors[a,b]=bool(labels[b-4]>>a&1)
        else:
            v=f.fresh();unknown[a,b]=v
            blocks[int(a>=4+n)+int(b>=4+n)].append(v)
    for group in combinations(range(N),5):
        pairs=list(combinations(group,2))
        fixed={colors[e] for e in pairs if e in colors}
        vars=[unknown[e] for e in pairs if e in unknown]
        if True not in fixed:f.clauses.append(vars)
        if False not in fixed:f.clauses.append([-v for v in vars])
    for ids,k in zip(blocks,[ep,epq,eq]):f.exact(ids,k)
    return f,colors,unknown,blocks

def run(case,solver,checker,folder,seconds):
    f,colors,edges,blocks=setup(*case);p,q,n,m,ep,epq,eq=case
    with tempfile.TemporaryDirectory(dir=folder) as tmp:
        path=Path(tmp);cnf=path/"input.cnf";proof=path/"input.drat"
        cnf.write_bytes(f.bytes())
        try:res=subprocess.run([solver,str(cnf),str(proof)],capture_output=True,timeout=seconds)
        except subprocess.TimeoutExpired:return "UNKNOWN"
        if res.returncode==10:
            literals={int(s) for l in res.stdout.splitlines() if l.startswith(b"v ") for s in l.split()[1:]}
            assert all((v in literals)^(-v in literals) for v in edges.values())
            colors.update((pair,var in literals) for pair,var in edges.items())
            assert all({colors[e] for e in combinations(five,2)}=={False,True} for five in combinations(range(4+n+m),5))
            assert [sum(v in literals for v in block) for block in blocks]==[ep,epq,eq]
            return "SAT"
        assert res.returncode==20,res.stdout[-200:]
        test=subprocess.run([checker,str(cnf),str(proof)],capture_output=True,timeout=60)
        assert test.returncode==0 and b"s VERIFIED" in test.stdout
        dest=folder/("-".join(map(str,case)));dest.mkdir(exist_ok=True)
        shutil.copyfile(cnf,dest/"input.cnf");shutil.copyfile(proof,dest/"input.drat")
        return "UNSAT"

def main():
    a=argparse.ArgumentParser();a.add_argument("witness");a.add_argument("folder")
    a.add_argument("solver");a.add_argument("checker");a.add_argument("--seconds",default=5,type=int)
    v=a.parse_args();data=json.loads(Path(v.witness).read_text())
    w=data["witness"];sizes=data["populations"];folder=Path(v.folder);folder.mkdir(exist_ok=True)
    counts=Counter()
    for p,q in combinations(range(15),2):
        if not sizes[p]*sizes[q]:continue
        case=[p,q,sizes[p],sizes[q],w.get(f"e_{p}_{p}",0),w[f"e_{p}_{q}"],w.get(f"e_{q}_{q}",0)]
        outcome=run(case,v.solver,v.checker,folder,v.seconds)
        print(*case,outcome,flush=True);counts[outcome]+=1
    print(dict(counts))
if __name__=="__main__":main()
