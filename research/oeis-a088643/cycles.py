"""Find stalled paths that satisfy all two-sided successor comparisons.
The SAT variables give a hypothetical path. Every positive answer is replayed
with elementary integer arithmetic before being saved.
"""
from pathlib import Path
import json, math, subprocess, time, sys
from itertools import combinations
D=Path(__file__).resolve().parent
SOLVER=Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical'

def solve(n,budget=10,omitted=(),terminal=None):
    begin=time.monotonic();p={k for k in range(2,2*n) if all(k%j for j in range(2,math.isqrt(k)+1))}; adj={x:[y for y in range(1,n+1) if x!=y and x+y in p] for x in range(1,n+1)}
    V={i:i for i in range(1,n+1)}; E={}; s=n
    for x,neighbors in adj.items():
        for y in [0]+[z for z in neighbors if z!=n]:s+=1;E[x,y]=s
    clauses=[[V[n]],[-v for v in V.values()]]
    def atmost(options):clauses.extend([[-a,-b] for a,b in combinations(options,2)])
    for x in V:
        ao=[v for (i,j),v in E.items() if i==x];ai=[v for (i,j),v in E.items() if j==x];atmost(ao);atmost(ai);clauses.append([-V[x]]+ao)
        if x!=n:clauses.append([-V[x]]+ai)
        for v in ao+ai:clauses.append([-v,V[x]])
    if omitted:
        clauses.extend([[-V[x]] if x in omitted else [V[x]] for x in V])
    if terminal:clauses.append([E[terminal,0]])
    end=[v for (x,y),v in E.items() if y==0];atmost(end);clauses.append(end)
    for x,neighbors in adj.items():
        for z in neighbors:
            allowed=[v for (i,j),v in E.items() if i==x and j>=z];clauses.append([-V[x],V[z]]+allowed)
            if x<z:clauses.append([-V[x],-V[z]]+allowed+[v for (i,j),v in E.items() if i==z and j>=x])
    refinements=0
    while True:
        left=budget-(time.monotonic()-begin)
        if left<=0:return dict(n=n,status='budget',cuts=refinements)
        data=f'p cnf {s} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses)
        try:r=subprocess.run([str(SOLVER),'-q'],input=data,capture_output=True,text=True,timeout=left)
        except subprocess.TimeoutExpired:return dict(n=n,status='budget',cuts=refinements)
        if r.returncode==20:return dict(n=n,status='unsat',cuts=refinements)
        assert r.returncode==10,(r.returncode,r.stderr,r.stdout[:200]); vals={int(v) for l in r.stdout.splitlines() if l.startswith('v ') for v in l[2:].split() if int(v)>0};out={x:y for (x,y),v in E.items() if v in vals};visited={x for x in V if V[x] in vals}; assert set(out)==visited
        walk=[];x=n
        while x:assert x not in walk;walk.append(x);x=out[x]
        if omitted and terminal and refinements==0:
            model=dict(n=n,omitted=sorted(set(V)-visited),terminal=walk[-1],edges=out,path=walk)
            (D/("relaxed-"+str(n)+"-"+str(terminal)+"-"+"_".join(map(str,omitted))+".json")).write_text(json.dumps(model))
        other=set(out)-set(walk)
        if not other:
            missing=set(V)-visited
            assert missing and all(v+w in p for v,w in zip(walk,walk[1:]))
            assert all(x+u not in p or out[x]>u for u in missing for x in walk)
            assert all(i+j not in p or out[i]>=j or out[j]>=i for i,j in combinations(walk,2))
            assert all(sorted([u for u in missing if walk[-1]+u in p])==[] for _ in [0]);return dict(n=n,status='witness',path=walk,omitted=sorted(missing),cuts=refinements)
        while other:
            start=next(iter(other));cycle=[];x=start
            while x in other:other.remove(x);cycle.append(-E[x,out[x]]);x=out[x]
            assert x==start;clauses.append(cycle);refinements+=1

if __name__=='__main__':
    path=D/'cycle-scan.jsonl';start=int(sys.argv[1]);stop=int(sys.argv[2]);budget=float(sys.argv[3]);
    with path.open('a') as log:
        for n in range(start,stop):
            r=solve(n,budget);log.write(json.dumps(r)+'\n');log.flush();print(r,flush=True)
            if r['status']=='witness':break
