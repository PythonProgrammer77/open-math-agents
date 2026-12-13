"""Test a general four-part projection using bipartite minimum vertex covers."""
from collections import Counter
from hashlib import sha256
from itertools import combinations,combinations_with_replacement,permutations,product
from pathlib import Path
import argparse,json,subprocess
from transversal_cover import E,witness

def cases(maxpart=3):
    stats=Counter()
    for s in combinations_with_replacement(range(maxpart+1),4):
        lo=tuple(max(0,s[i]+s[j]-4) for i,j in E);hi=tuple(min(s[i],s[j]) for i,j in E)
        bad={c for c in product(*(range(a,b+1) for a,b in zip(lo,hi))) if witness(s,c) is None}
        maximal=[c for c in sorted(bad) if not any(c[:e]+(c[e]+1,)+c[e+1:] in bad for e in range(6))]
        stab=[p for p in permutations(range(4)) if tuple(s[i] for i in p)==s]
        for c in maximal:
            images={tuple(c[E.index(tuple(sorted((p[i],p[j]))))] for i,j in E) for p in stab}
            if c==min(images):yield s,c,len(images)

def encode(s,c):
    offset=list(range(4));vertices=[(i,k) for i in range(4) for k in range(s[i])];ids={};clauses=[]
    for cap,(i,j) in zip(c,E):
        vs=[(u,v,k) for u,v in [(i,j),(j,i)] for k in range(s[u])]
        for v in vs:ids[v]=len(ids)+1
        clauses.extend(tuple(-ids[a] for a in q) for q in combinations(vs,cap+1))
    for chosen in combinations(vertices,5):
        present={i for i,k in chosen}
        clauses.append(tuple(ids[i,j,k] for i,k in chosen for j in sorted(present-{i})))
    raw=(f'p cnf {len(ids)} {len(clauses)}\n'+''.join(' '.join(map(str,q))+' 0\n' for q in clauses)).encode()
    return raw,ids,vertices

def run(a):
    a.out.mkdir(exist_ok=True);log=[];counts=Counter()
    for idx,(s,c,orbit) in enumerate(cases(),1):
        raw,ids,vertices=encode(s,c);base=a.out/f'cap-{idx:03}';cnf=base.with_suffix('.cnf');proof=base.with_suffix('.drat');cnf.write_bytes(raw)
        cmd=[str(a.solver.resolve()),'-q',str(cnf),str(proof)]
        answer=subprocess.run(cmd,capture_output=True)
        rec=dict(s=s,cap=c,orbit=orbit,cnf=sha256(raw).hexdigest())
        if answer.returncode==20:
            q=subprocess.run([str(a.checker.resolve()),str(cnf),str(proof)],capture_output=True)
            assert b's VERIFIED' in q.stdout
            rec.update(status='UNSAT',proof=sha256(proof.read_bytes()).hexdigest())
        elif answer.returncode==10:
            chosen={int(w) for line in answer.stdout.decode().splitlines() if line.startswith('v ') for w in line.split()[1:] if int(w)>0}
            G={tuple(sorted((p,q))) for p,q in combinations(vertices,2) if p[0]!=q[0] and
               (ids[p[0],q[0],p[1]] in chosen or ids[q[0],p[0],q[1]] in chosen)}
            assert all(any(tuple(sorted(edge)) in G for edge in combinations(S,2)) for S in combinations(vertices,5))
            assert all(sum(k in chosen for v,k in ids.items() if set(v[:2])==set(e))<=n for e,n in zip(E,c))
            rec.update(status='SAT',red_edges=[list(map(list,e)) for e in sorted(G)])
        else:raise ValueError(answer.returncode)
        counts[rec['status']]+=1;log.append(rec)
    (a.out/'results.json').write_text(json.dumps(log,separators=(',',':'))+'\n')
    print('maximal forbidden label-capacity orbits',len(log),dict(counts))
    print('all labeled ordered-size maximal cases',sum(r['orbit'] for r in log))
    if counts['SAT']:
        r=min((r for r in log if r['status']=='SAT'),key=lambda z:(sum(z['s']),len(z['red_edges'])))
        print('smallest counterexample',r['s'],r['cap'],len(r['red_edges']),'red edges')
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('out',type=Path);ap.add_argument('--solver',required=True,type=Path);ap.add_argument('--checker',required=True,type=Path);run(ap.parse_args())
