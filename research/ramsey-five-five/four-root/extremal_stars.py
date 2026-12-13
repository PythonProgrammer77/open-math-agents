"""Couple both extremal neighborhoods on all crossings incident to a high neighbor of the root."""
from itertools import combinations
from pathlib import Path
from hashlib import sha256
import argparse,json,subprocess
from extremal_glue import groups,size
from link_roles import graph6
from pair_projection import Formula


def solve(A,B,folder,solver,checker,seconds,cuts=()):
    n=21;V=range(n);f=Formula();ha={i for i in V if A[i].bit_count()>=10};hb={i for i in V if B[i].bit_count()>=10}
    assert all(not(g[i]>>j&1) for g,H in ((A,ha),(B,hb)) for i,j in combinations(H,2))
    M={(i,j):f.fresh() for i in V for j in V if i in ha or j in hb};tested=0
    for col in (0,1):
        for k in range(1,5):
            bs=groups(B,1-col,5-k)
            for p in groups(A,col,k):
                for q in bs:
                    if any((i not in ha) for i in p) and any((j not in hb) for j in q):continue
                    f.clauses.append([(-1 if col else 1)*M[i,j] for i in p for j in q]);tested+=1
    for g,H,rows in ((A,ha,[[M.get((i,j)) for j in V] for i in V]),(B,hb,[[-M[i,j] if (i,j) in M else None for i in V] for j in V])):
        for i in V:
            present=[q for q in rows[i] if q is not None];missing=n-len(present);degree=g[i].bit_count()
            size(f,present,18-degree-missing,22-degree)
        marked={}
        for i,j in combinations(V,2):
            if i not in H and j not in H:continue
            adj=(g[i]>>j)&1
            true_common=(g[i]&g[j]).bit_count() if adj else sum(k!=i and k!=j and not((g[i]|g[j])>>k&1) for k in V)
            crosses=[]
            for u,v in zip(rows[i],rows[j]):
                if u is None or v is None:continue
                p,q=(u,v) if adj else (-u,-v);z=f.fresh();f.clauses.extend([[-p,-q,z],[p,-z],[q,-z]]);crosses.append(z)
            # Same-color triangles containing the center and a known high edge have no second high edge.
            if adj:size(f,crosses,0,8-true_common)
            else:
                size(f,crosses,0,13-true_common)
                if i in H and j in H:
                    heavy=f.fresh();marked[i,j]=heavy
                    start=len(f.clauses);size(f,crosses,0,9-true_common)
                    for clause in f.clauses[start:]:clause.append(heavy)
        for i in H:
            incident=[v for pair,v in marked.items() if i in pair]
            for p,q in combinations(incident,2):f.clauses.append([-p,-q])
    for forbidden in cuts:
        f.clauses.append([(-1 if color else 1)*M[i,j] for i,j,color in forbidden])
    with folder.with_suffix('.cnf').open('w') as out:
        print('p cnf',f.variables,len(f.clauses),file=out)
        for row in f.clauses:print(*row,0,file=out)
    cnf=folder.with_suffix('.cnf');proof=folder.with_suffix('.drat');p=subprocess.run([str(solver),'-q','-t',str(seconds),str(cnf),str(proof)],capture_output=True,text=True)
    data={'cnf_sha256':sha256(cnf.read_bytes()).hexdigest(),'crossing_edges':len(M),'cuts':len(cuts),'mixed_five_constraints':tested,'variables':f.variables,'clauses':len(f.clauses)}
    if p.returncode==10:
        values={int(v) for s in p.stdout.splitlines() if s.startswith('v ') for v in s.split()[1:] if int(v)>0}
        assert all(any((v>0)==(abs(v) in values) for v in row) for row in f.clauses)
        data['result']='SAT';data['crossings']=[''.join('?' if (i,j) not in M else str(int(M[i,j] in values)) for j in V) for i in V]
        proof.unlink(missing_ok=True)
    elif p.returncode==20:
        ck=subprocess.run([str(checker),str(cnf),str(proof)],capture_output=True);assert ck.returncode==0 and b's VERIFIED' in ck.stdout
        data['result']='verified UNSAT';data['proof_sha256']=sha256(proof.read_bytes()).hexdigest();folder.with_suffix('.verified').write_bytes(ck.stdout)
    else:assert p.returncode==0;data['result']='UNKNOWN';data['seconds']=seconds
    folder.with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n');print(folder,len(M),data['result'])

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('donors',type=Path);p.add_argument('output',type=Path);p.add_argument('solver',type=Path);p.add_argument('checker',type=Path);p.add_argument('--seconds',type=int,default=18);z=p.parse_args()
    gs=list(map(graph6,z.donors.read_text().splitlines()));z.output.mkdir(exist_ok=True)
    for i in range(len(gs)):
        for j in range(i,len(gs)):solve(gs[i],gs[j],z.output/f'{i}-{j}',z.solver,z.checker,z.seconds)
