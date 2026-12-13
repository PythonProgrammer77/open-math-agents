"""Test the two matching-capacity profiles admitting a general 4-partite blue-five-free graph."""
from itertools import combinations
from hashlib import sha256
from pathlib import Path
import argparse,json,subprocess,sys
from transversal_cover import matching,E

def solve(s,cap,pool,out,solver,checker):
    vertices=[(i,k) for i in range(4) for k in range(s[i])]
    vars={};clauses=[];choices=[]
    for index,((i,j),limit) in enumerate(zip(E,cap)):
        edges=[((i,u),(j,v)) for u in range(s[i]) for v in range(s[j])]
        for ed in edges:vars[ed]=len(vars)+1
        allowed=pool[s[i],s[j],limit];choices.append(allowed)
        for mask in range(1<<len(edges)):
            if mask not in allowed:clauses.append([(-1 if mask>>p&1 else 1)*vars[ed] for p,ed in enumerate(edges)])
    for vs in combinations(vertices,5):
        clauses.append([vars[e] for e in combinations(vs,2) if e in vars])
    raw=(f'p cnf {len(vars)} {len(clauses)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in clauses)).encode()
    cnf=out.with_suffix('.cnf');proof=out.with_suffix('.drat')
    cnf.write_bytes(raw);p=subprocess.run([str(solver),'-q',str(cnf),str(proof)],capture_output=True)
    info=dict(s=s,cap=cap,cnf=sha256(raw).hexdigest(),variables=len(vars),clauses=len(clauses))
    if p.returncode==20:
        q=subprocess.run([str(checker),str(cnf),str(proof)],capture_output=True)
        assert b's VERIFIED' in q.stdout
        info.update(result='UNSAT',proof=sha256(proof.read_bytes()).hexdigest())
    else:
        assert p.returncode==10
        pos={int(w) for line in p.stdout.decode().splitlines() if line.startswith('v ') for w in line.split()[1:] if int(w)>0}
        G={e for e,v in vars.items() if v in pos}
        assert all(any(e in G for e in combinations(vs,2)) for vs in combinations(vertices,5))
        entries=[]
        for (i,j),A in zip(E,choices):
            m=sum(((((i,k),(j,l)) in G)<<(k*s[j]+l)) for k in range(s[i]) for l in range(s[j]))
            entries.append([m,*A[m]])
        info.update(result='SAT',actual_matrices_and_roles=entries)
    return info

def main():
    p=argparse.ArgumentParser();p.add_argument('catalog',type=Path);p.add_argument('encoder',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--solver',type=Path,required=True);p.add_argument('--checker',type=Path,required=True);a=p.parse_args()
    sys.path.insert(0,str(a.encoder.resolve()));from exact_frames import data
    domain,_=data(a.catalog);a.out.mkdir(exist_ok=True);all_results=[]
    for mode in ('actual_donors','edge_counts'):
        pool={}
        for (n,i,j),hs in domain.items():
            for h,masks in hs.items():
                def size(m):return matching(tuple((m>>(k*j))&((1<<j)-1) for k in range(i)),(1<<j)-1)
                cap_by_mask={m:size(m) for m in masks};maximum=max(cap_by_mask.values())
                for lim in range(4):
                    d=pool.setdefault((i,j,lim),{})
                    if mode=='edge_counts' and maximum>lim:continue
                    for m,mm in cap_by_mask.items():
                        if mm<=lim:d.setdefault(m,(n,h,mm,maximum))
        for idx,(s,cap) in enumerate([((2,2,3,3),(1,1,1,1,1,2)),((2,3,3,3),(1,1,1,2,2,2))],1):
            info=solve(s,cap,pool,a.out/f'{mode}-{idx}',a.solver.resolve(),a.checker.resolve())
            info['mode']=mode;all_results.append(info);print(mode,s,info['result'],info.get('actual_matrices_and_roles',''))
    (a.out/'results.json').write_text(json.dumps(all_results,indent=2)+'\n')
if __name__=='__main__':main()
