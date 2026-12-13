"""Independent label-column enumeration and direct matching-clause graph certificate."""
from collections import Counter,defaultdict
from hashlib import sha256
from itertools import combinations,combinations_with_replacement,permutations,product
from pathlib import Path
import argparse,json,subprocess

E=tuple(combinations(range(4),2))


def label_demands():
    fits=defaultdict(set)
    # A label is one of 16 subsets of parts. Four unordered label columns,
    # with replacement, enumerate all placements of the four colors.
    for columns in combinations_with_replacement(range(16),4):
        s=tuple(sum(p>>i&1 for p in columns) for i in range(4))
        if max(s)>3 or s!=tuple(sorted(s)):continue
        demands=tuple(sum(((p>>i)&(p>>j)&1) for p in columns) for i,j in E)
        fits[s].add(demands)
    return fits


def maxima():
    fits=label_demands();records={};bad_total=0;maximum_total=0
    for s in combinations_with_replacement(range(4),4):
        options=[range(max(0,s[i]+s[j]-4),min(s[i],s[j])+1) for i,j in E]
        bad=[cap for cap in product(*options) if not any(all(k<=m for k,m in zip(r,cap)) for r in fits[s])]
        bad_total+=len(bad);top=[]
        for cand in sorted(bad,key=lambda c:(-sum(c),c)):
            if not any(all(k<=q for k,q in zip(cand,other)) for other in top):top.append(cand)
        maximum_total+=len(top)
        stabilizers=[perm for perm in permutations(range(4)) if all(s[i]==s[p] for i,p in enumerate(perm))]
        for cap in top:
            images={tuple(cap[E.index(tuple(sorted((p[i],p[j]))))] for i,j in E) for p in stabilizers}
            records[s,min(images)]=len(images)
    print('all sorted size vectors',len(fits),'labeled deficient capacity profiles',bad_total,'maximal ordered profiles',maximum_total,'maximal profile orbits',len(records))
    return records


def graph_formula(s,cap):
    groups=[];N=0
    for size in s:groups.append(range(N,N+size));N+=size
    var={};clauses=[]
    for (i,j),limit in zip(E,cap):
        for edge in product(groups[i],groups[j]):var[edge]=len(var)+1
        k=limit+1
        for first in combinations(groups[i],k):
            for second in permutations(groups[j],k):
                clauses.append(tuple(-var[u,v] for u,v in zip(first,second)))
    for five in combinations(range(N),5):
        clauses.append(tuple(var[uv] for uv in combinations(five,2) if uv in var))
    raw=('p cnf %d %d\n'%(len(var),len(clauses))+''.join(' '.join(map(str,c))+' 0\n' for c in clauses)).encode()
    return raw,var,groups


def audit_witness(s,cap,red):
    vertices=[(i,j) for i,size in enumerate(s) for j in range(size)];red={tuple(sorted(e)) for e in red}
    assert all(i!=k for ((i,j),(k,l)) in red)
    assert all(any(pair in red for pair in combinations(five,2)) for five in combinations(vertices,5))
    for (i,j),limit in zip(E,cap):
        sides=[edge for edge in red if {v[0] for v in edge}=={i,j}]
        assert not any(len(set(v for e in m for v in e))==2*(limit+1) for m in combinations(sides,limit+1))


def main():
    p=argparse.ArgumentParser();p.add_argument('original',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--solver',required=True,type=Path);p.add_argument('--checker',required=True,type=Path);a=p.parse_args()
    a.out.mkdir(exist_ok=True);rows=json.loads(a.original.read_text());reported={(tuple(r['s']),tuple(r['cap'])):r for r in rows}
    independent=maxima();assert {k:r['orbit'] for k,r in reported.items()}==independent
    stats=Counter();records=[]
    for index,((s,cap),orbit) in enumerate(sorted(independent.items()),1):
        raw,ids,groups=graph_formula(s,cap);stem=a.out/f'{index:02}'
        cnf=stem.with_suffix('.cnf');proof=stem.with_suffix('.drat');cnf.write_bytes(raw)
        run=subprocess.run([str(a.solver.resolve()),'-q',str(cnf),str(proof)],capture_output=True)
        rec={'s':s,'cap':cap,'orbit':orbit,'cnf':sha256(raw).hexdigest()}
        if run.returncode==10:
            result='SAT'
            positives={int(t) for line in run.stdout.splitlines() if line.startswith(b'v ') for t in line.split()[1:] if int(t)>0}
            position={v:(i,j) for i,g in enumerate(groups) for j,v in enumerate(g)}
            edges=[(position[u],position[v]) for (u,v),k in ids.items() if k in positives]
            audit_witness(s,cap,edges);rec['red_edges']=edges
            original=[[tuple(v) for v in e] for e in reported[s,cap]['red_edges']];audit_witness(s,cap,original)
            proof.unlink(missing_ok=True)
        else:
            assert run.returncode==20;result='UNSAT'
            check=subprocess.run([str(a.checker.resolve()),str(cnf),str(proof)],capture_output=True)
            assert b's VERIFIED' in check.stdout and (check.returncode==0 or check.returncode==1 and b'c trivial UNSAT' in check.stdout)
            rec['proof']=sha256(proof.read_bytes()).hexdigest()
        assert result==reported[s,cap]['status'];rec['status']=result;records.append(rec);stats[result]+=1
    (a.out/'results.json').write_text(json.dumps(records,separators=(',',':'))+'\n')
    print('independent direct edge/matching clauses',dict(stats),'and all supplied 28 statuses agree')

if __name__=='__main__':main()
