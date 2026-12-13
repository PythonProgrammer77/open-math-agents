"""Certify unrestricted joint triple-cell feasibility at an exact reciprocal cutoff."""
from collections import Counter,defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations,permutations
from math import lcm
from pathlib import Path
import argparse,json,subprocess
from role_capacities import neighbors

E=tuple(combinations(range(4),2))


@lru_cache(None)
def images(a,b,mask):
    result=set()
    lit=[(u,v) for u in range(a) for v in range(b) if mask>>(u*b+v)&1]
    for p in permutations(range(a)):
        for q in permutations(range(b)):
            result.add(sum(1<<(p[u]*b+q[v]) for u,v in lit))
    return result


def data(folder):
    domains=defaultdict(lambda:defaultdict(set));scale=1
    for n in range(2,14):
        words=['A?','A_'] if n==2 else (folder/f'r35_{n}.g6').read_text().splitlines()
        for text in words:
            G=neighbors(text);h=sum(map(len,G))//2
            if not h:continue
            scale=lcm(scale,h)
            for x,y in combinations(range(n),2):
                if x not in G[y]:continue
                for u,v in ((x,y),(y,x)):
                    left=sorted(G[u]-{v});right=sorted(G[v]-{u});a,b=len(left),len(right)
                    if a>b:continue
                    mask=sum(1<<(i*b+j) for i,z in enumerate(left) for j,w in enumerate(right) if w in G[z])
                    domains[n,a,b][h].update(images(a,b,mask))
    return domains,scale


def weighted(domains,scale):
    values={}
    for key,classes in domains.items():
        n=key[0];masks={}
        for h,which in classes.items():
            score=(2*n-19)*(scale//h)
            for mask in which:
                if mask not in masks or score>masks[mask][0]:masks[mask]=(score,h)
        values[key]=masks
    return values


def instance(t,c,weights,scale,cut):
    sizes=tuple(x-1 for x in t)
    offsets=[sum(sizes[:i]) for i in range(5)]
    groups=[range(offsets[i],offsets[i+1]) for i in range(4)]
    mvars={};all_pairs=[];tables=[]
    for j,(a,b) in enumerate(E):
        table=weights[c[5-j],sizes[a],sizes[b]];tables.append(table)
        pair=[(x,y) for x in groups[a] for y in groups[b]];all_pairs.append(pair)
        for e in pair:mvars[e]=len(mvars)+1
    ceil=(cut[0]*scale+cut[1]-1)//cut[1]
    max_scores=[max(w for w,h in tab.values()) for tab in tables]
    budget=sum(max_scores)-ceil
    assert budget>=0
    clauses=[]
    for vs in combinations(range(sum(sizes)),5):
        clauses.append(tuple(mvars[e] for e in combinations(vs,2) if e in mvars))
    nextvar=len(mvars);cost_choices=[]
    for best,table,edge_group in zip(max_scores,tables,all_pairs):
        costs=sorted({best-score for score,h in table.values() if best-score<=budget})
        onehot={}
        for d in costs:nextvar+=1;onehot[d]=nextvar
        clauses.append(tuple(onehot.values()))
        clauses.extend((-u,-v) for u,v in combinations(onehot.values(),2));cost_choices.append(onehot)
        for pattern in range(1<<len(edge_group)):
            negate=tuple(-mvars[e] if pattern>>q&1 else mvars[e] for q,e in enumerate(edge_group))
            info=table.get(pattern)
            if info is not None and best-info[0]<=budget:negate+=(onehot[best-info[0]],)
            clauses.append(negate)
    def limit(j,loss,picked):
        if loss>budget:
            clauses.append(tuple(-p for p in picked));return
        if j==6:return
        for amount,var in cost_choices[j].items():limit(j+1,loss+amount,picked+(var,))
    limit(0,0,())
    encoded=('p cnf %d %d\n'%(nextvar,len(clauses))+''.join(' '.join(map(str,cl))+' 0\n' for cl in clauses)).encode()
    return encoded,groups,all_pairs,mvars,tables


def main():
    p=argparse.ArgumentParser();p.add_argument('catalog',type=Path);p.add_argument('failures',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--solver',type=Path,required=True);p.add_argument('--checker',type=Path,required=True)
    p.add_argument('--cut',default='3/2860');p.add_argument('--seconds',type=int,default=60);a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=True);proofdir=a.out/'proofs';proofdir.mkdir(exist_ok=True)
    domains,scale=data(a.catalog);W=weighted(domains,scale)
    cut=tuple(map(int,a.cut.split('/')));counts=Counter();records=[]
    rows=a.failures.read_text().splitlines()[1:]
    for line in rows:
        source=list(map(int,line.split()));idx=source[0];t=source[1:5];c=source[5:11]
        encoded,groups,all_edges,vars,tables=instance(t,c,W,scale,cut)
        stem=proofdir/str(idx);cnf=stem.with_suffix('.cnf');proof=stem.with_suffix('.drat');cnf.write_bytes(encoded)
        result=subprocess.run([str(a.solver.resolve()),'-q','-t',str(a.seconds),str(cnf),str(proof)],capture_output=True,text=True)
        rec={'id':idx,'t':t,'c':c,'cnf':sha256(encoded).hexdigest()}
        if result.returncode==10:
            true={int(w) for line in result.stdout.splitlines() if line.startswith('v ') for w in line.split()[1:] if int(w)>0}
            masks=[sum(1<<q for q,e in enumerate(pairs) if vars[e] in true) for pairs in all_edges]
            selected=[tb[m] for tb,m in zip(tables,masks)];score=sum(z[0] for z in selected)
            assert score*cut[1]>=scale*cut[0]
            assert all(any(vars.get(e) in true for e in combinations(v,2)) for v in combinations(range(sum(map(len,groups))),5))
            rec.update(result='SAT',masks=masks,h=[z[1] for z in reversed(selected)],score_scaled=score)
            proof.unlink(missing_ok=True);cnf.unlink()
        elif result.returncode==20:
            check=subprocess.run([str(a.checker.resolve()),str(cnf),str(proof)],capture_output=True)
            assert b's VERIFIED' in check.stdout and (check.returncode==0 or check.returncode==1 and b'c trivial UNSAT' in check.stdout),(idx,check.stdout[-1600:])
            rec.update(result='UNSAT',proof=sha256(proof.read_bytes()).hexdigest())
        else:rec.update(result='UNKNOWN',solver_status=result.returncode)
        records.append(rec);counts[rec['result']]+=1
        if len(records)%15==0:print('cases',len(records),dict(counts),flush=True)
        (a.out/'results.json').write_text(json.dumps({'scale':scale,'cut':cut,'rows':records},separators=(',',':'))+'\n')
    print('all',len(records),'cases',dict(counts),'denominator',scale)

if __name__=='__main__':main()
