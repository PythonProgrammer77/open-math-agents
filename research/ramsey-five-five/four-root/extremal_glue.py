"""Fix both extremal 21-vertex links, encoding only their 441 crossing edge colors."""
from dataclasses import dataclass
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse
import json
import subprocess

from link_roles import graph6
from pair_projection import Formula
from saturated_zero import encode_g6


def groups(g,sign,k):
    return [q for q in combinations(range(len(g)),k) if all((g[a]>>b&1)==sign for a,b in combinations(q,2))]


def size(f,values,lo,hi):
    lo=max(0,lo);hi=min(len(values),hi)
    if hi<lo:f.clauses.append([]);return
    f.exact(values+[f.fresh() for _ in range(hi-lo)],hi)


def build(A,B):
    n=21;f=Formula();ends=range(n)
    for g in (A,B):
        assert len(g)==n and sum(v.bit_count() for v in g)==200
        assert not groups(g,1,4) and not groups(g,0,5)
        high=[i for i,mask in enumerate(g) if mask.bit_count()>=10]
        assert all(not(g[i]>>j&1) for i,j in combinations(high,2))
    M=[[f.fresh() for j in ends] for i in ends]
    for color in (0,1):
        for k in range(1,5):
            ar=groups(A,color,k);br=groups(B,1-color,5-k)
            for a in ar:
                for b in br:
                    f.clauses.append([(-1 if color else 1)*M[i][j] for i in a for j in b])
    # The row is red edges A->B. In the transposed instance a blue edge is true.
    for g,rows in ((A,M),(B,[[-M[i][j] for i in ends] for j in ends])):
        for i,row in enumerate(rows):
            local=g[i].bit_count();size(f,row,18-local,22-local)
        for i,j in combinations(ends,2):
            if not(g[i]>>j&1) or max(g[i].bit_count(),g[j].bit_count())<10:continue
            # The third edge of a triangle with an already high edge at the root is low.
            cap=8-(g[i]&g[j]).bit_count();inter=[]
            for a,b in zip(rows[i],rows[j]):
                z=f.fresh();f.clauses.append([-a,-b,z]);inter.append(z)
            size(f,inter,0,cap)
    return f,M


def verify_solution(A,B,M,lines):
    pos={int(v) for l in lines if l.startswith('v ') for v in l.split()[1:] if int(v)>0}
    edge={}
    for i,j in combinations(range(43),2):
        if i==0:col=int(j<=21)
        elif j<=21:col=A[i-1]>>(j-1)&1
        elif i>21:col=1-(B[i-22]>>(j-22)&1)
        else:col=int(M[i-1][j-22] in pos)
        edge[i,j]=col
    assert not any(len({edge[k] for k in combinations(q,2)})==1 for q in combinations(range(43),5))
    return encode_g6(edge,43)


def main():
    ap=argparse.ArgumentParser();ap.add_argument('examples',type=Path);ap.add_argument('out',type=Path)
    ap.add_argument('--a',type=int,required=True);ap.add_argument('--b',type=int,required=True)
    ap.add_argument('--solver',type=Path);ap.add_argument('--checker',type=Path);ap.add_argument('--seconds',type=int,default=30)
    z=ap.parse_args();data=z.examples.read_text().splitlines();A,B=[graph6(data[i]) for i in (z.a,z.b)]
    folder=z.out;folder.mkdir(exist_ok=True);stem=folder/f'{z.a}-{z.b}';cnf=stem.with_suffix('.cnf');proof=stem.with_suffix('.drat');f,M=build(A,B)
    with cnf.open('w') as w:
        print('p cnf',f.variables,len(f.clauses),file=w)
        for row in f.clauses:print(*row,0,file=w)
    info={'donors':[z.a,z.b],'crossing_colors':441,'variables':f.variables,'clauses':len(f.clauses),'cnf_sha256':sha256(cnf.read_bytes()).hexdigest()}
    if z.solver:
        proc=subprocess.run([str(z.solver),'-q','-t',str(z.seconds),str(cnf),str(proof)],capture_output=True,text=True)
        if proc.returncode==10:
            stem.with_suffix('.g6').write_text(verify_solution(A,B,M,proc.stdout.splitlines())+'\n');info['result']='verified graph'
        elif proc.returncode==20 and z.checker:
            p=subprocess.run([str(z.checker),str(cnf),str(proof)],capture_output=True,text=True)
            assert p.returncode==0 and 's VERIFIED' in p.stdout
            stem.with_suffix('.verified').write_text(p.stdout);info['result']='verified UNSAT';info['proof_sha256']=sha256(proof.read_bytes()).hexdigest()
        else:
            assert proc.returncode==0;info['result']='UNKNOWN';info['seconds']=z.seconds
            if proof.exists() and not proof.stat().st_size:proof.unlink()
    print(json.dumps(info,indent=2));stem.with_suffix('.json').write_text(json.dumps(info,indent=2)+'\n')
if __name__=='__main__':main()
