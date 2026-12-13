"""Refute the four-heavy degree sum 85 at a 96-triangle degree-20 root."""
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,gzip,json,subprocess
from verify_low_equality import CNF,automorphisms,decode,digest
HERE=Path(__file__).resolve().parent

def build(core,A):
    f=CNF();c=len(core);q=range(4);s=range(4,20);link=range(4,4+c);e={}
    for u,v in combinations(range(20),2):
        if v<4:out=-1
        elif u==0:out=1 if v in link else -1
        elif u in link and v in link:out=1 if v-4 in core[u-4] else -1
        else:out=f.var()
        e[u,v]=e[v,u]=out
    for k,l in ((4,-1),(5,1)):
        for group in combinations(range(20),k):f.add(*(l*e[x,y] for x,y in combinations(group,2)))
    sl=[]
    for x in s:
        row=[e[x,y] for y in range(20) if y!=x]
        if A==49:
            slack=f.var();sl.append(slack);row.append(slack)
        f.bounds(row,9,9)
    if sl:f.bounds(sl,1,1)
    for i in range(1,4):f.bounds([e[i,x] for x in s],10,c)
    f.bounds([e[i,x] for i in q for x in s],A,A)
    single=[];allfour=[];three=[[] for _ in q]
    for x in s:
        f.add(*(e[x,i] for i in q))
        for m in (1,2,4,8,7,11,13,14,15):
            bits=[e[x,i] if m>>i&1 else -e[x,i] for i in q]
            wire=f.both(f.both(bits[0],bits[1]),f.both(bits[2],bits[3]))
            if m.bit_count()==1:single.append(wire)
            elif m==15:allfour.append(wire)
            else:
                for i in q:
                    if m>>i&1:three[i].append(wire)
    f.bounds(single,0,49-A)
    f.bounds(single+allfour,0,54-A)
    for row in three:f.bounds(row+allfour+allfour,0,17)
    for group in (range(1,4),range(4+c,20)):
        for u,v in zip(group,list(group)[1:]):f.lex([e[u,w] for w in link],[e[v,w] for w in link])
    first=[e[1,x] for x in link]
    for perm in automorphisms(core):
        moved=[first[i] for i in perm]
        if moved!=first:f.lex(first,moved)
    for v in range(1,4):
        deg=f.thresholds([e[v,x] for x in s],13)
        for w in s:
            shared=f.thresholds([f.both(e[v,x],e[w,x]) for x in range(20) if x!=v and x!=w],5)
            f.add(-e[v,w],-shared[5])
            for d in range(10,c+1):f.add(-e[v,w],-deg[d],shared[d-9])
    return f
def main():
    p=argparse.ArgumentParser();p.add_argument('--catalog',required=True,type=Path);p.add_argument('--checker',required=True,type=Path);p.add_argument('--build-proofs',type=Path);a=p.parse_args()
    manifest=HERE/'sum-85.json';record={'catalog':{},'cases':{}} if a.build_proofs else json.loads(manifest.read_text())
    with TemporaryDirectory() as tmp:
        cf=Path(tmp)/'case.cnf';dr=Path(tmp)/'case.drat'
        for c in (13,12):
            raw=(a.catalog/f'r35_{c}.g6').read_bytes();rows=raw.splitlines();assert len(rows)==(1 if c==13 else 12)
            if a.build_proofs:record['catalog'][str(c)]=digest(raw)
            assert record['catalog'][str(c)]==digest(raw)
            for idx,rr in enumerate(rows,1):
                for A in range(48,min(49,4*c)+1):
                    tag=f'sum85-{A}-{c}-{idx}';f=build(decode(rr),A);f.save(cf);dest=HERE/'proofs'/(tag+'.drat.gz')
                    if a.build_proofs:
                        run=subprocess.run([str(a.build_proofs.resolve()),'-q',str(cf),str(dr)],capture_output=True);assert run.returncode==20,(tag,run.returncode)
                        dest.write_bytes(gzip.compress(dr.read_bytes(),mtime=0));record['cases'][tag]=[digest(cf.read_bytes()),digest(dr.read_bytes())]
                    else:dr.write_bytes(gzip.decompress(dest.read_bytes()))
                    assert record['cases'][tag]==[digest(cf.read_bytes()),digest(dr.read_bytes())]
                    run=subprocess.run([str(a.checker.resolve()),str(cf),str(dr)],capture_output=True);assert run.returncode==0 and b's VERIFIED' in run.stdout,tag
                    print(f'{tag} VERIFIED, {f.nvars} variables, {len(f.clauses)} clauses',flush=True)
    assert len(record['cases'])==14
    if a.build_proofs:manifest.write_text(json.dumps(record,indent=2)+'\n')
    print('All 14 85-degree-sum core cases verified.')
if __name__=='__main__':main()
