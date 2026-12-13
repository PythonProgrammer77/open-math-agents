"""Independently enumerate the degree-20 P=48 cases and replay every local refutation."""
from itertools import combinations
from pathlib import Path
from collections import Counter
from tempfile import TemporaryDirectory
from hashlib import sha256
import gzip,subprocess,argparse
from all_masks import candidates,mapped,eq
from masks import populations,E
from pinned import build,decode

def canonical(a,b):
    return min((mapped(tuple(a),p),mapped(tuple(b),p)) for p in eq)
def main():
    p=argparse.ArgumentParser();p.add_argument('--catalog',required=True,type=Path);p.add_argument('--checker',required=True,type=Path);p.add_argument('--proofs',type=Path,default=Path(__file__).resolve().parent)
    a=p.parse_args();root=a.proofs
    rows=candidates(0)
    ca={canonical(A,B) for A,B,c,h in rows}
    cb=set()
    for m,Y,T,c,b,h in populations():
        A=Y+tuple(15^(1<<i) for i in T)+(15,)*m
        B=tuple(1<<i for i in range(4) for _ in range(3))+tuple((1<<i)|(1<<j) for ((i,j),n) in zip(E,b) for _ in range(n))
        cb.add(canonical(A,B))
    assert len(ca)==len(rows) and cb==ca
    print('Two independent counts of the joint A,B orbits:',len(ca))
    sources=sorted(set(A for A,B,c,h in rows))
    cases=0;by=Counter()
    data={}
    for n in (12,13):
        r=(a.catalog/f'r35_{n}.g6').read_bytes()
        assert sha256(r).hexdigest()=={12:'322e7a54e67f4201bd37998ab420afb3eee41b1dcd6b277b7f055bda152da95e',13:'eb4d3f787f07ed14c0a82a83bee170ed096c24b6a7e971fded185ca1a760798f'}[n]
        data[n]=r.splitlines()
        assert len(data[n])=={12:12,13:1}[n]
    with TemporaryDirectory() as tmp:
        cnf=Path(tmp)/'case.cnf';drat=Path(tmp)/'case.drat'
        for idx,A in enumerate(sources):
            n=sum(m.bit_count()>=3 for m in A)
            for donor,row in enumerate(data[n],1):
                f=build(A,decode(row));f.save(cnf)
                path=root/f'pin-48-{idx}-{donor}.drat.gz'
                drat.write_bytes(gzip.decompress(path.read_bytes()))
                result=subprocess.run([str(a.checker.resolve()),str(cnf),str(drat)],capture_output=True)
                assert (result.returncode==0 or (result.returncode==1 and b'c trivial UNSAT' in result.stdout)) and b's VERIFIED' in result.stdout,(idx,donor,result.stdout[-300:])
                cases+=1;by[n]+=1
                print(idx,donor,sha256(cnf.read_bytes()).hexdigest(),sha256(drat.read_bytes()).hexdigest(),flush=True)
    assert len(sources)==21 and cases==98
    print('Complete:',len(sources),'red source multisets,',cases,'verified DRAT proofs, by donor order',sorted(by.items()))
if __name__=='__main__':main()
