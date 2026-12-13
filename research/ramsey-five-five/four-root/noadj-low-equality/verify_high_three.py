"""Rebuild and check the 21-vertex three-heavy mixed-intersection refutation."""
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import gzip
import json
import subprocess
from verify_low_equality import CNF, automorphisms, decode, digest
HERE=Path(__file__).resolve().parent

def build(core,n):
    q=range(3);s=range(3,n);link=range(3,16);f=CNF();e={}
    for x,y in combinations(range(n),2):
        if y<3:bit=-1
        elif x==0:bit=1 if y in link else -1
        elif x in link and y in link:bit=1 if y-3 in core[x-3] else -1
        else:bit=f.var()
        e[x,y]=e[y,x]=bit
    for size,sign in ((4,-1),(5,1)):
        for group in combinations(range(n),size):f.add(*(sign*e[x,y] for x,y in combinations(group,2)))
    slack={}
    deficit=22-n
    for x in range(1,n):
        slack[x]=[f.var() for _ in range(deficit)];cap=13 if x in q else 9
        for first,second in zip(slack[x],slack[x][1:]):f.add(first,-second)
        f.bounds([e[x,y] for y in range(n) if y!=x]+slack[x],cap,cap)
    f.bounds([z for row in slack.values() for z in row],deficit,deficit)
    if n<22:
        flags=[]
        for x,y in combinations(q,2):
            flags.append(f.thresholds([f.both(e[x,w],e[y,w]) for w in s],10)[10])
        for x,y in combinations(flags,2):f.add(-x,-y)
        mixed=[]
        for w in s:
            allred=f.both(f.both(e[0,w],e[1,w]),e[2,w])
            allblue=f.both(f.both(-e[0,w],-e[1,w]),-e[2,w])
            mixed.append(f.both(-allred,-allblue))
        f.add(f.thresholds(mixed,n-13)[n-13])
    for group in (range(1,3),range(16,n)):
        for x,y in zip(group,list(group)[1:]):f.lex([e[x,w] for w in link],[e[y,w] for w in link])
    first=[e[1,w]for w in link]
    for perm in automorphisms(core):
        row=[first[i] for i in perm]
        if row!=first:f.lex(first,row)
    for x in (1,2):
        for y in s:
            cc=f.thresholds([f.both(e[x,w],e[y,w]) for w in range(n) if w!=x and w!=y],5)
            f.add(-e[x,y],-cc[5]);f.add(-e[x,y],cc[4-deficit])
            for missing in range(deficit-1,-1,-1):f.add(-e[x,y],slack[x][missing],cc[4-missing])
    return f

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--catalog',type=Path,required=True);p.add_argument('--checker',type=Path,required=True)
    p.add_argument('--build-proofs',type=Path);p.add_argument('--order',type=int,choices=(20,21,22),default=21)
    a=p.parse_args()
    raw=(a.catalog/'r35_13.g6').read_bytes();assert len(raw.splitlines())==1
    f=build(decode(raw.splitlines()[0]),a.order)
    with TemporaryDirectory() as tmp:
        cnf=Path(tmp)/'case.cnf';proof=Path(tmp)/'case.drat';f.save(cnf)
        tag={20:'low-95-three',21:'high-three',22:'link-105-three'}[a.order]
        archive=HERE/'proofs'/(tag+'.drat.gz');manifest=HERE/(tag+'.json')
        if a.build_proofs:
            rr=subprocess.run([str(a.build_proofs.resolve()),'-q',str(cnf),str(proof)],capture_output=True)
            assert rr.returncode==20
            archive.write_bytes(gzip.compress(proof.read_bytes(),mtime=0))
            manifest.write_text(json.dumps([digest(raw),digest(cnf.read_bytes()),digest(proof.read_bytes())],indent=2)+'\n')
        else:proof.write_bytes(gzip.decompress(archive.read_bytes()))
        assert json.loads(manifest.read_text())==[digest(raw),digest(cnf.read_bytes()),digest(proof.read_bytes())]
        rr=subprocess.run([str(a.checker.resolve()),str(cnf),str(proof)],capture_output=True)
        assert rr.returncode==0 and b's VERIFIED' in rr.stdout
        print(f'{a.order}-{5*a.order-5}-three VERIFIED, {f.nvars} variables and {len(f.clauses)} clauses')
if __name__=='__main__':main()
