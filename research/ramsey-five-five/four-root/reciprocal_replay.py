"""Build or independently replay the minimum failing threshold for each population frame."""
import argparse, hashlib, io, json, subprocess, sys, tarfile, tempfile
from pathlib import Path


def run(args):
    sys.path.insert(0,str(args.encoder.resolve()))
    from exact_frames import data,weighted,instance
    individual={}
    for line in args.pending.read_text().splitlines()[1:]:
        case,*v=map(int,line.split());t,c,s,n=v[:4],v[4:10],v[10],v[11]
        if case not in individual:individual[case]=[t,c,s,n,1]
        else:
            rec=individual[case];assert rec[0]==t and rec[1]==c and s>=rec[2]
            rec[3]+=n;rec[4]+=1
    domains,scale=data(args.catalog)
    assert scale==5354228880
    weights=weighted(domains,scale)
    mode='r:gz' if args.verify else 'w:gz'
    archive=tarfile.open(args.bundle,mode)
    expected={} if not args.verify else json.load(archive.extractfile('manifest.json'))
    rows=[];total=0;steps=0
    def store(name,b):
        info=tarfile.TarInfo(name);info.size=len(b);archive.addfile(info,io.BytesIO(b))
    with tempfile.TemporaryDirectory() as tmp:
        cnf=Path(tmp)/'check.cnf';proof=Path(tmp)/'check.drat'
        for pos,(cid,(t,c,s,n,length)) in enumerate(individual.items()):
            cut=(6*s,5719+s);encoded,*_=instance(t,c,weights,scale,cut);cnf.write_bytes(encoded)
            member=f'proofs/{cid}.drat'
            if args.verify:
                proof.write_bytes(archive.extractfile(member).read())
            else:
                assert args.solver
                p=subprocess.run([str(args.solver.resolve()),'-q',str(cnf),str(proof)],capture_output=True)
                assert p.returncode==20,(cid,p.returncode)
            q=subprocess.run([str(args.checker.resolve()),str(cnf),str(proof)],capture_output=True)
            assert b's VERIFIED' in q.stdout and (q.returncode==0 or (q.returncode==1 and b'c trivial UNSAT' in q.stdout)),(cid,q.returncode)
            blob=proof.read_bytes()
            item=[cid,t,c,s,n,length,hashlib.sha256(encoded).hexdigest(),hashlib.sha256(blob).hexdigest()]
            if args.verify:assert expected[pos]==item
            else:store(member,blob)
            rows.append(item);total+=n;steps+=length
            if (pos+1)%200==0:print('checked',pos+1,flush=True)
    if args.verify:assert expected==rows and len(archive.getmembers())==len(rows)+1
    else:store('manifest.json',json.dumps(rows,separators=(',',':')).encode())
    archive.close()
    print(len(rows),'minimum-threshold DRAT certificates checked;',steps,'frame thresholds;',total,'population tables excluded')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for name in ('catalog','encoder','pending','bundle'):p.add_argument(name,type=Path)
    p.add_argument('--checker',required=True,type=Path);p.add_argument('--solver',type=Path);p.add_argument('--verify',action='store_true')
    run(p.parse_args())
