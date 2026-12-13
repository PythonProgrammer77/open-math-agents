"""Evaluate all two-class histograms left at the degree-typed flag stage."""
import argparse,json
from pathlib import Path
from reciprocal_books import make
from integer_stars import seek
from joint_stars import replay
HERE=Path(__file__).resolve().parent

def main():
    cli=argparse.ArgumentParser();cli.add_argument('file',type=Path);cli.add_argument('--verify',action='store_true');cli.add_argument('--seconds',type=float,default=8);a=cli.parse_args()
    cases={tuple(map(int,r.split()[:5])):list(map(int,r.split()[-1].split(','))) for r in (HERE/'star-populations.tsv').read_text().splitlines()[1:] if r.split()[-1]!='-'}
    kept={tuple(map(int,r.split()[:5])) for r in (HERE/'joint-populations.tsv').read_text().splitlines()[1:] if r.split()[-2]=='OPEN'}
    two={n:r for n,r in cases.items() if n in kept and sum(v>0 for v in n)<=2}
    assert set(two)=={(0,k,43-k,0,0) for k in range(1,14,2)}
    data=json.loads(a.file.read_text()) if a.verify else {}
    for n,red in two.items():
        bounds,rows=make(n,True,True);key=','.join(map(str,n))
        if a.verify:
            r,vals,status=data[key];assert r in red and all(type(x) is int for j,x,d in vals) and all(d==1 for _,_,d in vals)
            rows[-1]=(r,r,rows[-1][2]);replay(bounds,rows,['primal',vals])
        else:
            r,vals,status=seek(bounds,rows,red,a.seconds);data[key]=[r,vals,status]
            a.file.write_text(json.dumps(data,separators=(',',':'))+'\n')
        print(n,r,'INTEGER_MODEL' if vals else status,flush=True)
    assert set(data)=={','.join(map(str,n)) for n in two}
if __name__=='__main__':main()
