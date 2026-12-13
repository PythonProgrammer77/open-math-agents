"""Find and replay rigorous new exclusions using fully degree-typed triangle counts."""
from collections import Counter
from pathlib import Path
from time import monotonic
import argparse,json
from reciprocal_books import make
from joint_stars import replay,Solver
HERE=Path(__file__).resolve().parent

def read_inputs():
    old=[tuple(map(int,x.split()[:5])) for x in (HERE/'intersection.tsv').read_text().splitlines()[1:] if x.split()[-1]=='OPEN']
    choices={tuple(map(int,x.split()[:5])):list(map(int,x.split()[-1].split(','))) for x in (HERE/'star-populations.tsv').read_text().splitlines()[1:] if x.split()[-1]!='-'}
    first={tuple(map(int,x.split()[:5])):int(x.split()[-1]) for x in (HERE/'detail-populations.tsv').read_text().splitlines()[1:] if x.split()[-2]=='OPEN'}
    return [(n,[first[n]]+[r for r in choices[n] if r!=first[n]]) for n in old]

def main():
    pp=argparse.ArgumentParser();pp.add_argument('file',type=Path);pp.add_argument('--verify',action='store_true');pp.add_argument('--range',type=int,nargs=2);pp.add_argument('--seconds',type=float,default=20);pp.add_argument('--status',type=Path);a=pp.parse_args()
    inputs=read_inputs();archive=json.loads(a.file.read_text()) if a.verify else {}
    if a.range:inputs=inputs[a.range[0]:a.range[1]]
    if a.verify:
        eligible={','.join(map(str,n)):choices for n,choices in inputs}
        assert archive.keys()<=eligible.keys()
        for key,docs in archive.items():
            n=tuple(map(int,key.split(',')));ub,rows=make(n,True)
            choices=eligible[key];assert [r for r,doc in docs]==choices
            for r,doc in docs:
                assert doc[0]=='dual';rows[-1]=(r,r,rows[-1][2]);replay(ub,rows,doc)
        by=Counter(sum(map(int,(k.split(',')[0],k.split(',')[-1]))) for k in archive)
        print(len(archive),'marked-triple histogram exclusions;',dict(sorted(by.items())));return
    assert a.status is not None
    with a.status.open('w') as out:
        print('n19 n20 n21 n22 n23 status examined_deficits seconds',file=out)
        for n,choices in inputs:
            start=monotonic();ub,rows=make(n,True);s=Solver(ub,rows);h=s.h
            h.setOptionValue('presolve','on');h.setOptionValue('time_limit',a.seconds)
            docs=[];status='EXCLUDED'
            for r in choices:
                rows[-1]=(r,r,rows[-1][2]);h.changeRowBounds(len(rows)-1,r,r);h.run();st=h.getModelStatus()
                if st==s.hs.HighsModelStatus.kInfeasible:
                    try:
                        proof=Solver(ub,rows);d=proof.get(ub,rows,r)
                    except (ValueError,AssertionError):
                        status='UNRESOLVED_PROOF';break
                    if d[0]!='dual':status='UNRESOLVED_PROOF';break
                    docs.append((r,d))
                else:
                    status='NO_CUT' if st==s.hs.HighsModelStatus.kOptimal else 'UNRESOLVED_SOLVE'
                    break
            if status=='EXCLUDED':
                assert [r for r,d in docs]==choices
                archive[','.join(map(str,n))]=docs
            a.file.write_text(json.dumps(archive,separators=(',',':'))+'\n')
            print(*n,status,','.join(map(str,choices[:choices.index(r)+1])),round(monotonic()-start,2),file=out,flush=True)
    print(len(inputs),'histograms visited;',len(archive),'fully refuted')
if __name__=='__main__':main()
