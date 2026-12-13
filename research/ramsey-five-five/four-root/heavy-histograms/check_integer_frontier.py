"""Verify all 321 rational-eligible rows at the integral heavy-star stage."""
from collections import Counter
from pathlib import Path
import argparse,json
from joint_stars import replay
from integer_stars import extended
from integer_tree import validate
HERE=Path(__file__).resolve().parent
TREES={(1,3,37,0,2):(2,'integer-tree-133702.json'),(0,17,21,4,1):(5,'integer-tree-0172141.json')}
def main():
    cli=argparse.ArgumentParser();cli.add_argument('colored',type=Path);cli.add_argument('joint',type=Path);cli.add_argument('--output',type=Path);a=cli.parse_args()
    choices={tuple(map(int,s.split()[:5])):list(map(int,s.split()[-1].split(','))) for s in a.colored.read_text().splitlines()[1:] if s.split()[-1]!='-'}
    open0={tuple(map(int,s.split()[:5])) for s in a.joint.read_text().splitlines()[1:] if s.split()[-2]=='OPEN'}
    witnesses={tuple(map(int,k.split(','))):v for k,v in json.loads((HERE/'integer-witnesses.json').read_text()).items()}
    assert len(open0)==321 and set(witnesses)|set(TREES)==open0 and not set(witnesses)&set(TREES)
    counts=Counter();out=a.output.open('w') if a.output else None
    if out:print('n19 n20 n21 n22 n23 status red_triangle_deficit',file=out)
    for n in sorted(open0):
        u,rows=extended(n)
        if n in TREES:
            r,name=TREES[n];assert choices[n]==[r];rows[-1]=(r,r,rows[-1][2])
            nodes=validate([(0,hi) for hi in u],rows,json.loads((HERE/name).read_text()))
            print(n,'excluded at red deficit',r,'after',nodes,'verified nodes')
            status='EXCLUDED'
        else:
            r,w=witnesses[n];assert r in choices[n] and all(isinstance(x,int) for _,x in w)
            rows[-1]=(r,r,rows[-1][2]);replay(u,rows,['primal',[(j,v,1) for j,v in w]])
            counts[n[0]+n[4]]+=1;status='INTEGER_MODEL'
        if out:print(*n,status,r,file=out)
    if out:out.close()
    print('319 integral models for distinct degree histograms; far-degree split',dict(sorted(counts.items())))
if __name__=='__main__':main()
