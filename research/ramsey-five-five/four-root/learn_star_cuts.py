"""Certify small partial crossing patterns by explicit monochromatic triangle witnesses."""
from itertools import combinations
from pathlib import Path
import argparse,json
from link_roles import graph6
from star_conflicts import analyze
from extremal_stars import solve


def supports(A,B,M,proof):
    # For each known edge store its color and the marked crossing literals on which it depends.
    g={}
    for i,j in combinations(range(43),2):
        label=frozenset()
        if i==0:c=int(j<=21)
        elif j<=21:c=A[i-1]>>(j-1)&1
        elif i>21:c=1-(B[i-22]>>(j-22)&1)
        elif M[i-1][j-22]=='?':continue
        else:c=int(M[i-1][j-22]);label=frozenset([(i-1,j-22,c)])
        g[i,j]=c,label
    def reason(x,y,triangle,color):
        assert len(set([x,y,*triangle]))==5
        deps=set()
        for uv in combinations(sorted([x,y,*triangle]),2):
            if uv==(x,y):continue
            v,s=g[uv];assert v==color;deps.update(s)
        return frozenset(deps)
    for x,y,c,tri in proof['prior_forcings']:
        assert (x,y) not in g;g[x,y]=c,reason(x,y,tri,1-c)
    for item in proof['conflicts']:
        x,y=item['pair'];assert (x,y) not in g
        yield sorted(reason(x,y,item['blue'],0)|reason(x,y,item['red'],1))


def work(z):
    gs=list(map(graph6,z.donors.read_text().splitlines()));A,B=gs[z.a],gs[z.b]
    z.folder.mkdir(exist_ok=True);ledger=z.folder/'cuts.json';cuts=[];seen=set();history=[]
    if z.check:
        records=json.loads(ledger.read_text())
        for rec in records:
            learned=[list(map(list,pat)) for pat in supports(A,B,rec['matrix'],rec['proof'])]
            assert learned==rec['patterns']
        print(len(records),'replayed star matrices;',sum(len(r['patterns']) for r in records),'certified forbidden restrictions');return
    for turn in range(z.rounds):
        stem=z.folder/str(turn);solve(A,B,stem,z.solver,z.checker,z.seconds,cuts);ans=json.loads(stem.with_suffix('.json').read_text())
        if ans['result']!='SAT':break
        M=ans['crossings'];p=analyze(A,B,M);learned=list(supports(A,B,M,p));history.append({'matrix':M,'proof':p,'patterns':learned})
        if not learned:
            print('unit-propagation survivor after',turn,'refinements;',p['unassigned'],'unassigned low crossings');break
        for pat in learned:
            key=tuple(pat)
            if key not in seen:seen.add(key);cuts.append(pat)
        print('iteration',turn,'smallest obstruction uses',min(map(len,learned)),'marked crossing edges',flush=True)
    ledger.write_text(json.dumps(history,separators=(',',':'))+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('donors',type=Path);p.add_argument('folder',type=Path);p.add_argument('--a',type=int,required=True);p.add_argument('--b',type=int,required=True)
    p.add_argument('--solver',type=Path);p.add_argument('--checker',type=Path);p.add_argument('--seconds',type=int,default=15);p.add_argument('--rounds',type=int,default=16);p.add_argument('--check',action='store_true');work(p.parse_args())
