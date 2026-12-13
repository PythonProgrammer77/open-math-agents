"""Count row profiles by parallel four-clique tests on all subsets at once."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from link_roles import graph6


def levels(indices,masks,allsets):
    result=[allsets]
    for i in indices:
        good=masks[i];bad=allsets^good;nxt=[0]*(len(result)+1)
        for k,r in enumerate(result):nxt[k]|=r&bad;nxt[k+1]|=r&good
        result=nxt
    return result


def verify(src,ledger):
    g=graph6(src.read_text().strip());n=len(g);N=1<<n;full=(1<<N)-1;vertex=[]
    for i in range(n):
        if i<3:block=bytes([sum(1<<b for b in range(8) if (b>>i)&1)])
        else:
            length=(1<<i)//8;block=bytes(length)+b'\xff'*length
        vertex.append(int.from_bytes(block*(N//(8*len(block))),'little'))
    bad=0;cliques=0
    for q in combinations(range(n),4):
        if not any((g[v]>>w)&1 for v,w in combinations(q,2)):
            a,b,c,d=q;bad|=vertex[a]&vertex[b]&vertex[c]&vertex[d];cliques+=1
    legal=full^bad;T=[i for i in range(n) if g[i].bit_count()==13];C=[i for i in range(n) if all((g[t]>>i)&1 for t in T)]
    byZ=levels(T,vertex,legal);byC=levels(C,vertex,legal);bySize=levels(range(n),vertex,legal)
    observed={(z,c,p):(vx&vy&vz).bit_count() for z,vx in enumerate(byZ) for c,vy in enumerate(byC) for p,vz in enumerate(bySize) if vx&vy&vz}
    data={}
    for line in ledger.read_text().splitlines()[1:]:
        z,c,p,k,*_,example=map(int,line.split());data[z,c,p]=k;assert legal>>example&1
    assert data==observed and sum(data.values())==legal.bit_count() and cliques==112
    print('Independent four-set mask check:',cliques,'blue fours;',len(data),'profile counts;',legal.bit_count(),'legal rows.')
    for z in range(3):
        mx=max(p for a,_,p in data if a==z);print('blue tips',z,'maximum size',mx,'multiplicity',sum(k for (a,_,p),k in data.items() if a==z and p==mx))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('graph',type=Path);p.add_argument('ledger',type=Path);a=p.parse_args();verify(a.graph,a.ledger)
