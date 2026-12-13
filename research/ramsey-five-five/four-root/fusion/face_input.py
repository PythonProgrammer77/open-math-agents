"""Symmetric degree-22 population 8059 with two specified directed faces and its six-vertex link."""
from itertools import combinations
from pathlib import Path
import sys
def bits(mask):
    return [i for i in range(15) if mask>>i&1]
def make(f1,J1,K1,f2,J2,K2,h):
    faces=Path('r44_15.g6').read_text().splitlines()
    vs=[('root',i) for i in range(4)]
    flags={v:15^(1<<v[1]) for v in vs}
    b='C';C=[vs[0],vs[1]];parts= [[vs[0]],[vs[1]]]
    for j in range(2):
        for ix in range(2):
            v=(b,j*2+ix);vs.append(v);flags[v]=15^(1<<j);parts[j].append(v);C.append(v)
    named=[]
    for i,gid,J,K in ((2,f1,J1,K1),(3,f2,J2,K2)):
        m=faces[gid-1]
        verts=[(str(i),ix) for ix in range(15)];vs.extend(verts)
        for j,v in enumerate(verts):flags[v]=(1<<i)|((J>>j)&1)|(((K>>j)&1)<<1)
        named.append((m,verts))
    for q in range(5):
        v=('D',q);vs.append(v);flags[v]=3*int(q==4)
    assert len(vs)==43
    vs=vs[:4]+sorted(vs[4:],key=lambda v:flags[v])
    ix={v:k for k,v in enumerate(vs)}
    adj=[['?' if i!=j else '0' for j in range(43)] for i in range(43)]
    def set(v,w,color):
        i,j=ix[v],ix[w];c=str(int(bool(color)))
        assert adj[i][j] in ('?',c),(v,w,c)
        adj[i][j]=adj[j][i]=c
    for j,root in enumerate(vs[:4]):
        for v in vs:
            if v!=root:set(root,v,(flags[v]>>j)&1)
    for v,w in combinations(C,2):set(v,w,any(v in g and w not in g for g in parts) and (h==9 or {v,w}!={parts[0][1],parts[1][1]}))
    for word,G in named:
        off=0
        for j in range(15):
            for i in range(j):
                set(G[i],G[j],((ord(word[1+off//6])-63)>>(5-off%6))&1);off+=1
    for m in (7,11,13,14):
        for u,v in combinations([w for w in vs[4:] if flags[w]==m],2):set(u,v,0)
    return '43 22\n'+' '.join(str(flags[v]) for v in vs[4:])+'\n'+'\n'.join(''.join(r) for r in adj)+'\n'
if __name__=='__main__':print(make(*map(int,sys.argv[1:])),end='')
