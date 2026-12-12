from pathlib import Path
from itertools import combinations
from collections import Counter
import json

pairs=list(combinations(range(4),2))

def cells(n,d,t,c):
    counts=[0]*16
    for i in range(4):counts[15^(1<<i)]=t[i]-1
    for (i,j),v in zip(pairs,c):counts[(1<<i)|(1<<j)]=v-sum(t[h] for h in range(4) if h not in (i,j))
    for i in range(4):counts[1<<i]=d[i]-sum(v for edge,v in zip(pairs,c) if i in edge)+sum(t)-t[i]
    counts[0]=n-sum(d)+sum(c)-sum(t)
    assert min(counts)>=0 and sum(counts)==n-4
    masks=[j for j,num in enumerate(counts) for _ in range(num)]
    check(masks,d,t,c)
    return masks

def check(masks,d,t,c):
    assert all(k<15 for k in masks)
    assert [3+sum((m>>i)&1 for m in masks) for i in range(4)]==list(d)
    assert [1+sum((m&((15^(1<<i))))==(15^(1<<i)) for m in masks) for i in range(4)]==list(t)
    assert [2+sum(((m>>i)&1) and ((m>>j)&1) for m in masks) for i,j in pairs]==list(c)

def write(stem,masks,degree,G=None,free_last=0):
    n=len(masks)+4
    known=[['?' for j in range(n)] for i in range(n)]
    for i in range(n):
        known[i][i]='0'
        for j in range(i):
            if i<4:b='1'
            elif j<4:b=str((masks[i-4]>>j)&1)
            elif G and i<n-free_last:b=str(int(G[i][j]))
            else:continue
            known[i][j]=known[j][i]=b
    Path(stem+'.in').write_text(f'{n} {degree}\n'+' '.join(map(str,masks))+'\n'+'\n'.join(''.join(row) for row in known)+'\n')
    if G:Path(stem+'.witness-adj').write_text('\n'.join(''.join(str(int(v)) for v in row) for row in G)+'\n')

def decode(s):
    n=ord(s[0])-63; b=[[False]*n for _ in range(n)]; k=0
    for i in range(n):
        for j in range(i):
            b[i][j]=b[j][i]=bool((ord(s[1+k//6])-63)>>(5-k%6)&1);k+=1
    return b

def reindex_control(G):
    n=len(G)
    roots=next(q for q in combinations(range(n),4) if all(G[a][b] for a,b in combinations(q,2)))
    groups=[[] for _ in range(16)];order=list(roots);ms=[]
    for v in range(n):
        if v in roots:continue
        m=sum(int(G[v][u])<<j for j,u in enumerate(roots));groups[m].append(v)
    assert not groups[15]
    for m,group in enumerate(groups):
        group.sort(key=lambda v:tuple(G[v][w] for w in order))
        order.extend(group);ms.extend([m]*len(group))
    return [[G[i][j] for j in order] for i in order],ms,roots,order
for name,t,c in [('pilot_a',[2,3,3,4],[9,10,9,10,10,9]),('pilot_b',[1,3,4,4],[10,10,11,10,9,8])]:
    m=cells(43,[20]*4,t,c);write(name,m,20)
    inner=[q for q in m if q.bit_count()>=2]
    write(name+'_inner',inner,-1)
    print(name,dict(sorted(Counter(m).items())),len(inner)+4)
catalogue=Path('r55_42some.g6')
G=decode(catalogue.read_text().splitlines()[0])
for name,M in [('control_red',G),('control_blue',[[i!=j and not v for j,v in enumerate(row)] for i,row in enumerate(G)])]:
    reordered,m,roots,perm=reindex_control(M)
    d=[sum(reordered[i]) for i in range(4)]
    t=[sum(all(reordered[v][j] for j in range(4) if j!=i) for v in range(42)) for i in range(4)]
    c=[sum(reordered[i][v] and reordered[j][v] for v in range(42)) for i,j in pairs]
    check(m,d,t,c)
    assert cells(42,d,t,c)==m
    write(name,m,-1,reordered,6)
    Path(name+'.json').write_text(json.dumps(dict(roots=roots, permutation=perm,degrees=d,t=t,c=c)))
    print(name,roots,d,t,c)
