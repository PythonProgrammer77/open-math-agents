from itertools import combinations
from pathlib import Path
from hashlib import sha256
import sys
def audit(stem):
    data=Path(stem+'.in').read_text().splitlines();n,deg=map(int,data[0].split());m=list(map(int,data[1].split()))
    solver=Path(stem+'.solver').read_text().splitlines();status=[s for s in solver if s.startswith('s ')]
    if status!=['s SATISFIABLE']:return print(stem,status)
    assign={abs(int(x)):int(x)>0 for line in solver if line.startswith('v ') for x in line[1:].split() if int(x)}
    G=[[0]*n for _ in range(n)]
    for j in range(n):
        for i in range(j):
            color=assign[1+j*(j-1)//2+i];G[i][j]=G[j][i]=int(color)
            if data[2+i][j]!='?':assert color==(data[2+i][j]=='1')
    if deg>=0:assert all(sum(row)==deg for row in G)
    for k,mask in enumerate(m,4):assert sum(G[i][k]<<i for i in range(4))==mask
    assert all(G[i][j] for i,j in combinations(range(4),2))
    n5=0
    for five in combinations(range(n),5):
        bits=[G[i][j] for i,j in combinations(five,2)];assert any(bits) and not all(bits);n5+=1
    # Independently check the assignment against every emitted clause, including auxiliaries.
    cnf=Path(stem+'.cnf').open();head=cnf.readline().split();clauses=0
    for line in cnf:
        lits=[int(x) for x in line.split()if x!='0'];assert any(assign[abs(x)]==(x>0) for x in lits);clauses+=1
    assert clauses==int(head[-1])
    if Path(stem+'.witness-adj').exists():
        old=[[int(c) for c in line] for line in Path(stem+'.witness-adj').read_text().splitlines()]
        delta=sum(G[i][j]!=old[i][j] for i,j in combinations(range(n),2))
    else:delta='-'
    word=bytes([63+n]);bits=[G[i][j] for j in range(n) for i in range(j)];bits.extend([0]*((-len(bits))%6));word+=bytes(63+sum(bits[k+t]<<(5-t)for t in range(6))for k in range(0,len(bits),6))
    Path(stem+'.result.g6').write_bytes(word+b'\n')
    print(stem,'model degree range',min(map(sum,G)),max(map(sum,G)),'five-sets',n5,'clauses',clauses,'changed free edges',delta,'sha256',sha256(word+b'\n').hexdigest())
for stem in sys.argv[1:]:audit(stem)
