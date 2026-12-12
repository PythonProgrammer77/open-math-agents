"""Independent catalog orbit check and DRAT audit of the marked triple-cell condition."""
from collections import Counter,defaultdict
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations,permutations
from pathlib import Path
from os import environ
from shutil import which
import subprocess
import sys

here=Path(__file__).resolve().parent
catalogdir=Path(sys.argv[1]); populations=Path(sys.argv[2]); summaries=Path(sys.argv[3])
proofdir=Path(sys.argv[4]);proofdir.mkdir(parents=True,exist_ok=True)
solver=environ.get('CADICAL') or which('cadical') or str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical')
checker=environ.get('DRAT_TRIM') or which('drat-trim') or str(here.parent.parent/'ramsey-irregular-local/drat-trim')
goal=Fraction(129,2881);pairs=tuple(combinations(range(4),2))

@lru_cache(maxsize=None)
def orbit_key(a,b,mask):
    shape=[[int(mask>>(i*b+j)&1) for j in range(b)] for i in range(a)]
    return min(sum(shape[x][y]<<(i*b+j) for i,x in enumerate(R) for j,y in enumerate(C))
               for R in permutations(range(a)) for C in permutations(range(b)))

def decode(word):
    n=ord(word[0])-63;codes=[ord(s)-63 for s in word[1:]]
    assert len(codes)==(n*(n-1)//2+5)//6 and all(0<=x<64 for x in codes)
    graph=[[False]*n for _ in range(n)]
    for j in range(n):
        for i in range(j):
            h=j*(j-1)//2+i;graph[i][j]=graph[j][i]=bool(codes[h//6]>>(5-h%6)&1)
    return graph

pool=defaultdict(set)
for n in range(6,14):
    graphfile=catalogdir/f'r35_{n}.g6'
    for word in graphfile.read_text().splitlines():
        G=decode(word);assert len(G)==n
        edgecount=sum(map(sum,G))//2
        for i,j in permutations(range(n),2):
            if not G[i][j]:continue
            X=[v for v in range(n) if G[j][v] and v!=i]
            Y=[v for v in range(n) if G[i][v] and v!=j]
            assert not set(X)&set(Y)
            mask=sum(int(G[x][y])<<(k*len(Y)+h) for k,x in enumerate(X) for h,y in enumerate(Y))
            pool[n,len(X),len(Y),orbit_key(len(X),len(Y),mask)].add(edgecount)

@lru_cache(maxsize=None)
def weights(n,a,b):
    data={}
    for m in range(1<<(a*b)):
        e=pool.get((n,a,b,orbit_key(a,b,m)))
        if e:data[m]=max(Fraction(2*n-19,x) for x in e)
    return data

def incidence(t,c):
    groups=[];off=0
    for size in t:
        groups.append(tuple(range(off,off+size-1)));off+=size-1
    data=[]
    for pair in pairs:
        a,b=pair
        others=tuple(i for i in range(4) if i not in pair)
        codegree=c[pairs.index(others)]
        positions=tuple((x,y) for x in groups[a] for y in groups[b])
        data.append((positions,weights(codegree,t[a]-1,t[b]-1)))
    return off,data

def clq(A,V,k):
    if k==0:return True
    while V.bit_count()>=k:
        index=V&-V;V-=index
        if clq(A,V&A[index.bit_length()-1],k-1):return True
    return False

def decision(t,c,choice):
    n,blocks=incidence(t,c)
    red=[0]*n;total=Fraction()
    for (edges,W),m in zip(blocks,choice):
        if m not in W:return False,None
        total+=W[m]
        for h,(x,y) in enumerate(edges):
            if m>>h&1:red[x]|=1<<y;red[y]|=1<<x
    blue=[((1<<n)-1)^v^(1<<i) for i,v in enumerate(red)]
    return not clq(blue,(1<<n)-1,5) and total>=goal,total

def formula(t,c):
    n,blocks=incidence(t,c);variables={e:i+1 for i,e in enumerate(e for pos,_ in blocks for e in pos)};mx=len(variables)
    clauses=[];values=[]
    for s in combinations(range(n),5):clauses.append([variables[e] for e in combinations(s,2) if e in variables])
    for pos,allowed in blocks:
        classes={}
        for w in sorted(set(allowed.values())):mx+=1;classes[w]=mx
        clauses.append(list(classes.values()))
        clauses.extend([-x,-y] for x,y in combinations(classes.values(),2))
        for m in range(1<<len(pos)):
            differs=[(-1 if m>>i&1 else 1)*variables[key] for i,key in enumerate(pos)]
            if m in allowed:differs.append(classes[allowed[m]])
            clauses.append(differs)
        values.append(list(classes.items()))
    values.sort(key=len);lo=[Fraction()]*7;hi=lo.copy()
    for i in reversed(range(6)):
        lo[i]=lo[i+1]+min(x[0] for x in values[i]);hi[i]=hi[i+1]+max(x[0] for x in values[i])
    def needed(i,score,selected):
        if score+hi[i]<goal:
            clauses.append([-v for v in selected]);return
        if score+lo[i]>=goal:return
        for w,v in values[i]:needed(i+1,score+w,selected+[v])
    needed(0,Fraction(),[])
    cnf=(f'p cnf {mx} {len(clauses)}\n'+''.join(' '.join(map(str,q))+' 0\n' for q in clauses)).encode()
    return cnf,variables,blocks

raw=[list(map(int,s.split())) for s in populations.read_text().splitlines()[1:]]
claims=[s.split() for s in summaries.read_text().splitlines()]
assert len(raw)==len(claims)
counts=Counter()
for p,(record,claim) in enumerate(zip(raw,claims),1):
    d,*rest=record;t=tuple(rest[:4]);c=tuple(rest[4:]);assert int(claim[0])==p and int(claim[1])==d
    if claim[2]=='FEASIBLE':
        ok,score=decision(t,c,tuple(map(int,claim[7:])));assert ok
        print(p,d,'WITNESS',score,','.join(claim[7:]),sep='\t',flush=True);counts[d,'WITNESS']+=1;continue
    cnf,variables,data=formula(t,c);inp=proofdir/f'{p}.cnf';proof=proofdir/f'{p}.drat';inp.write_bytes(cnf)
    res=subprocess.run([solver,'-q','-t','20','--no-binary',str(inp),str(proof)],capture_output=True)
    if res.returncode==20:
        verified=subprocess.run([checker,str(inp),str(proof)],capture_output=True)
        assert b's VERIFIED' in verified.stdout and verified.returncode==0,(p,verified.stdout[-300:])
        print(p,d,'UNSAT',sha256(cnf).hexdigest(),sha256(proof.read_bytes()).hexdigest(),sep='\t',flush=True);counts[d,'UNSAT']+=1
    elif res.returncode==10:
        assert claim[2]!='EXCLUDED',p
        model={abs(int(x)):int(x)>0 for line in res.stdout.decode().splitlines() if line.startswith('v ') for x in line[1:].split() if int(x)}
        chosen=[sum(model[variables[e]]<<i for i,e in enumerate(pos)) for pos,_ in data]
        ok,score=decision(t,c,chosen);assert ok
        print(p,d,'WITNESS',score,','.join(map(str,chosen)),sep='\t',flush=True);counts[d,'WITNESS']+=1
    else:
        print(p,d,'UNKNOWN',sep='\t',flush=True);counts[d,'UNKNOWN']+=1
print(counts,file=sys.stderr)
