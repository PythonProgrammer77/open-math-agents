"""Check developed four-direction affine nets for every group of order twelve."""
from itertools import permutations,product,combinations
from collections import Counter,deque
from pathlib import Path
import json,sys
from GroupPairs import certificate
from fractions import Fraction as Q

def group(name):
    if name=='C12':
        el=list(range(12));mult=lambda a,b:(a+b)%12
    elif name=='C6xC2':
        el=list(product(range(2),range(6)));mult=lambda a,b:((a[0]+b[0])%2,(a[1]+b[1])%6)
    elif name=='D12':
        el=list(product(range(2),range(6)));mult=lambda a,b:(a[0]^b[0],(a[1]+(-1)**a[0]*b[1])%6)
    elif name=='Dic3':
        el=list(product(range(2),range(6)));mult=lambda a,b:(a[0]^b[0],(a[1]+(-1)**a[0]*b[1]+3*a[0]*b[0])%6)
    elif name=='A4':
        el=[p for p in permutations(range(4)) if sum(x>y for x,y in combinations(p,2))%2==0]
        mult=lambda a,b:tuple(a[i] for i in b)
    else:
        n=int(name);el=list(range(n));mult=lambda a,b:(a+b)%n
    return [[el.index(mult(a,b)) for b in el] for a in el]

def auts(T):
    n=len(T)
    gens=[];words={0:()}
    for x in range(1,n):
        if x in words:continue
        gens.append(x);queue=deque(words)
        while queue:
            v=queue.popleft()
            for j,g in enumerate(gens):
                z=T[v][g]
                if z not in words:words[z]=words[v]+(j,);queue.append(z)
    autos=[]
    for ims in permutations(range(1,n),len(gens)):
        p=[]
        for v in range(n):
            a=0
            for j in words[v]:a=T[a][ims[j]]
            p.append(a)
        if len(set(p))==n and all(p[T[i][j]]==T[p[i]][p[j]] for i,j in product(range(n),repeat=2)):autos.append(p)
    return autos

def arrays(options):
    n=len(options);path=[0]*n;path[0]=0;other=set(range(1,n));out=[]
    def dfs(rem,seen):
        if not rem:out.append(tuple(path));return
        choose=min(((sum(not (v&seen) for v in options[r]),r) for r in rem))
        if not choose[0]:return
        r=choose[1]
        for x,m in enumerate(options[r]):
            if m&seen:continue
            path[r]=x;dfs(rem-{r},seen|m)
    dfs(other,options[0][0]);return out

def canonical(T):
    n=len(T);id=tuple(range(n));z=(0,)*n
    inv=[row.index(0) for row in T]
    options=[[1<<f|1<<(n+T[f][inv[r]]) for f in id] for r in id]
    S=set(arrays(options));order=len(S);reps=[];A=auts(T)
    while S:
        f=min(S);orbit=set()
        for a,b,c in permutations((z,id,f)):
            h=[0]*n
            for x in id:h[T[b[x]][inv[a[x]]]]=T[c[x]][inv[a[x]]]
            for t in id:
                g=[T[inv[h[t]]][h[T[t][x]]] for x in id]
                for p in A:
                    v=[0]*n
                    for x in id:v[p[x]]=p[g[x]]
                    orbit.add(tuple(v))
        assert orbit<=S;S-=orbit;reps.append((f,len(orbit)))
    return order,reps

def cover(T,f):
    n=len(T);rg=range(n);inv=[row.index(0) for row in T]
    eligible=arrays([[1<<c|1<<(n+T[r][c])|1<<(2*n+T[f[r]][c]) for c in rg] for r in rg])
    holes=[];cs=[]
    for a,b in combinations(rg,2):
        used={0,T[inv[b]][a],T[inv[f[b]]][f[a]]}
        assert len(used)==3
        for d in sorted(set(rg)-used):
            col=tuple(i for i,h in enumerate(eligible) if T[h[b]][inv[h[a]]]==d)
            if not col:holes.append((a,b,d))
            cs.append(col)
    return eligible,sorted(set(cs)),holes
def check(cs,n,v):
    if 'counts' in v:
        x=list(map(Q,v['counts']));assert len(x)==n and min(x)>=0
        assert all(sum(x[k] for k in s)==1 for s in cs)
    elif 'dual' in v:
        w=v['dual'];assert sum(a for i,a in w)<0 and all(sum(a for i,a in w if j in cs[i])>=0 for j in range(n))
    else:raise ValueError('missing certificate')
if __name__=='__main__':
    file=Path(__file__).with_name('group-net-certificates.json')
    out={} if '--discover' in sys.argv else json.loads(file.read_text())
    names=['C12','C6xC2','D12','Dic3','A4']
    # A full prime-order affine chart supplies extension lines for f(r)=2r.
    for q in (5,7):
        T=group(str(q));f=tuple(2*x%q for x in range(q));E,C,H=cover(T,f);assert not H
        v=[int(any(all(y==(s*x)%q for x,y in enumerate(h)) for s in range(q) if s not in (0,q-1,q-2))) for h in E]
        check(C,len(E),{'counts':list(map(str,v))})
    for name in names:
        T=group(name);n,R=canonical(T);res=Counter();print(name,n,len(R),flush=True)
        arr=out.setdefault(name,[])
        if arr:assert len(arr)==len(R)
        for i,(f,m) in enumerate(R):
            E,C,H=cover(T,f)
            if '--discover' in sys.argv:
                v={'hole':H[0]} if H else certificate(C)
                arr.append(dict(f=f,orbit=m,**v))
            row=arr[i];assert tuple(row['f'])==f and row['orbit']==m
            if H:assert tuple(row['hole'])==H[0];label='missing pair'
            else:check(C,len(E),row);label='dual' if 'dual' in row else 'feasible'
            res[label]+=m
        print(name,dict(res),flush=True)
        if '--discover' in sys.argv:file.write_text(json.dumps(out,separators=(',',':'))+'\n')
