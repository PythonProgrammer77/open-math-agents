"""Affine coordinates in the three-point fibers of signed support-30 inputs 0 and 1."""
from collections import Counter,defaultdict
from itertools import combinations,product
from pathlib import Path
import json,sys
from TypePencils30 import HERE,pattern_system


def reduce_rows(rows,p):
    basis={}
    for v in rows:
        v=list(v)
        for i in sorted(basis):
            if v[i]%p:
                z=v[i]%p;v=[(a-z*b)%p for a,b in zip(v,basis[i])]
        i=next((i for i,a in enumerate(v) if a%p),None)
        if i is None:continue
        u=pow(v[i],-1,p);v=[z*u%p for z in v]
        for j,r in basis.items():
            if r[i]:basis[j]=[(x-r[i]*a)%p for x,a in zip(r,v)]
        basis[i]=v
    return basis


def kernel(rows,n,p):
    B=reduce_rows(rows,p)
    return [[int(i==j) if i not in B else -B[i][j]%p for i in range(n)]
            for j in range(n) if j not in B]


def unit(n,i):
    return [int(k==i) for k in range(n)]


def combine(a,b,c=1):
    return [x+c*y for x,y in zip(a,b)]


def evaluate(basis,coords,p):
    return [sum(a*b for a,b in zip(coords,v))%p for v in zip(*basis)]


class Model:
    def __init__(self,o):
        n=o['multiplicities'];self.groups=[x for x,v in enumerate(n) if v==3]
        r,y=pattern_system(o);self.ns=n;self.blocks=o['patterns'];self.y=y
        assert r==len(y)
        self.spec=[];self.pair=defaultdict(list);self.quad=[]
        count=0;bits=0
        for j,(block,m) in enumerate(zip(self.blocks,y)):
            g=sorted(x for x in set(block) if n[x]==3)
            if m==3 and len(g)>=2:
                k=len(g)-1;self.spec.append(('match',j,g,count,bits))
                for a,b in combinations(g,2):self.pair[a,b].append((g,count,bits))
            elif m==9 and len(g)>=3:
                k=len(g)-2;self.spec.append(('latin',j,g,count,bits))
                if len(g)==4:self.quad.append(bits)
                count+=k;bits+=2*k;continue
            else:continue
            count+=k;bits+=k
        self.count=count;self.bits=bits
        def signs(g,start,a,b):
            v=[0]*bits
            for x in (a,b):
                if g.index(x):v[start+g.index(x)-1]^=1
            return v
        equations=[]
        for (a,b),families in self.pair.items():
            assert len(families)==3
            s=[signs(g,k,a,b) for g,_,k in families]
            equations.extend([combine(s[0],z) for z in s[1:]])
        # For two order-three Latin squares on the same three fibers to be orthogonal,
        # exactly one of their two slopes must differ after allowing output sign.
        # This inhomogeneous relation is imposed when iterating the homogeneous sign system.
        gauge=[]
        for x in self.groups:
            v=[0]*bits
            for kind,_,g,_,b in self.spec:
                if kind=='match':
                    for k,z in enumerate(g[1:]):v[b+k]=int(x in (g[0],z))
                else:
                    for k,z in enumerate(g[2:]):
                        for h in (0,1):v[b+2*k+h]=int(x in (g[h],z))
            gauge.append(v)
        sp=sorted(reduce_rows(gauge,2))
        equations.extend(unit(bits,b) for b in sp)
        self.free=kernel(equations,bits,2)
        self.sign_gauge=len(sp)

    def offsets(self,s):
        N=self.count
        signs=lambda b:(1 if not s[b] else -1)
        def off(g,k,x):return [0]*N if g.index(x)==0 else unit(N,k+g.index(x)-1)
        def sign_at(g,b,x):return 1 if not g.index(x) else signs(b+g.index(x)-1)
        eq=[];ne=[]
        for (a,b),fams in self.pair.items():
            T=[]
            for g,k,start in fams:
                ratio=sign_at(g,start,a)*sign_at(g,start,b)
                T.append(combine(off(g,k,b),off(g,k,a),-ratio))
            eq.append(combine(combine(T[0],T[1]),T[2]));ne.append(combine(T[0],T[1],-1))
        gauges=[]
        for x in self.groups:
            v=[0]*N
            for kind,j,g,k,b in self.spec:
                if kind=='match':
                    for h,z in enumerate(g[1:]):v[k+h]=int(x==z)-signs(b+h)*int(x==g[0])
                else:
                    for h,z in enumerate(g[2:]):
                        v[k+h]=int(x==z)-signs(b+2*h)*int(x==g[0])-signs(b+2*h+1)*int(x==g[1])
            gauges.append(v)
        eq.extend(unit(N,h) for h in reduce_rows(gauges,3))
        K=kernel(eq,N,3)
        forms=[tuple(sum(x*y for x,y in zip(f,u))%3 for u in K) for f in ne]
        return K,forms

    def materialize(self,s,t):
        n=self.ns;start=[sum(n[:i]) for i in range(26)]
        by={j:(kind,g,k,b) for kind,j,g,k,b in self.spec}
        S=lambda i:1 if not s[i] else -1
        out=[]
        for j,(blk,m) in enumerate(zip(self.blocks,self.y)):
            fixed=[start[x] for x in blk if n[x]==1]
            if j not in by:
                if m==1:
                    for x in set(blk):
                        if n[x]==3:
                            assert blk.count(x)==3;fixed.extend(range(start[x],start[x]+3))
                    rows=[fixed]
                else:
                    g=sorted(set(x for x in blk if n[x]==3))
                    rows=[fixed+[start[x]+a for x,a in zip(g,u)] for u in product(range(3),repeat=len(g))]
                    assert len(rows)==m
            else:
                kind,g,k,b=by[j]
                if kind=='match':
                    rows=[fixed+[start[g[0]]+a]+[start[x]+(S(b+h)*a+t[k+h])%3 for h,x in enumerate(g[1:])] for a in range(3)]
                else:
                    rows=[fixed+[start[g[0]]+a,start[g[1]]+v]+[start[x]+(S(b+2*h)*a+S(b+2*h+1)*v+t[k+h])%3 for h,x in enumerate(g[2:])] for a,v in product(range(3),repeat=2)]
            out.extend(sum(1<<x for x in b) for b in rows)
        assert len(out)==127
        return sorted(out)


if __name__=='__main__':
    i=int(sys.argv[1]);o=json.loads((HERE/'Inputs/support30.json').read_text())['instances'][i]
    A=Model(o)
    print('sign variables',A.bits,'gauge rank',A.sign_gauge,'free before orthogonality',len(A.free),
          'quad checks',len(A.quad),'ternary parameters',A.count,flush=True)
    if '--describe' in sys.argv:sys.exit()
    out=Path(sys.argv[2]).open('w') if len(sys.argv)>2 else None
    nsol=0;hist=Counter()
    for h in product(range(2),repeat=len(A.free)):
        s=evaluate(A.free,h,2)
        if any(sum(s[k:k+4])%2!=1 for k in A.quad):continue
        K,forms=A.offsets(s);hist[len(K)]+=1
        # Use a basis of the nonzero forms as the first coordinates. Those
        # coordinates range over {1,2}; independent unconstrained ones over F3.
        mats=[]
        for row in forms:
            if len(reduce_rows(mats+[row],3))>len(mats):mats.append(row)
        constrained=len(mats)
        for k in range(len(K)):
            row=unit(len(K),k)
            if len(reduce_rows(mats+[row],3))>len(mats):mats.append(row)
        augmented=[list(row)+unit(len(K),k) for k,row in enumerate(mats)]
        inverse=reduce_rows(augmented,3)
        trans=[[inverse[k][len(K)+i] for k in range(len(K))] for i in range(len(K))]
        for u in product(*([(1,2)]*constrained+[range(3)]*(len(K)-constrained))):
            if next((x for x in u if x),0)==2:continue
            c=evaluate(trans,u,3) if trans else []
            if any(sum(a*b for a,b in zip(row,c))%3==0 for row in forms):continue
            t=evaluate(K,c,3) if K else [0]*A.count
            if out: print(i,0,0,nsol,1,*A.materialize(s,t),file=out)
            nsol+=1
    if out:out.close()
    print('dimension histogram',dict(hist),'signed fiber representatives',nsol)
