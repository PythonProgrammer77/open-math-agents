"""Column transfer for the three-row strip. S=3, T=4, exposed rows 0..2.
The initial artificial edge S--0 supplies the start vertex in the first column.
"""
from collections import Counter
from itertools import product

start=((0,3),)
done=((3,4),)

def advance(state):
    if state==done:
        return Counter({done:1})
    out=Counter()
    # Old pairing contracted to edges on current vertices. New stubs are 5,6,7.
    for vertical, right, end in product(range(4),range(8),range(-1,3)):
        if end>=0 and any(4 in pair for pair in state):
            continue
        edges=list(state)
        edges.extend((j,j+1) for j in range(2) if vertical>>j&1)
        edges.extend((j,j+5) for j in range(3) if right>>j&1)
        if end>=0:
            edges.append((end,4))
        deg=Counter(v for e in edges for v in e)
        if any(deg[j] not in (0,2) for j in range(3)):
            continue
        roots=list(range(8))
        for u,v in edges:
            a,b=roots[u],roots[v]
            if a==b:
                break  # cycle, including parallel edges
            roots=[a if t==b else t for t in roots]
        else:
            tags=[v for v in range(3,8) if deg[v]==1]
            pairs=[]
            for u,v in product(tags,repeat=2):
                if u<v and roots[u]==roots[v]:
                    pairs.append(tuple(sorted(x-5 if x>=5 else x for x in (u,v))))
            nxt=tuple(sorted(pairs))
            if (3,4) in nxt and nxt!=done:
                continue
            out[nxt]+=1
    return out

def matrix():
    states=[start]
    for state in states:
        for new in advance(state):
            if new not in states:
                states.append(new)
    return states,[[advance(u)[v] for v in states] for u in states]

def brute(n):
    def f(i,j,seen):
        if not (0<=i<=n and 0<=j<=2) or (i,j) in seen:
            return 0
        return 1+sum(f(i+a,j+b,seen|{(i,j)}) for a,b in [(1,0),(-1,0),(0,1),(0,-1)])
    return f(0,0,set())

if __name__=='__main__':
    s,M=matrix()
    for i,(state,row) in enumerate(zip(s,M)):
        print(i,state,row)
    v=[int(x==done) for x in s]
    for n in range(16):
        v=[sum(a*b for a,b in zip(row,v)) for row in M]
        print(n,v[0])
        if n<8:
            assert v[0]==brute(n)
    a=[3,18,79,309,1137]
    v=[int(x==done) for x in s]
    for n in range(101):
        v=[sum(x*y for x,y in zip(row,v)) for row in M]
        if n>=5:
            a.append(6*a[-1]-9*a[-2]-a[-3]+4*a[-4]+a[-5])
        assert v[0]==a[n]
    print("A(100) =",a[100])
