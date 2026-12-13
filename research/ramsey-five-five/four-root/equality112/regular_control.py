"""Find and then verify a cyclic test graph for the empty saturated-edge relaxation."""
from itertools import combinations
from math import comb
from collections import Counter
from random import Random

def graphs(steps):
    ds=set(steps)|{43-i for i in steps};r=[sum(1<<j for j in range(43) if (j-i)%43 in ds) for i in range(43)];u=(1<<43)-1;return r,[(u&~x)^(1<<i) for i,x in enumerate(r)]

def local(g):
    return Counter((g[0]&g[i]).bit_count() for i in range(1,43) if (g[0]>>i)&1)

def count(g,k):
    def rooted(mask,n):
        if n==1:return mask.bit_count()
        out=0
        while mask.bit_count()>=n:
            i=(mask&-mask).bit_length()-1;mask&=mask-1;out+=rooted(mask&g[i],n-1)
        return out
    x=43*rooted(g[0],k-1);assert x%k==0;return x//k

def search():
    sampler=Random(112);best=None
    for t in range(1800):
        s=sorted(sampler.sample(range(1,22),11));g,h=graphs(s)
        if max(local(g))>=13 or max(local(h))>=13:continue
        a=count(g,5);b=count(h,5);key=(a>0,min(a,b),a+b)
        if best is None or key<best[0]:best=key,s
        if a==0:break
    assert best;return best[1]

def verify(s):
    g,h=graphs(s);assert all(x.bit_count()==22 for x in g) and all(x.bit_count()==20 for x in h)
    for graph in [g,h]:
        assert max((graph[i]&graph[j]).bit_count() for i,j in combinations(range(43),2) if (graph[i]>>j)&1)<=12
    print('red undirected steps modulo 43',s)
    for color,graph in [('red',g),('blue',h)]:print(color,'incident codegrees',dict(sorted(local(graph).items())),'triangles',count(graph,3),'fours',count(graph,4),'fives',count(graph,5))
    assert count(g,3)+count(h,3)==2881 and count(g,5)+count(h,5)>0
if __name__=='__main__':verify(search())
