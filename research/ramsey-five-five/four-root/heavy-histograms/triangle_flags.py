"""Join the degree-class populations of fully colored, heavy-marked triples."""
from collections import Counter,defaultdict
from itertools import combinations_with_replacement,permutations,product
from math import comb,prod

EDGES=((0,1),(0,2),(1,2))
EDGE_INDEX={xy:i for i,xy in enumerate(EDGES)}

def wedge_key(center,j,k,s,t):
    first,second=sorted(((j,s),(k,t)))
    return center,first,second

def triple_types(group):
    moves=[v for v in permutations(range(3)) if tuple(group[i] for i in v)==group]
    permuted=[[EDGE_INDEX[tuple(sorted((v[i],v[j])))] for i,j in EDGES] for v in moves]
    for states in product(range(4),repeat=3):
        if len({x//2 for x in states})==1 and sum(x%2 for x in states)>1:continue
        if all(states<=tuple(states[k] for k in inds) for inds in permuted):
            yield states

def add_flags(n,full_stars,load,heavy_load,variable,add,monochromatic=None):
    classes=[i for i,x in enumerate(n) if x]
    wedges=defaultdict(list);monos=defaultdict(list);heavy_monos=defaultdict(list)
    for group in combinations_with_replacement(classes,3):
        number=prod(comb(n[i],v) for i,v in Counter(group).items())
        if not number:continue
        cols=[]
        for states in triple_types(group):
            z=variable(number);cols.append((z,1));counts=Counter()
            for c in range(3):
                j,k=[i for i in range(3) if i!=c]
                s=states[EDGE_INDEX[tuple(sorted((c,j)))]]
                t=states[EDGE_INDEX[tuple(sorted((c,k)))]]
                if s//2==t//2:
                    counts[wedge_key(group[c],group[j],group[k],s,t)]+=1
                else:
                    counts[wedge_key(group[c],group[j],group[k],s,4+t//2)]+=1
                    counts[wedge_key(group[c],group[j],group[k],4+s//2,t)]+=1
            for key,amt in counts.items():wedges[key].append((z,amt))
            if len({s//2 for s in states})==1:
                if monochromatic is not None:monochromatic.append((group,states,z,number))
                b=states[0]//2
                for index,(u,v) in enumerate(EDGES):
                    key=(b,group[u],group[v]);monos[key].append((z,1))
                    if states[index]%2:heavy_monos[key].append((z,1))
        add(cols,number,number)
    for (b,i),cells in full_stars.items():
        avail=[x-(i==j) for j,x in enumerate(n)]
        for x,p,own in cells:
            m={2*b:[v-h for v,h in zip(own,p)],2*b+1:p}
            other=[v-a for v,a in zip(avail,own)]
            for j,k in combinations_with_replacement(classes,2):
                for s,t in product(m,repeat=2):
                    if j==k and s>t:continue
                    val=comb(m[s][j],2) if j==k and s==t else m[s][j]*m[t][k]
                    if val:wedges[wedge_key(i,j,k,s,t)].append((x,-val))
            for j,k in product(classes,repeat=2):
                for s in m:
                    val=m[s][j]*other[k]
                    if val:wedges[wedge_key(i,j,k,s,4+1-b)].append((x,-val))
    for terms in wedges.values():add(terms,0,0)
    for (b,j,k),load_terms in load.items():
        scale=1+(j==k)
        blue_const=9*n[j]*(n[k]-(j==k)) if b else 0
        key=(b,j,k)
        add([(v,scale*a) for v,a in monos[key]]+[(v,-a) for v,a in load_terms],blue_const,blue_const)
        add([(v,scale*a) for v,a in heavy_monos[key]]+[(v,-a) for v,a in heavy_load[key]],0,0)
