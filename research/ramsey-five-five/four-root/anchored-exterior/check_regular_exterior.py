"""Independent standard-library verifier for four-root exterior certificates.

The input is a directory of McKay (3,5) and (4,4) graph6 files and one or
more generated JSON certificates. No LP solver or constraint generator is used.
"""
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations,combinations_with_replacement,permutations,product
from math import comb
from pathlib import Path
from hashlib import sha256
import json,re,sys

P=list(combinations(range(4),2));D=5354228880;TARGET=(3*D+66)//67
LOW=(0,0,0,0,0,1,2,3,4,6,8,10,12,17,22,27,32,41,50,57,68,77,88,101,116)
HIGH=(0,0,1,3,5,8,12,16,21,27,33,40,48,53,60,66,72,79,85,92,100,107,114,122,132)
SMALL={(2,2):2,(2,3):3,(2,4):4,(2,5):5,(3,3):6,(3,4):9,(3,5):14,(4,4):18,(4,5):25}
EXPECTED={('35',3):3,('35',4):7,('35',5):13,('35',6):32,('35',7):71,('35',8):179,('35',9):290,('35',10):313,('35',11):105,('35',12):12,('35',13):1,('44',15):640,('44',16):2,('44',17):1}


def each(x):
    while x:
        bit=x&-x;yield bit.bit_length()-1;x-=bit


def subgraph_size(a,mask):return sum((a[i]&mask).bit_count() for i in each(mask))//2

def graph(word):
    n=ord(word[0])-63;bits=''.join(f'{ord(ch)-63:06b}' for ch in word[1:]);a=[0]*n
    for v in range(n):
        for u in range(v):
            if bits[v*(v-1)//2+u]=='1':a[v]|=1<<u;a[u]|=1<<v
    return tuple(a)


@cache
def catalog(folder,kind,n):
    data=(Path(folder)/f'r{kind}_{n}.g6').read_text().splitlines();assert len(data)==EXPECTED[kind,n]
    return [graph(s) for s in data]


@cache
def donor_options(folder,n,a,b):
    by=defaultdict(set)
    for g in catalog(folder,'35',n):
        full=(1<<n)-1;total=subgraph_size(g,full)
        for x,neighbors in enumerate(g):
            if neighbors.bit_count()!=a+1:continue
            for y in each(neighbors):
                if g[y].bit_count()!=b+1:continue
                left=neighbors^(1<<y);right=g[y]^(1<<x)
                assert not left&right
                private=full&~(left|right|(1<<x)|(1<<y));internal=subgraph_size(g,private)
                for u in permutations(each(left)):
                    for v in permutations(each(right)):
                        bits=sum(((g[i]>>j)&1)<<(h*len(v)+k) for h,i in enumerate(u) for k,j in enumerate(v))
                        words=tuple(sorted(sum(((g[z]>>w)&1)<<p for p,w in enumerate(u+v)) for z in each(private)))
                        by[bits].add((total,internal,words))
    return by


def parameters(d,t,c):
    # Invert the counts of vertices adjacent to every root in S, for every S.
    sup=[0]*16;sup[0]=39
    for i in range(4):sup[1<<i]=d-3;sup[15^(1<<i)]=t[i]-1
    for pair,h in zip(P,c):sup[sum(1<<x for x in pair)]=h-2
    result=[sum((-1)**((B^A).bit_count())*sup[B] for B in range(16) if B&A==A) for A in range(16)]
    assert min(result)>=0 and sum(result)==39
    return result


def base(t,blocks):
    groups=[];n=4
    for z in t:groups.append(tuple(range(n,n+z-1)));n+=z-1
    a=[0]*n
    def put(x,y):a[x]|=1<<y;a[y]|=1<<x
    for i,j in P:put(i,j)
    for i,u in enumerate(groups):
        for x in u:
            for root in range(4):
                if root!=i:put(x,root)
    for (i,j),bits in zip(P,blocks):
        for z,x in enumerate(groups[i]):
            for k,y in enumerate(groups[j]):
                if bits>>(z*len(groups[j])+k)&1:put(x,y)
    return a,groups


def isclique(a,vertices):return all(a[i]>>j&1 for i,j in combinations(vertices,2))

def mono_five(a):
    return any((v:=subgraph_size(a,sum(1<<x for x in q))) in (0,10) for q in combinations(range(len(a)),5))


def orbit(t,blocks):
    result=set()
    for pp in product(*(permutations(range(s-1)) for s in t)):
        moved=[]
        for (i,j),b in zip(P,blocks):
            w=t[j]-1
            moved.append(sum(((b>>(p*w+q))&1)<<(k*w+l) for k,p in enumerate(pp[i]) for l,q in enumerate(pp[j])))
        result.add(tuple(moved))
    return result


def extrema(n,r,s,folder):
    if r>s:
        lo,hi=extrema(n,s,r,folder);return comb(n,2)-hi,comb(n,2)-lo
    if r<=2:return 0,0
    if (r,s)==(4,5):return LOW[n],HIGH[n]
    if r==3 and 3<=n<=13:
        viable=[]
        for a in catalog(folder,'35',n):
            if s<5 and any(subgraph_size(a,sum(1<<x for x in q))==0 for q in combinations(range(n),s)):continue
            viable.append(sum(map(int.bit_count,a))//2)
        if viable:return min(viable),max(viable)
    if (r,s)==(4,4) and n>=15:
        es=[sum(map(int.bit_count,a))//2 for a in catalog(folder,'44',n)];return min(es),max(es)
    def turan(k):return comb(n,2)-sum(comb((n+i)//(k-1),2) for i in range(k-1))
    return comb(n,2)-turan(s),turan(r)


def check_form(folder,d,t,c,blocks,proof):
    a,groups=base(t,blocks);f=len(a);full=(1<<f)-1;blue=[full^x^(1<<i) for i,x in enumerate(a)]
    pop=parameters(d,t,c)
    for i in range(4):pop[15^(1<<i)]=0
    active=[i for i,z in enumerate(pop) if z];outside=sum(pop);assert outside+f==43
    rf=[];bf=[]
    for q in combinations(range(f),4):
        m=sum(1<<x for x in q)
        if isclique(a,q):rf.append(m)
        if isclique(blue,q):bf.append(m)
    opts=[];cells=[];sides=[]
    for h,(i,j) in enumerate(P):
        opts.append(donor_options(folder,c[5-h],len(groups[i]),len(groups[j]))[blocks[h]])
        cells.append(sum(1<<z for z in P[5-h]));sides.append(groups[i]+groups[j])
    variables=[];upper=[]
    for w in range(1<<f):
        m=w&15
        if not pop[m] or any((w&x)==x for x in rf) or any(not(w&x) for x in bf):continue
        birth=-1;s=-1
        if m.bit_count()==2:
            birth=cells.index(m);s=sum(((w>>i)&1)<<h for h,i in enumerate(sides[birth]))
            # A missing projection makes this column identically zero in any realization.
            if not any(s in trace for _,_,trace in opts[birth]):continue
        variables.append(('r',w,m,birth,s));upper.append(pop[m])
    for h,templates in enumerate(opts):
        for ed,internal,trace in templates:variables.append(('h',h,ed,internal,trace));upper.append(1)
    for i,j in combinations_with_replacement(active,2):variables.append(('e',i,j));upper.append(comb(pop[i],2) if i==j else pop[i]*pop[j])
    totals=[0]*len(variables);rhs=0
    def known(r,b):
        out=full&~(r|b)
        for i in each(r):out&=a[i]
        for i in each(b):out&=blue[i]
        return out
    for key,weight in proof['terms']:
        assert type(weight) is int and weight>0
        sign=1 if key[-1]=='U' else -1;assert key[-1] in 'UL';k=key[:-1];co=[]
        if k in ('all','exterior'):
            bound=outside;co=[int(v[0]=='r') for v in variables]
        elif k.startswith(('cell-','opposite-cell-','degree-','opposite-degree-')):
            invert=k.startswith('opposite-');z=int(k.split('-')[-1]);cell='cell-' in k
            bound=pop[z] if cell else d-a[z].bit_count()
            if invert:bound=outside-bound
            co=[int(v[0]=='r' and ((v[2]==z if cell else bool(v[1]>>z&1))!=invert)) for v in variables]
        elif k.startswith('flag-'):
            r,b=map(int,k.split('-')[1:]);bound=SMALL[tuple(sorted((5-r.bit_count(),5-b.bit_count())))]-1-known(r,b).bit_count()
            co=[int(v[0]=='r' and v[1]&r==r and not v[1]&b) for v in variables]
        elif k.startswith('one'):
            p=int(k[3:]);bound=1;co=[int(v[0]=='h' and v[1]==p) for v in variables]
        elif k.startswith('private-edges-'):
            p=int(k.split('-')[-1]);m=cells[p];bound=0;co=[int(v==('e',m,m))-(v[3] if v[0]=='h' and v[1]==p else 0) for v in variables]
        elif k.startswith('trace-'):
            p,s=map(int,k.split('-')[1].split('.'));bound=0;co=[int(v[0]=='r' and v[3]==p and v[4]==s)-(v[4].count(s) if v[0]=='h' and v[1]==p else 0) for v in variables]
        elif k=='score':
            bound=TARGET;co=[(2*c[5-v[1]]-19)*(D//v[2]) if v[0]=='h' else 0 for v in variables]
        elif k.startswith('total-degree-'):
            m=int(k.split('-')[-1]);bound=d*pop[m];co=[(v[1].bit_count() if v[0]=='r' and v[2]==m else v[1:].count(m) if v[0]=='e' else 0) for v in variables]
        elif k.startswith('extrema-'):
            r,b=map(int,k.split('-')[1].split('.'));K=known(r,b);inside={m for m in active if m&r==r and not m&b};n=K.bit_count()+sum(pop[m] for m in inside)
            lo,hi=extrema(n,5-r.bit_count(),5-int(bool(b)),folder)
            if r.bit_count()==1 and not b:lo=max(lo,201-HIGH[42-d]);hi=min(hi,201-LOW[42-d])
            if not r and b.bit_count()==1:lo=max(lo,comb(42-d,2)-201+LOW[d]);hi=min(hi,comb(42-d,2)-201+HIGH[d])
            bound=(hi if sign==1 else lo)-subgraph_size(a,K)
            co=[((v[1]&K).bit_count() if v[0]=='r' and v[2] in inside else int(v[1] in inside and v[2] in inside) if v[0]=='e' else 0) for v in variables]
        else:raise ValueError(key)
        rhs+=sign*weight*bound
        for j,z in enumerate(co):totals[j]+=sign*weight*z
    low=sum(min(0,y)*hi for y,hi in zip(totals,upper));assert rhs==proof['rhs'] and low==proof['lower'] and low>rhs
    return low-rhs


def check(folder,file):
    item=json.loads(Path(file).read_text());d,t,c=item['d'],item['t'],item['c'];options=[]
    for p,(i,j) in enumerate(P):
        n=c[5-p];by=donor_options(folder,n,t[i]-1,t[j]-1);values={}
        for m,templates in by.items():values[m]=max((2*n-19)*(D//h) for h,_,_ in templates)
        options.append(values)
    best=[max(z.values()) for z in options];slack=sum(best)-TARGET
    permitted=set();allscore=0
    for trial in product(*[[m for m,v in opt.items() if v>=mm-slack] for opt,mm in zip(options,best)]):
        if sum(opt[m] for opt,m in zip(options,trial))<TARGET:continue
        allscore+=1
        if not mono_five(base(t,trial)[0]):permitted.add(trial)
    assert (allscore,len(permitted))==(item['score_admissible_labelings'],item['five_free_labelings'])
    covered=set();excluded=0
    for o in item['orbits']:
        orb=orbit(t,o['blocks']);assert len(orb)==o['labelings'] and orb.isdisjoint(covered);covered.update(orb)
        if o['status']=='CUT':
            gap=check_form(folder,d,t,c,o['blocks'],o['proof']);excluded+=1
            print(f"{item['id']} block {o['blocks']}, integer contradiction margin {gap}")
    assert covered==permitted
    print(f"{item['id']} population, degree {d}, triple {t}, pair {c}, {allscore} score-admissible labeled cores, {len(permitted)} five-free, {excluded}/{len(item['orbits'])} core orbits excluded",flush=True)

if __name__=='__main__':
    folder,*files=sys.argv[1:]
    for file in files:check(folder,file)
