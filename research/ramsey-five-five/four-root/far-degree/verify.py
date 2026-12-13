"""Check the degree-19/23 exceptional-core theorem from the receiver requirement."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
import argparse

CEIL=(90,96,100,105,110)
def degree_histograms(far):
    for lo in range(far+1):
        hi=far-lo
        for n20 in range(44-far):
            for n22 in range(44-far-n20):
                middle=43-far-n20-n22
                n=(lo,n20,middle,n22,hi)
                total=sum((19+i)*v for i,v in enumerate(n))
                if total%2 or total//2>451 or middle<11*far:continue
                assert (middle-11*far)%2==0
                yield n,total//2,(middle-11*far)//2

def place_deficits(degrees,red,blue):
    def rec(index,marking,left_r,left_b):
        if index==len(degrees):yield tuple(marking);return
        upper=marking[-1] if index and degrees[index]==degrees[index-1] else (red,blue)
        for r in range(left_r+1):
            for b in range(left_b+1):
                if index and degrees[index]==degrees[index-1] and (r,b)>upper:continue
                yield from rec(index+1,marking+[(r,b)],left_r-r,left_b-b)
    yield from rec(0,[],red,blue)

class CoreEnumeration:
    def __init__(self,degrees):
        self.d=degrees;self.n=len(degrees);self.full=(1<<self.n)-1
        self.weight=[v-21 for v in degrees];self.by_weight={}
        self.wsum=[0]*(1<<self.n)
        for s in range(1,1<<self.n):
            bit=s&-s;self.wsum[s]=self.wsum[s^bit]+self.weight[bit.bit_length()-1]

    def subsets(self,available,needed):
        if available not in self.by_weight:
            table=defaultdict(list);mask=available
            while True:
                table[self.wsum[mask]].append(mask)
                if not mask:break
                mask=(mask-1)&available
            self.by_weight[available]=table
        return self.by_weight[available].get(needed,())

    def graphs(self,targets):
        n=self.n;g=[0]*n
        # Every undirected exceptional edge contributes its product of weights twice.
        if sum(w*a for w,a in zip(self.weight,targets))%2:return
        def extend(left):
            if not left:yield tuple(g);return
            candidates=None;vertex=None
            for i in range(n):
                if not (left>>i&1):continue
                row=self.subsets(left^(1<<i),targets[i]-self.wsum[g[i]])
                if not row:return
                if candidates is None or len(row)<len(candidates):candidates=row;vertex=i
            i=vertex;remaining=left^(1<<i)
            for row in candidates:
                g[i]|=row;other=row
                while other:
                    bit=other&-other;g[bit.bit_length()-1]|=1<<i;other^=bit
                yield from extend(remaining)
                other=row
                while other:
                    bit=other&-other;g[bit.bit_length()-1]^=1<<i;other^=bit
                g[i]^=row
        yield from extend(self.full)

def five(g):
    def extend(mask,need):
        if need==1:return bool(mask)
        while mask.bit_count()>=need:
            bit=mask&-mask;mask^=bit
            if extend(mask&g[bit.bit_length()-1],need-1):return True
        return False
    return extend((1<<len(g))-1,5)

def witness_options(degrees,g,deficits):
    options={}
    for i,(deg,minus) in enumerate(zip(degrees,deficits)):
        if deg not in (19,20) or minus:continue
        single=[(j,) for j,d in enumerate(degrees) if d==23 and g[i]>>j&1]
        recipients=[j for j,d in enumerate(degrees) if d==22 and g[i]>>j&1]
        pair=[(j,k) for j,k in combinations(recipients,2) if not g[j]>>k&1]
        if not single and not pair:return None
        options[i]=single+pair
    return options

def assign(g,options):
    picked=[0]*len(g);order=sorted(options,key=lambda i:len(options[i]))
    def build(at):
        if at==len(order):return True
        i=order[at]
        for recipients in options[i]:
            if any(picked[j].bit_count()>=4 or picked[j]&g[i] for j in recipients):continue
            for j in recipients:picked[j]|=1<<i
            if build(at+1):return True
            for j in recipients:picked[j]^=1<<i
        return False
    return build(0)

def check(n,m,r,b):
    degrees=tuple(d for d,k in zip(range(19,24),n) if d!=21 for _ in range(k))
    enum=CoreEnumeration(degrees);stats=Counter()
    for marks in place_deficits(degrees,r,b):
        stats['assignments']+=1
        targets=[CEIL[d-19]+CEIL[23-d]-x-y-comb(42-d,2)+m-21*d for d,(x,y) in zip(degrees,marks)]
        for g in enum.graphs(targets):
            stats['graphs']+=1;blue=tuple(enum.full^(1<<i)^row for i,row in enumerate(g))
            if five(g) or five(blue):continue
            stats['ramsey']+=1
            red_opts=witness_options(degrees,g,[x for x,y in marks])
            blue_opts=witness_options([42-d for d in degrees],blue,[y for x,y in marks])
            if red_opts is None or blue_opts is None:continue
            stats['local']+=1
            if assign(g,red_opts) and assign(blue,blue_opts):stats['joint']+=1
    return tuple(stats[k] for k in ('assignments','graphs','ramsey','local','joint'))

def main():
    p=argparse.ArgumentParser();p.add_argument('--output',type=Path);p.add_argument('--compare',type=Path);a=p.parse_args()
    result={};hist=list(degree_histograms(3))
    for n,m,L in hist:
        for r in range(L+1):result[(*n,r)]=check(n,m,r,L-r)
    lines=[' '.join(map(str,key+result[key])) for key in sorted(result)]
    if a.output:a.output.write_text('\n'.join(lines)+'\n')
    if a.compare:
        reference={tuple(map(int,s.split()[:6])):tuple(map(int,s.split()[6:])) for s in a.compare.read_text().splitlines()}
        assert reference==result
    totals=tuple(sum(z[k] for z in result.values()) for k in range(5))
    print(len(hist),'degree histograms;',len(result),'red/blue deficit splits')
    print('deficit markings, signed cores, Ramsey cores, separate root choices, joint assignments:',*totals)
    assert len(hist)==40 and len(result)==80 and totals==(904,16300,14964,842,0)
if __name__=='__main__':main()
