"""Enumerate all row placements and constants of the two joint label patterns."""
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from NetOverlay import BASES, ROWS, masks, binkernel
from NetChartChange import ALT

class Group:
 def __init__(self,dims,mode):
  self.base,self.quad,self.tern=dims
  self.bits=self.base+(2 if '4' in mode else 1)*self.quad if '2' in mode or '4' in mode else 0
  self.low=sum(1<<(self.base+2*j) for j in range(self.quad)) if '4' in mode else 0
  self.top=(1<<self.bits)-1
  T=3**self.tern if '3' in mode else 1
  self.ternary=[]
  for i in range(T):
   row=[]
   for j in range(T):
    x,y=i,j;v=0
    for k in range(self.tern):
     v+=(x%3+y%3)%3*3**k;x//=3;y//=3
    row.append(v)
   self.ternary.append(row)
  self.inv3=[r.index(0) for r in self.ternary]
  self.mode=mode
 def encode(self,l):
  b,f,t=l
  if '4' in self.mode:v=b|(f<<self.base)
  elif '2' in self.mode:v=b|sum((f>>(2*j)&1)<<(self.base+j) for j in range(self.quad))
  else:v=0
  return v|((t if '3' in self.mode else 0)<<self.bits)
 def add(self,x,y):
  return (((x^y)^((x&y&self.low)<<1))&self.top)|(self.ternary[x>>self.bits][y>>self.bits]<<self.bits)
 def neg(self,x):
  return ((x^((x&self.low)<<1))&self.top)|(self.inv3[x>>self.bits]<<self.bits)
def reach(names,grp,axes):
 a={0}
 for j in axes:a={grp.add(x,y) for x in a for y in names[j]}
 return a
def candidates(names,grp,mode):
 C=None
 for i,j in combinations(range(7),2):
  others=[k for k in range(7) if k not in (i,j)]
  h=reach(names,grp,others)
  origins={grp.add(x,y) for x in names[i] for y in names[j]}
  if C is None:C={grp.add(next(iter(origins)),x) for x in h}
  for z in origins:
   nz=grp.neg(z)
   C={c for c in C if grp.add(c,nz) in h}
 return C
def tuples(names,grp,C):
 h=defaultdict(list)
 for v in product(range(12),repeat=5):
  z=0
  for j,s in enumerate(v,2):z=grp.add(z,names[j][s])
  h[z].append(v)
 out={}
 for c in C:
  rs=[]
  for i,j in product(range(12),repeat=2):
   z=grp.add(c,grp.neg(grp.add(names[0][i],names[1][j])))
   rs.extend((i,j,*v) for v in h.get(z,()))
  out[c]=rs
 return out

def prune(rows):
 by=[set() for _ in range(3024)];ps=[[p*144+12*r[j]+r[k] for p,(j,k) in enumerate(combinations(range(7),2))] for r in rows]
 for i,t in enumerate(ps):
  for p in t:by[p].add(i)
 live=set(range(len(rows)));sizes=[len(live)]
 while True:
  bad=[]
  for i in live:
   conflicts=set.union(*(by[p] for p in ps[i]));conflicts.discard(i)
   if any(q.issubset(conflicts) for q in by):bad.append(i)
  if not bad:break
  for i in bad:
   live.remove(i)
   for p in ps[i]:by[p].discard(i)
  sizes.append(len(live))
 return [rows[i] for i in sorted(live)],sizes

def covers(rows):
 pairs=list(combinations(range(7),2));need=(1<<3024)-1
 sets=[sum(1<<(i*144+12*r[j]+r[k]) for i,(j,k) in enumerate(pairs)) for r in rows]
 opts=[0]*3024
 for i,ss in enumerate(sets):
  while ss:
   p=ss&-ss;opts[p.bit_length()-1]|=1<<i;ss^=p
 conf=[]
 for s in sets:
  x=0
  while s:p=s&-s;x|=opts[p.bit_length()-1];s^=p
  conf.append(x)
 count=0;nodes=0;over=False
 rank=sorted(range(len(opts)),key=lambda k:opts[k].bit_count())
 def rec(still,live,stack):
  nonlocal nodes,count,over
  nodes+=1
  if not still:
   count+=1
   return
  best=10000;chs=None
  for k in rank:
   if not still>>k&1:continue
   q=opts[k]&live;h=q.bit_count()
   if not h:return
   if h<best:
    chs=q;best=h
    if h==1:break
  while chs:
   b=chs&-chs;i=b.bit_length()-1;chs^=b
   rec(still^sets[i],live&~conf[i],stack+[i])
 rec(need,(1<<len(rows))-1,[])
 return count,nodes

def first_or_all(rs,limit=None):
 masks=[[0]*12 for _ in range(7)]
 for i,r in enumerate(rs):
  for j,a in enumerate(r):masks[j][a]|=1<<i
 banned=[0]*len(rs)
 for i,r in enumerate(rs):
  m=0
  for j,a in enumerate(r):m|=masks[j][a]
  banned[i]=m
 options=[m for col in masks for m in col]
 rowmask=[sum(1<<(12*j+a) for j,a in enumerate(r)) for r in rs]
 answers=[];nodes=0
 def dfs(open,live,stack):
  nonlocal nodes
  nodes+=1
  if not open:
   answers.append(tuple(stack));return
  q=open;best=len(rs)+1
  while q:
   b=q&-q;q^=b;v=options[b.bit_length()-1]&live;n=v.bit_count()
   if not n:return
   if n<best:best=n;chosen=v
  while chosen and (limit is None or len(answers)<limit):
   b=chosen&-chosen;chosen^=b;i=b.bit_length()-1
   dfs(open^rowmask[i],live&~banned[i],stack+[i])
 dfs((1<<84)-1,(1<<len(rs))-1,[])
 return answers,nodes

def run(case, bases, expected):
    data=[list(map(int,r.split())) for r in (HERE/'fine-labels.txt').read_text().splitlines()]
    tern=[[data[1+12*j+i][2] for i in range(12)] for j in range(7)]
    group=Group([len(bases),0,5],'23')
    names=[[group.encode((sum(((masks(z)[j]>>i)&1)<<k for k,z in enumerate(bases)),0,tern[j][i])) for i in range(12)] for j in range(7)]
    admissible=candidates(names,group,'23')
    shifts={0}
    for direction in names:
        freq=Counter(direction)
        local={group.add(x,group.neg(direction[0])) for x in direction}
        local={h for h in local if Counter(group.add(h,x) for x in direction)==freq}
        shifts={group.add(x,y) for x in shifts for y in local}
    orbit={min(group.add(x,h) for h in shifts) for x in admissible}
    assert len(orbit)*len(shifts)==len(admissible)
    results=Counter()
    for rows in tuples(names,group,sorted(orbit)).values():
        remaining,_=prune(rows)
        if remaining:
            nets,_=covers(remaining)
            lines,_=first_or_all(remaining)
            results[len(remaining),nets,len(lines)]+=1
        else:
            results[0,0,0]+=1
    print(case,len(admissible),len(shifts),results,flush=True)
    assert (len(admissible),len(shifts),results)==expected

if __name__=='__main__':
    run('rank65',ALT,(384,16,{(0,0,0):23,(192,4,0):1}))
    run('rank57',BASES,(64,8,{(0,0,0):7,(512,1024,0):1}))
