"""Exact induced-edge extrema for signed cells, from McKay's graph6 catalogs."""
from collections import defaultdict
from gzip import open as gzip_open
from itertools import combinations
from math import comb
from pathlib import Path
import re
import tarfile
from hashlib import sha256
from audit_fusion import CATALOGS,PARENT
HERE=Path(__file__).resolve().parent
def decode(word):
 n=word[0]-63;data=word[1:];G=[0]*n;offset=0
 for j in range(n):
  for i in range(j):
   if(data[offset//6]-63)>>(5-offset%6)&1:G[i]|=1<<j;G[j]|=1<<i
   offset+=1
 return G
def has(G,size,color):
 for Q in combinations(range(len(G)),size):
  if all((G[i]>>j&1)==color for i,j in combinations(Q,2)):return True
 return False
def ec(word):return sum((b-63).bit_count() for b in word[1:])
def catalog_extrema():
 table={}; sources=[]
 def add(p,q,n,lo,hi):
  key=(p,q,n);v=(lo,hi)
  assert key not in table or table[key]==v,(key,v,table.get(key));table[key]=v
  key=(q,p,n);v=(comb(n,2)-hi,comb(n,2)-lo)
  assert key not in table or table[key]==v,(key,v,table.get(key));table[key]=v
 def report(path,n,expected=None,filter_=None):
  f=path if path.is_file() else CATALOGS/path.name
  raw=f.read_bytes()
  source=(gzip_open if f.suffix=='.gz' else open)(f,'rb')
  lo=10**8;hi=-1;count=0;accepted=0
  with source as fd:
   for line in fd:
    word=line.strip();assert word[0]-63==n;count+=1
    if filter_ and not filter_(decode(word)):continue
    accepted+=1;e=ec(word);lo=min(lo,e);hi=max(hi,e)
  if expected is not None:assert expected==count,(path,expected,count)
  sources.append((f.name,count,accepted,lo,hi,sha256(raw).hexdigest()))
  return lo,hi
 for n in range(0,3):
  for p,q in ((3,4),(3,5),(4,4),(4,5)):add(p,q,n,0,comb(n,2))
 for q in (3,4,5):
  for n in range(q):add(2,q,n,0,0)
 for n in range(3,14):
  add(3,5,n,*report(CATALOGS/f'r35_{n}.g6',n))
  if n<=8:add(3,4,n,*report(CATALOGS/f'r35_{n}.g6',n,filter_=lambda G:not has(G,4,0)))
 for n in range(3,9):
  add(4,4,n,*report(PARENT/'small'/f'graph{n}.g6',n,filter_=lambda g:not has(g,4,1) and not has(g,4,0)))
 refcounts={9:14701,10:103706,11:546356,12:1449166,13:1184231,14:130816,15:640,16:2,17:1}
 for n,num in refcounts.items():
  suffix='.g6.gz' if 10<=n<=12 else '.g6'
  add(4,4,n,*report(HERE/f'r44_{n}{suffix}',n,num))
 extreme=defaultdict(list)
 for line in (HERE/'extreme-members.txt').read_text().splitlines():
  m=re.fullmatch(r'r45extreme/r45(\d+)\.(\d+)\.g6',line)
  if m:extreme[int(m[1])].append(int(m[2]))
 assert set(extreme)==set(range(10,24)),sorted(extreme)
 with tarfile.open(PARENT.parent/'r45extreme.tar.gz','r|gz') as tf:
  for member in tf:
   ma=re.fullmatch(r'r45extreme/r45([4-9])\.g6',member.name)
   if ma:
    n=int(ma[1]);counts=[ec(s.strip()) for s in tf.extractfile(member)]
    add(4,5,n,min(counts),max(counts))
 for n,l in sorted(extreme.items()):add(4,5,n,min(l),max(l))
 add(4,5,3,0,3)
 # No root degree here exceeds 22, but the official values for n=24 can also be replayed if desired.
 (HERE/'union-extrema.tsv').write_text(''.join(' '.join(map(str,(*k,*row)))+'\n' for k,row in sorted(table.items())))
 (HERE/'union-sources.tsv').write_text(''.join(' '.join(map(str,t))+'\n' for t in sources))
 for n in range(3,18):print(4,4,n,*table[4,4,n])
 return table
if __name__=='__main__':catalog_extrema()
