"""Rank rows by the exact number of openings after a fixed modular sieve."""
from pathlib import Path
from math import gcd,isqrt
import sys,collections
D=Path(__file__).resolve().parent;L,P,lo,hi=map(int,sys.argv[1:5])
sieve=bytearray(b'\1')*(P+1);sieve[:2]=b'\0\0'
for i in range(2,isqrt(P)+1):
 if sieve[i]:sieve[i*i::i]=b'\0'*((P-i*i)//i+1)
periods=[];bits={};ones=(1<<L)-1
for p in range(3,P+1,2):
 if not sieve[p] or pow(4,L,p)!=1:continue
 powers=[];logs={};a=1
 while a not in logs:
  logs[a]=len(powers);powers.append(a);a=4*a%p
 order=len(powers)
 if order not in bits:
  copies=ones//((1<<order)-1)
  bits[order]=[copies<<k for k in range(order)]
 params=[]
 for a in powers:
  params.append(tuple(bits[order][logs[v]] if v in logs else 0 for v in ((a+1)%p,(1-a)%p,(a-1)%p)))
 periods.append((order,params,p))
result=[]
for residue in range(L):
 masks=[0,0,0]
 for order,params,p in periods:
  u,v,w=params[residue%order];masks[0]|=u;masks[1]|=v;masks[2]|=w
 good=[ones^m for m in masks]
 for n in range(lo+(residue-lo)%L,hi+1,L):
  q,r=divmod(n,L);part=(1<<r)-1
  counts=[q*g.bit_count()+(part&g).bit_count() for g in good]
  result.append((sum(counts)/n,n,*counts))
result.sort()
with (D/f'rank-{L}.tsv').open('w') as out:
 for row in result:print(*row,file=out)
print('period',L,'primes',len(periods),'range',lo,hi,'best',result[:5],flush=True)
