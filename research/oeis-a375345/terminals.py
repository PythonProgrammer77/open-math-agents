from math import isqrt,lcm
from array import array
from pathlib import Path
import sys
d=Path(__file__).resolve().parent
def primes(n):
 s=bytearray(b'\x01')*(n+1);s[:2]=b'\0\0'
 for i in range(2,isqrt(n)+1):
  if s[i]:s[i*i::i]=b'\0'*(((n-i*i)//i)+1)
 return [i for i in range(2,n+1) if s[i]]
low=10**10;hi=low+10**6
fac=array('I',[0])*(hi-low+1)
for p in primes(isqrt(hi))[1:]:
 for h in range(max(p*p,((low+p-1)//p)*p),hi+1,p):
  if not fac[h-low]:fac[h-low]=p
with (d/'segmented-targets.tsv').open('w') as f:
 for h in range(low+1,hi+1,2):
  if fac[h-low]:print(h,fac[h-low],file=f)
Q=primes(18000);pool={}
for n in [9,11,13,16,19,23,25,29,32,37,41]:
 M=lcm(*range(1,n+1))
 for p in Q[3:]:
  if M%p==0:continue
  k=pow(M,-1,p); k+=max(0,(10**10-(M*k-1)+M*p-1)//(M*p))*p
  for i in range(2):
   h=M*(k+i*p)-1
   if h<10**18 and h>p:pool[h]=p
with (d/'smooth-successor-targets.tsv').open('w') as f:
 for h,p in sorted(pool.items()):print(h,p,file=f)
print('full interval',sum(bool(fac[i]) for i in range(1,len(fac),2)),'designed composites',len(pool))
