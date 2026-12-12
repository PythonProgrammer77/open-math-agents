from pathlib import Path
from math import gcd,lcm,isqrt
from array import array
import json
d=Path(__file__).resolve().parent;B=600;N=25000;size=2*B+1
s=bytearray([1])*(N+1);s[:2]=b'\0\0'
for k in range(2,isqrt(N)+1):
 if s[k]:s[k*k::k]=b'\0'*((N-k*k)//k+1)
weights=array('Q',[0])*(size*B);primes=[]
def order(a,p):
 t=p-1;n=t;q=2
 while q*q<=n:
  if not n%q:
   while not n%q:n//=q
   while not t%q and pow(a,t//q,p)==1:t//=q
  q+=1
 if n>1:
  while not t%n and pow(a,t//n,p)==1:t//=n
 return t
for p in range(5,N+1):
 if not s[p]:continue
 A=order(2,p);C=order(3,p);q=lcm(A,C);primes.append((q,p))
 rev={};term=pow(2,-B,p)
 for u in range(min(A,size)):
  rev[term]=u;term=term*2%p
 inv=pow(3,-1,p);term=1;den=(10**8+q-1)//q
 for v in range(1,min(C,B)+1):
  term=term*inv%p;u=rev.get(term)
  if u is None:continue
  for jj in range(v-1,B,C):
   at=jj*size
   for ii in range(u,size,A):weights[at+ii]+=den
best=sorted(((w,i%size-B,i//size+1) for i,w in enumerate(weights) if w>20_000_000 and gcd(i%size-B,i//size+1)==1),reverse=True)[:20]
upper,u,v=best[0];assert upper<47_200_000,(upper,u,v)
# Joint order d divides both periods. For every d<=500 verify that the entire
# gcd of the two powered differences has no prime divisor above 25000.
for t in range(1,501):
 n=gcd(2**t-1,3**t-1)
 for q in range(2,25001):
  if q*q>n:break
  while n%q==0:n//=q
 assert n<=25000,(t,n)
# |2^u 3^v - 1|, after clearing denominators, is below 6^600.
# At most 106 distinct primes greater than 25000 can divide it.
assert 25000**107>6**600
assert upper*501+106*10**8 < 10**8*501
print('All primitive slopes |u|<=600, 1<=v<=600:',upper,'/ 100000000 + 106/501 < 1; maximizer',u,v)
print('Any blocking prime belongs to the gcd for its subgroup order; every large prime therefore has order at least 501.')
