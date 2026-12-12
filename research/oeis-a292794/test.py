"""Check the exact candidates and measure how much nearby divisibility alone excludes."""
from math import gcd,lcm,isqrt
from pathlib import Path
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 180
F=[0,1]
while len(F)<=N:F.append(F[-1]+F[-2])
L=1
for i in range(1,N+1):L=lcm(L,F[i])
while F[-1]<=L:F.append(F[-1]+F[-2])
top=len(F)-2
for j in range(34):F.append(F[-1]+F[-2])
pr=bytearray([1])*(len(F));pr[:2]=b'\0\0'
for i in range(2,isqrt(top)+1):
 if pr[i]:pr[i*i::i]=b'\0'*((len(pr)-1-i*i)//i+1)
L=1
ds=[1]*len(F);rad=[1,2,4,8,16,32]
count=0;hit=[0]*len(rad);near=[];maxbits=0
for n in range(1,N+1):
 L=lcm(L,F[n])
 for m in range(n,len(F),n):ds[m]=lcm(ds[m],F[n])
 if n<4:continue
 for r in range(n+1,top+1):
  if F[r]>L:break
  if not (pr[r] or (r%2==0 and r//2>n and pr[r//2])):continue
  count+=1
  if L%F[r]==F[r-1]:print('COUNTEREXAMPLE',n,r,flush=True);sys.exit(0)
  if n not in (20,40,80,120,N):continue
  cap=(L-F[r-1])//F[r]
  d=1;won=False
  for h in range(1,33):
   if r-h>0:d=lcm(d,ds[r-h])
   d=lcm(d,ds[r+h])
   if h not in rad:continue
   low=(-F[r-1]*pow(F[r],-1,d))%d if d>1 else 0
   won|=low>cap
   hit[rad.index(h)]+=won
   if h==32 and not won:near.append((n,r,d.bit_length(),cap.bit_length()))
 if n in (20,40,80,120,N):print('through n',n,'rough candidates',count,'offset exclusions sampled cumulatively',hit,'surviving sample',near[-1:] if near else [],flush=True)
print('Limits',N,top,'checked rough candidates',count,'representative of untreated range',near[:1])
