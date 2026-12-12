"""Bound the exact Catalan multiplier from only the proved small factors."""
from pathlib import Path
from fractions import Fraction
from collections import defaultdict
import sys
d=Path(__file__).resolve().parent
K,Y=map(int,sys.argv[1:3]);rows=defaultdict(list)
for row in (d/f'factors-{K}-{Y}.txt').read_text().splitlines():
 k,p=map(int,row.split());rows[k].append(p)
def carries(M,p):
 q=M-1;ans=0
 while q>=p:
  q//=p;ans+=q%2
 return ans
def nd(y,b):
 if b<=1:return 0
 hi=max(1,b.bit_length()//(y.bit_length()-1)+1);lo=0
 while hi-lo>1:
  z=(hi+lo)//2
  if pow(y,z)<=b:lo=z
  else:hi=z
 return lo
cnt=[0]*4;records=[];near=[];un=[]
for k in range(3,K+1):
 M=(1<<(k+1))-3;B=M;low=Fraction(1);nt=0
 for p in rows[k]:
  e=0
  while B%p==0:B//=p;e+=1
  assert e>0
  r=carries(M,p);low*=Fraction(r+e+1,r+1);nt+=e
 ell=nd(Y+1,B);upper=low*2**ell
 if B==1:cnt[0]+=1
 elif ell==1:
  r=carries(M,B);low*=Fraction(r+2,r+1);upper=low;cnt[1]+=1
 elif upper<k:cnt[2]+=1
 else:cnt[3]+=1;un.append(k)
 if upper<low:raise ValueError
 if low>=k:print('RIGOROUS REFUTATION INDEX',k,low,flush=True);break
 records.append((low/k,k,low,len(rows[k]),nt,ell,B.bit_length()))
 if k in (32,50,100,185,263,512,1000,2000,K):print('k',k,'known multiplier',float(low),'threshold',k,'unknown factors at most',ell,'classified',upper<k,flush=True)
print('proven classifications exact all small, exact one remaining, strict without factoring leftover, unresolved',cnt,'last resolved',max([k for k in range(3,K+1) if k not in un]),'first unresolved',un[:12])
print('largest lower-bound/threshold ratios',[(k,str(r),f,e,h) for r,k,_,f,e,h,_ in sorted(records,reverse=True)[:12]])
print('largest raw known multiplier',[(v[1],str(v[2]),v[3],v[5]) for v in sorted(records,key=lambda u:u[2],reverse=True)[:12]])
(d/f'unresolved-{K}-{Y}.txt').write_text(' '.join(map(str,un)))
