"""Exact congruence conditions along families of mixed-parity trajectories."""
from math import gcd,isqrt
from collections import Counter
from functools import lru_cache
import json,sys
@lru_cache(100000)
def factor(n):
 out=[]
 for p in range(2,isqrt(n)+1):
  if p*p>n:break
  if n%p:continue
  k=1
  while n%p==0:k*=p;n//=p
  out.append((p,k))
 if n>1:out.append((n,n))
 return tuple(out)
@lru_cache(100000)
def divs(n):
 return tuple(d for i in range(1,isqrt(n)+1) if n%i==0 for d in ([i,n//i] if i*i!=n else [i]))
# Each prime has one required residue and zero or more excluded sub-residues,
# all on powers of that prime. Keep only pairwise disjoint maximal exclusions.
def clause(domain,p,m,r,banned=()):
 base,orig,bans=domain.get(p,(1,0,()))
 if (r-orig)%min(m,base):return None
 if m<base:m,r=base,orig
 r%=m
 exclusions=[]
 for k,u in sorted(bans+tuple(banned)):
  u%=k
  if (u-r)%min(m,k):continue
  if k<=m:return None
  if all((u-v)%h for h,v in exclusions):exclusions.append((k,u))
 if exclusions:
  K=exclusions[-1][0]
  if sum(K//k for k,_ in exclusions)==K//m:return None
 new=domain.copy();new[p]=(m,r,tuple(exclusions));return new

def extend(dom,det,p,q,b,c,g):
 # Bezout( p,q ) applied to x,y yields t+K, and the other combination is det.
 u=pow(p,-1,q) if q>1 else 0;v=(1-u*p)//q;K=u*b+v*c
 for prime,mod in factor(abs(det)):
  required=gcd(g,mod);ban=() if required==mod else ((required*prime,-K),)
  dom=clause(dom,prime,required,-K,ban)
  if dom is None:break
 return dom
def stable(dom,k):
 out={}
 for p,(req,r,bans) in dom.items():
  if k%req:return None
  out=clause(out,p,req,r,[(gcd(mod,k),x) for mod,x in bans])
  if out is None:return None
 return out
def representative(dom):
 a,M=0,1
 for p,(req,r,bans) in dom.items():
  mod=max([q for q,_ in bans]+[req]);v=r
  while any((v-u)%w==0 for w,u in bans):v+=req
  a+=M*(((v-a)*pow(M,-1,mod))%mod);M*=mod
 return a or M
def search(P,Q,H,depth,cap):
 stats=Counter();rt=(P,Q)
 # Mixed parity is automatic unless both p,q are odd; in that case t must be even.
 domain={2:(2,0,())} if P%2 and Q%2 else {}
 stack=[(P,Q,0,0,domain,())]
 while stack:
  p,q,b,c,dom,word=stack.pop();stats['valid phases']+=1
  if stats['valid phases']>cap:stats['truncated']=1;break
  if len(word)>=depth:continue
  D=p*c-q*b
  if D==0:
   assert b%p==0 and c==b//p*q
   if (p,q)==rt and b>0:
    stats['positive returns']+=1;k=b//p;sdom=stable(dom,k)
    if sdom is not None:
     print('MIXED ESCAPE',P,Q,representative(sdom),k,word,flush=True);return stats,True
   stack.append((q,1,c,b//p+p+q,dom,word+(0,)));continue
  for g in divs(gcd(abs(D),p+q)):
   z=(p+q)//g
   if z>H or (b+c)%g:continue
   new=extend(dom,D,p,q,b,c,g)
   if new is not None:stack.append((q,z,c,g+(b+c)//g,new,word+(g,)))
 return stats,False
if __name__=='__main__':
 M,H,depth,cap=map(int,sys.argv[1:5]);stats=Counter()
 for P in range(1,M+1):
  for Q in range(1,M+1):
   if gcd(P,Q)>1:continue
   s,found=search(P,Q,H,depth,cap);stats+=s;stats['starts']+=1
   if found:sys.exit()
  if P%10==0: print(P,dict(stats),flush=True)
 print('finished',M,H,depth,cap,dict(stats),flush=True)
