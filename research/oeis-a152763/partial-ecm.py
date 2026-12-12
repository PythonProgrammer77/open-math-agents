"""Search for a refutation and record rigorous positive instances via partial factors."""
from concurrent.futures import ThreadPoolExecutor
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from math import prod
import json,subprocess,sys,time
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'dec11-live/gmpy2-site'))
import gmpy2 as g
gp=str(here.parent/'dec11-live/pari-tools/usr/bin/gp')
rows=defaultdict(list)
for line in (here/'factors-2500-300000.txt').read_text().splitlines():
 k,p=map(int,line.split());rows[k].append(p)
prime_powers=[]
p=g.mpz(2)
while p<=8000:
 n=int(p)
 while n*int(p)<=8000:n*=int(p)
 prime_powers.append(n)
 p=g.next_prime(p)
exponent=prod(prime_powers)
def isprime(n):
 if n<=300000:return True
 if not g.is_prime(n,15):return False
 try:
  job=subprocess.run([gp,'-fq'],input=f'print(isprime({n}))\n',text=True,capture_output=True,timeout=2)
  return job.returncode==0 and job.stdout.strip()=='1'
 except subprocess.TimeoutExpired:return False
def carry(m,p):
 n=m-1;r=0
 while n>=p:
  n//=p;r+=n&1
 return r
def classify(k):
 M=2**(k+1)-3; B=M
 F={};unknown=[]
 for p in rows[k]:
  B,e=g.remove(B,p);F[p]=int(e)
 def split(n,depth):
  n=int(n)
  if n==1:return
  if isprime(n):
   F[n]=F.get(n,0)+1;return
  if depth:
   for base in (2,3):
    a=int(g.gcd(g.powmod(base,exponent,n)-1,n))
    if 1<a<n:
     split(a,depth-1);split(n//a,depth-1);return
  unknown.append(n)
 split(B,3)
 verify=prod(p**e for p,e in F.items())*prod(unknown)
 assert verify==M
 low=Fraction(1)
 sparse=[]
 for p,e in F.items():
  r=carry(M,p)
  low*=Fraction(r+e+1,r+1)
  h=k.bit_length()-1
  if pow(p,69*h*(r+1))<=M**100:sparse.append([p,r])
 multiplicities=[]
 for n in unknown:
  t=0;z=n
  while z>=300001:z//=300001;t+=1
  multiplicities.append(t)
 upper=low*2**sum(multiplicities)
 return {'k':k,'factors':F,'unknown':unknown,'caps':multiplicities,'lower':str(low),'upper':str(upper),'settled':upper<k,'refutation':low>=k,'sparse':sparse}
ks=list(range(264,851))+list(range(870,2201,17))
out=here/'expanded-factors.jsonl'
with out.open('w') as f, ThreadPoolExecutor(2) as t:
 for i,r in enumerate(t.map(classify,ks)):
  f.write(json.dumps(r)+'\n');f.flush()
  if r['refutation'] or i%75==0:print(r['k'],r['settled'],'sparse classes',len(r['sparse']),'refutation',r['refutation'],flush=True)
