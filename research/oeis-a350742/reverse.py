from pathlib import Path
import json
d=Path(__file__).resolve().parent
def inc(k):return 8*k*k+4*k+1
def advance(k,u):
 n=u+inc(k);return n//(n&-n)
def pred(k,y):
 c=inc(k)
 if y>=c:return None
 j=max(0,c.bit_length()-y.bit_length())
 if y<<j<=c:j+=1
 v=(y<<j)-c
 assert 0<v<c and v%2 and advance(k,v)==y
 return v
actual=[1];u=1;j=0
for t in range(1,10000):
 if u%2:j+=1;u+=j*j
 else:u//=2
 actual.append(u)
b=[int(s.split()[1]) for s in (d/'bfile').read_text().splitlines() if s.strip() and not s.startswith('#')];assert actual==b[:10000]
t=2;u=1;hits={1:[1],3:[],5:[]}
for k in range(1,1000000):
 x=u+inc(k);s=(x&-x).bit_length()-1
 if t<len(actual):assert actual[t]==u
 v=advance(k,u);assert pred(k,v)==u
 if v in hits:hits[v].append(k+1)
 t+=2+s;u=v
print('Replayed all 10,000 published terms and 999,999 exact inverse steps. Occurrences at compressed pair indices',hits)
for n in (128,512,2048,8192,32768):
 samples=[]
 for y in range(1,32,2):
  v=y;j=n-1
  while j>0:
   u=pred(j,v)
   if u is None:break
   v=u;j-=1
  samples.append((y,n-1-j,j,v))
 print('endpoint index',n,'number of inverse steps until first impossible',[(y,l) for y,l,_,_ in samples])
am=0
for n in range(1001,2001):
 v=1;l=0
 for j in range(n-1,0,-1):
  u=pred(j,v)
  if u is None:break
  v=u;l+=1
 if l>am:am=l;record=n,j,v
print('Longest backward path from 1 over endpoint indices 1001..2000',am,'record',record)
