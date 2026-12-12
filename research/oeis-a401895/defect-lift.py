"""Exact mixed real and decimal-adic cylinders following a first noncanonical block."""
import sys
from collections import Counter
M=10**6
lam,stop=map(int,sys.argv[1:3])
prefix=[(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4),(1,2,0),(1,4,2),(2,72,0),(2,74,2),(3,2,850),(3,4,852),(3,772,0),(3,774,2)]
def rev(x):return int(f'{x:06d}'[::-1])
INV=pow(777,-1,M)
# st=(U,V,reversed-U,reversed-V,lowA,lowB,lowC,realA,realB,realC,As,Bs,source)
def limits(st,H,T):
 u,v,_,_,_,_,_,A,B,C,*_=st
 R=2*M*H*T-3*666666*C*T-3000*(777*A*v+858*B*u)
 # Use a ceiling to widen the interval; no actual completion can be dropped.
 W=3000*(777*A+858*B)+(3*666666*lam*T+3000*(777*(v+1)+858*(u+1))+M-2)//(M-1)+(6*M*T+M*M-1)//(M*M)
 return R,W
def viable(st,H,T):
 R,W=limits(st,H,T);return 0<=R<=W
def first():
 for e,a,b in prefix:
  p=10**(6-e)
  for u in range(a*p,(a+1)*p):
   ru=rev(u);rv=((666666-858*ru)*INV)%M;v=rev(rv)
   if v//p==b:
    st=(u,v,ru,rv,1,1,0,1,1,0,(1,),(1,),(e,a,b))
    if viable(st,1,M):yield st
def extend_cols(st,H,T):
 u,v,ru,rv,al,bl,cl,A,B,C,aa,bb,src=st
 h=len(aa);cross=sum(aa[i]*bb[h-i] for i in range(1,h))
 pairs=([(0,0)] if cross==1 else [(0,1),(1,0)] if cross==0 else [])
 for a,b in pairs:
  ab=(u,v,ru,rv,al+a*H,bl+b*H,cl,A*M+a,B*M+b,C*M,aa+(a,),bb+(b,),src)
  R,W=limits(ab,H,T);unit=3*666666*T
  for c in range(max(0,-((W-R)//unit)),min(lam,R//unit)+1):
   yield (u,v,ru,rv,al+a*H,bl+b*H,cl+c*H,A*M+a,B*M+b,C*M+c,aa+(a,),bb+(b,),src)
def step(st,H,T):
 u,v,ru,rv,al,bl,cl,A,B,C,aa,bb,src=st
 N=2+1999998*cl+3*(858*bl*ru+777*al*rv);assert N%T==0
 for a in range(10):
  b=-(N//T+3*858*bl*a)%10 # 3*777*al == 1 mod 10
  x=(10*u+a,10*v+b,ru+a*T,rv+b*T,al,bl,cl,A,B,C,aa,bb,src)
  if viable(x,H,T*10):yield x
states=list(first());H=1;T=M
print('lambda',lam,'lookahead 6','survivors',len(states),'branches',dict(Counter(s[-1] for s in states)),flush=True)
for t in range(6,stop):
 if t%6==0:
  H*=M;states=[x for st in states for x in extend_cols(st,H,T)]
 states=[x for st in states for x in step(st,H,T)];T*=10
 print('depth',t+1,'states',len(states),'branches',dict(Counter(s[-1] for s in states)),flush=True)
 if not states or len(states)>180000:break
