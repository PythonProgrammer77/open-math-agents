"""Independent full-product check, enumerating both new decimal digits."""
import sys
from collections import defaultdict
K=int(sys.argv[1]);states=[('7','8',-1)];T=10;last=defaultdict(int);w=1
while states:
 nxt=[]
 for A,B,j in states:
  if int(A)*int(B)*3+2==2*T*T and A==B[::-1]:raise RuntimeError((A,B))
  if j>=0:last[j]=w
  if j<0 and w%6==0 and w//6>K:continue
  for a in '0123456789':
   x=A+a;rx=int(x[::-1]);xx=int(x)
   for b in '0123456789':
    y=B+b;yy=int(y)
    if not (3*xx*yy<200*T*T<=3*(xx+1)*(yy+1)+2):continue
    if (3*rx*int(y[::-1])+2)%(10*T):continue
    h=j
    if h<0 and (w+1)%6==0 and (x[-6:] not in ('000000','777000') or y[-6:] not in ('000000','858000')):
     h=(w+1)//6-1
     if h>K: continue
    nxt.append((x,y,h))
 states=nxt;T*=10;w+=1
print('first defect through',K,'empty at',w,'last widths',sorted(last.items()))
