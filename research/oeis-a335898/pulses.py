from functools import lru_cache
from pathlib import Path
import random,sys
D=Path(__file__).resolve().parent
@lru_cache(None)
def R(h):return 2 if h==0 else (1<<h)*(R(h-1)+1)
base=[0,1,1]
for n in range(3,20000):base.append(base[(n-1)//base[n-1]]+base[(n-2)//base[n-2]])
@lru_cache(maxsize=100000)
def high(h,s):
 if s<=0:return 0
 if h<=2:
  return int(base[R(h)+s]==(1<<h)+1)
 if s>R(h-1):raise ValueError((h,s,R(h-1)))
 return pulse(h,s-1)+pulse(h,s-2)
@lru_cache(maxsize=100000)
def pulse(h,s):
 if s<0:return 0
 v=1<<h;i=s//v+1
 if not high(h-1,i):return 0
 j=i
 while j>1 and high(h-1,j-1):j-=1
 assert i-j<=1
 return int((s-(j-1)*v)%3==0)
for h in range(1,6):
 for s in range(min(len(base)-R(h),R(h-1)+1)):
  assert base[R(h)+s]==(1<<h)+high(h,s)
def test(h,s):
 v=1<<h;r=R(h)+s;V=2*v;q=r+r//V
 if not (1<=s and q<=R(h)+R(h-1)):return None
 width=V-r%V
 if high(h,s) and high(h,q-R(h)) and width>=8:
  return (r,q,width)
def sample(h):
 v=1<<h;Rhalf=R(h-1)//2
 # Recursive sources control the digits of late traces. Test the first corridor and then distributed points.
 points=list(range(1,min(384,Rhalf)+1))
 rng=random.Random(h+971)
 if Rhalf>384:points.extend(rng.randrange(1,Rhalf+1) for _ in range(6000))
 for j,s in enumerate(points):
  data=test(h,s)
  if data:return(h,s,j+1,data[2])
 return(h,None,len(points),None)
if __name__=='__main__':
 print('h offset samples simultaneous-width (gate verified by compressed recurrence)')
 for h in range(3,int(sys.argv[1])+1):
  print(*sample(h),flush=True)
