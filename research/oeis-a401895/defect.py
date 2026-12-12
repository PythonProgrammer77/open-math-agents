from collections import defaultdict
M=10**6
def rev(x):return int(f'{x:06d}'[::-1])
prefix=[(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4),(1,2,0),(1,4,2),(2,72,0),(2,74,2),(3,2,850),(3,4,852),(3,772,0),(3,774,2)]
for e,a,b in prefix:
 p=10**(6-e);rows=[]
 for u in range(a*p,(a+1)*p):
  v=rev(((666666-858*rev(u))*pow(777,-1,M))%M)
  if v//p==b:
   r=666666000-858*u-777*v
   if r>=-666:rows.append((r,u,v))
 rows.sort()
 print((e,a,b),'feasible',len(rows),'first',rows[:4],flush=True)
