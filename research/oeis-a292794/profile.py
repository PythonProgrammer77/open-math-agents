from math import gcd,lcm,isqrt
N=185;F=[0,1]
while len(F)<=N:F.append(F[-1]+F[-2])
entries=[];L=1
for n in range(1,N+1):
 L=lcm(L,F[n])
 if n in (20,40,80,120,185):entries.append((n,L))
while F[-1]<=L:F.append(F[-1]+F[-2])
T=len(F)-2;pr=[True]*(T+1);pr[0]=pr[1]=False
for a in range(2,isqrt(T)+1):
 if pr[a]:
  for m in range(a*a,T+1,a):pr[m]=False
for n,L in entries:
 counts=[0]*33;last=None;Dlist=(2,3,4,5,6,7,8,9,10,11,12,13,17,19,23,29,31)
 for r in range(n+1,T+1):
  if F[r]>L:break
  j=1 if pr[r] else 2 if r%2==0 and pr[r//2] and n<r//2 else 0
  if not j:continue
  counts[0]+=1;u=(L-F[r-1])//F[r];P=1-2*u;Q=u*u-u-1
  if gcd(L,Q)>1:continue
  counts[1]+=1
  a,b=0,1
  for k in range(2,32):
   a,b=b,(P*b-Q*a)%L
   if gcd(L,b)!=gcd(L,F[k*j]):break
   counts[k]+=1
   if k>=4:last=(r,k)
 print('n',n,'[raw, norm, then orbit gcd through each index]',counts[:16],
       'through 31',counts[31],'example passing at least 4',last,flush=True)
