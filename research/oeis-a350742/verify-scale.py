from pathlib import Path
a=(7,3,23,21,17,9,11,19,13,1)
e=(2,4,1,1,1,2,2,1,1,5)
def inc(k):return 8*k*k+4*k+1
def env(k):return 8*k*k-28*k+41
for j in range(10):assert (1<<e[j])*a[j]-25==a[(j+1)%10]
for d in [1,10,25,50,100,250]:
 t=1<<(5*d+12);k=5*t;u=256*t*t-inc(k);old=u
 assert 0<u<env(k) and (u+inc(k))//((u+inc(k))&-(u+inc(k)))==1
 for r in range(d):
  new=(u<<e[r%10])-inc(k-r-1)
  assert new%2 and 0<new<env(k-r-1)
  s=new+inc(k-r-1);assert s//(s&-s)==u
  u=new
 print('depth',d,'scale exponent',5*d+12,'starting pair',k.bit_length(),'bits; ending at 1; all inequalities certified')
