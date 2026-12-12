from pathlib import Path
import array
p=Path(__file__).resolve().parent;N=90
data=array.array('i');data.frombytes((p/'square600.bin').read_bytes())
a=[[0]*N for _ in range(N)]
for n in range(1,N):
 for k in range(1,N):
  excluded={a[i][k]+a[n][j]-a[i][j] for i in range(n) for j in range(k)}
  x=0
  while x in excluded:x+=1
  assert x==data[n*601+k],(n,k,x,data[n*601+k])
  a[n][k]=x
print('Explicit enumeration of every excluded candidate agrees on the 90 by 90 square.')
