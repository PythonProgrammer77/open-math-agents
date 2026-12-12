"""Rule 137, first octant, with exact axis reflection and alternation at infinity."""
from pathlib import Path
import sys
from time import monotonic
d=Path(__file__).resolve().parent
n=int(sys.argv[1])
assert n>=8 and n&(n-1)==0
allbits=(1<<n)-1
row=[1]+[0]*(n-1)
start=monotonic()
with (d/f'diagram-{n}.bits').open('wb') as out:
 for t in range(n):
  out.write(b''.join(x.to_bytes(n//8,'little') for x in row))
  far=allbits if t%2 else 0
  top=(1<<(n-1)) if t%2 else 0
  nr=[]
  for y,c in enumerate(row):
   w=((c<<1)&allbits)|((c>>1)&1)
   e=(c>>1)|top
   u=row[1] if y==0 else row[y-1]
   v=far if y==n-1 else row[y+1]
   nr.append(((c&(w^e^u^v)) | ~(c|w|e|u|v)) & allbits)
  row=nr
print('Completed',n,'stages in',round(monotonic()-start,2),'seconds')
