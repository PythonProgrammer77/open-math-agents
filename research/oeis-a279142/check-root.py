import mmap,sys
from pathlib import Path
p=Path(__file__).resolve().parent;N=1024
f=(p/f'diagram-{N}.bits').open('rb');data=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
book={int(x):int(y) for x,y in (a.split() for a in (p/'bfile').read_text().splitlines() if a and not a.startswith('#'))}
vs=[]
for n in range(N):
 start=n*N*(N//8);v=0
 for x in range(n+1):v=10*v+((data[start+x//8]>>(x%8))&1)
 vs.append(v)
 if n in book:assert book[n]==v
 if n>=16:assert v==-10*vs[n-1]+1000*vs[n-3]+10000*vs[n-4]+vs[n-8]+10*vs[n-9]-1000*vs[n-11]-10000*vs[n-12]
 Q={0:1,1:10,3:-1000,4:-10000,8:-1,9:-10,11:1000,12:10000}
 P={0:1,1:10,2:101,3:10,4:101,5:10,6:101,7:10,8:100100,9:11100000,12:100000,13:11100000,14:-100000000000,15:-11100000000000}
 assert sum(a*vs[n-i] for i,a in Q.items() if i<=n)==P.get(n,0)
print('actual decimal axis matches all',len(book),'OEIS b-file terms and both the recurrence and coefficient-product through stage',N-1)
