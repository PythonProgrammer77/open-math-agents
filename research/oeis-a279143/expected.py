from pathlib import Path
import sys
d=Path(__file__).resolve().parent
n=int(sys.argv[1])
seq=[int(l.split()[1]) for l in (d/'bfile').read_text().splitlines() if l and not l.startswith('#')]
v=seq[:16]
with (d/f'expected-{n}.bin').open('wb') as f:
 for t in range(n+1):
  if t>=16:v.append(-v[t-1]+v[t-3]+v[t-4]+256*(v[t-8]+v[t-9]-v[t-11]-v[t-12]))
  assert 0<=v[t]<1<<(t+1)
  if t<len(seq):assert seq[t]==v[t]
  f.write(v[t].to_bytes(8*(1+t//64),'little'))
