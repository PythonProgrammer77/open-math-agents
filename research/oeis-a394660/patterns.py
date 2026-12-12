import json,math
from pathlib import Path
d=Path(__file__).resolve().parent;j=json.loads((d/'transfer.json').read_text());T=j['ta'];base=(1<<T)-1
ca=j['ca'];indexed=[{pow(2,e,p):((base//((1<<t)-1))<<e) for e in range(t)} for p,t,_,r in ca]
values=[r*3%p for p,t,e,r in ca];invs=[pow(3,-1,p) for p,t,e,r in ca];good=[];best=(0,0);L=j['L']
for b in range(L):
 cov=0
 for k,masks in enumerate(indexed):cov|=masks.get(values[k],0);values[k]=values[k]*invs[k]%ca[k][0]
 if cov==base:good.append(b)
 if b<30:print('b',b,'uncovered exponents /360:',(base^cov).bit_count())
G=set(good);dvs=[t for t in range(1,L+1) if L%t==0]
classes=[]
for t in dvs:
 for b in sorted({g%t for g in G}):
  if any(t%m==0 and b%m==c for m,c in classes):continue
  if all(a in G for a in range(b,L,t)):classes.append((t,b))
print('covered',len(G),'/',L,'classes',classes[:50])
(d/'b-patterns.json').write_text(json.dumps(dict(period=L,covered=len(G),classes=classes)))
