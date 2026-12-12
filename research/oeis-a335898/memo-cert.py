from pathlib import Path
from functools import lru_cache
import json,sys
from pulses import R
d=Path(__file__).resolve().parent
h=int(sys.argv[1]);V=2<<h
res=[json.loads(x) for x in (d/'lock105.jsonl').read_text().splitlines()]
n=int(res[h-3]['window']['start'])-2
a=['import Node','namespace QuotientWindow','open OMA.S_oeis_a335898','set_option maxRecDepth 10000','set_option maxHeartbeats 2000000']
b=lambda z:str(bool(z)).lower()
cnt=0
@lru_cache(None)
def proof(h,s):
 global cnt
 i=h-2
 if i==0:val=s%3!=0;pr='by decide +kernel'
 else:
  v=1<<h;q,r=divmod(s,v)
  A,B,C=(proof(h-1,1+max(0,q-z)) for z in (0,1,2))
  phase=0 if q==0 or not B[1] else v if q==1 or not C[1] else 2*v
  val=(phase+r)%3!=0 if A[1] else phase%3!=0 if r==0 else phase%3==1 if r==1 else False
  pr=f'by\n  exact (checked_node {i-1} {s} {q} {r} {v} {b(A[1])} {b(B[1])} {b(C[1])} (by decide +kernel) (by decide +kernel) (by decide +kernel) {A[0]} {B[0]} {C[0]}).trans (by decide +kernel)'
 cnt+=1;name=f'w{h}_{cnt}';a.append(f'private theorem {name} : fast {i} {s}={b(val)} := {pr}')
 return name,val
sources=[proof(h,(n+j+2)//(V+bit)-R(h)) for j in range(4) for bit in range(2)]
assert all(x[1] for x in sources)
a.append(f'theorem certified_h{h} : ∃ m, a m={V+1} ∧ a (m+1)={V+2} := by\n  have G : ∀ j : Fin 4, ∀ b : Bool, let x := ({n}+j.val+2)/(2*v {h-2}+b.toNat)\n            right {h-2} ≤ x ∧ x ≤ right {h-2}+width {h-2} ∧ fast {h-2} (x-right {h-2})=true := by\n    intro j b\n    fin_cases j <;> cases b')
for name,_ in sources:a.append(f'    · exact ⟨by decide +kernel,by decide +kernel,{name}⟩')
a.append(f'  obtain ⟨j,_,A,B⟩:=certificate {h-2} {n} (by decide +kernel) (by decide +kernel) (by decide +kernel) G\n  exact ⟨{n}+j+2,A,B⟩\n#print axioms certified_h{h}\nend QuotientWindow')
(d/f'Memo{h}.lean').write_text('\n'.join(a)+'\n')
print(h,cnt,'DAG nodes')
