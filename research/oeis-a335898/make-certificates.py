from pathlib import Path
import json
from functools import lru_cache
from pulses import R
d=Path(__file__).resolve().parent
rows={u['h']:u['window'] for u in map(json.loads,(d/'lock105.jsonl').read_text().splitlines())}
@lru_cache(maxsize=None)
def fast(h,s):
 if h==2:return int(s%3!=0)
 V=2**h
 q,r=divmod(s,V)
 src=lambda j:fast(h-1,1+j)
 phase=0 if q==0 or not src(q-1) else V if q==1 or not src(q-2) else 2*V
 if src(q):return int((phase+r)%3!=0)
 if r==0:return int(phase%3!=0)
 if r==1:return int(phase%3==1)
 return 0
for h,w in rows.items():
 n=int(w['start'])-2;v=2**h;V=2*v
 assert R(h+1)<=n and n+5<V*(R(h)+R(h-1)+1) and n+5<(V+2)*(R(h)+1)
 for j in range(4):
  for b in (0,1):
   s=(n+j+2)//(V+b)-R(h)
   assert 0<=s<=R(h-1) and fast(h,s)==1
print('Independent integer replay passed all 103 recurrence windows, heights h=3..105.')
for name,levels in [('SmallWitnesses',[3,4,5,6,7,8,9,10,12]),('LargeWitnesses',[16,24,40,64,100,105])]:
 s='import Fast\nnamespace QuotientWindow\nopen OMA.S_oeis_a335898\nset_option maxRecDepth 15000\nset_option maxHeartbeats 6000000\n'
 for h in levels:
  n=int(rows[h]['start'])-2
  s+=f'\ntheorem rise_h{h} : ∃ n, a n={(2<<h)+1} ∧ a (n+1)={(2<<h)+2} := by\n'
  s+=f'  obtain ⟨j,_,A,B⟩ := certificate {h-2} {n} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n'
  s+=f'  exact ⟨{n}+j+2,A,B⟩\n#print axioms rise_h{h}\n'
 (d/(name+'.lean')).write_text(s+'end QuotientWindow\n')
