"""Produce elementary truth-table implications. Lean checks all of them with decide."""
from pathlib import Path
import itertools,json,re,collections,sys
d=Path(__file__).resolve().parent
src=(d/'phase-native-draft.txt').read_text()
data=json.loads((d/'certificates.json').read_text());out=['import Moving','namespace Rule137'];nsteps=0
def name(t,x,j):return f'v{t+3}{abs(x)}_{j+6}'
def fold(op,args):
 r=args[0]
 for a in args[1:]:r=f'({r} {op} {a})'
 return r
for parity in [0,1]:
 rec=data[str(parity)];atoms=rec['atoms']
 header=src.split('theorem axis_guard_'+str(parity))[1].split(' := by')[0]
 out.append('theorem axis_guard_'+str(parity)+header+' := by')
 out.append('  by_contra h')
 g=fold('||',rec['gs'])
 out+=[f'  have ng : {g} = false := Bool.eq_false_of_not_eq_true h','  simp only [Bool.or_eq_false_iff] at ng','  obtain ⟨⟨⟨⟨g0,g1⟩,g2⟩,g3⟩,g4⟩ := ng']
 cons=[]
 def add(lab,exp,ids,fn):
  ids=list(dict.fromkeys(ids));sat=[dict(zip(ids,vals)) for vals in itertools.product([False,True],repeat=len(ids)) if fn(dict(zip(ids,vals)))]
  cons.append((lab,exp,ids,sat))
 for i,key in enumerate(rec['core']):
  exp=re.search(r'\(h'+str(i)+r' : (.*)\)',header)[1];ids=re.findall(r'v\d+_\d+',exp)
  if key[0]=='d':
   a,b=ids
   add('h'+str(i),exp,ids,lambda v:a and (not v[a] or v[b]))
  else:
   a,c,e,w,n,b=ids
   add('h'+str(i),exp,ids,lambda v:v[a]==((v[e]^v[w]^v[n]^v[b]) if v[c] else not(v[e] or v[w] or v[n] or v[b])))
 for i,gs in enumerate(rec['gs']):
  ids=re.findall(r'v\d+_\d+',gs);even='true ' in gs
  add('g'+str(i),gs+' = false',ids,lambda v: v[ids[0]] if even else not any(v.values()))
 base=cons.copy()
 dd=json.loads((d/f'cores-p{parity}.json').read_text());leaves=[]
 for t,j,b in dd['forced']:
  a=name(t,0,j);leaves.append((a if b else '!'+a,[a],lambda v,a=a,b=b:v[a]==bool(b)))
 for core in dd['cores']:
  ids=[name(t,0,j) for t,j,b in core];vs=[b for t,j,b in core]
  expr='!'+fold('&&',[a if b else '!'+a for a,b in zip(ids,vs)])
  leaves.append((expr,ids,lambda v,ids=ids,vs=vs:not all(v[a]==bool(b) for a,b in zip(ids,vs))))
 def ded(c,known,concl):
  lab,exp,ids,_=c
  kv=[(a,b,k) for a,(b,k) in known.items() if a in ids]
  clauses=[exp]+[f'{a} = {str(b).lower()}' for a,b,k in kv]+[concl]
  return '(by decide : ∀ ('+' '.join(ids)+' : Bool), '+' → '.join('('+t+')' for t in clauses)+') '+' '.join(ids+[lab]+[k for a,b,k in kv])
 def refute(known,indent):
  global nsteps
  while True:
   best=None;score=collections.Counter()
   for c in cons:
    _,_,ids,sat=c
    live=[vals for vals in sat if all(vals[a]==known[a][0] for a in ids if a in known)]
    if not live:
     out.append(indent+'exact '+ded(c,known,'False'));nsteps+=1;return
    for a in ids:
     if a in known:continue
     opts={v[a] for v in live}
     if len(opts)==1:
      val=next(iter(opts));best=(c,a,val);break
     score[a]+=1/len(live)
    if best:break
   if best:
    c,a,val=best;k=f'k{nsteps}';nsteps+=1;goal=f'{a} = {str(val).lower()}'
    out.append(indent+f'have {k} : {goal} := '+ded(c,known,goal));known[a]=(val,k);continue
   a=max(score,key=score.get);k=f'b{nsteps}';nsteps+=1
   out.append(indent+f'by_cases {k} : {a} = true')
   out.append(indent+'·');refute(known|{a:(True,k)},indent+'  ')
   out.append(indent+f'· have {k}f : {a} = false := Bool.eq_false_of_not_eq_true {k}');refute(known|{a:(False,k+'f')},indent+'  ');return
 for i,(ex,ids,fn) in enumerate(leaves):
  out.append(f'  have leaf{i} : ({ex}) = true := by')
  out+=['    by_contra hh',f'    have wrong : ({ex}) = false := Bool.eq_false_of_not_eq_true hh']
  cons=base.copy();add('wrong','('+ex+') = false',ids,lambda v:not fn(v))
  refute({},'    ')
 out.append('  rw ['+', '.join(f'leaf{i}' for i in range(len(leaves)))+'] at window')
 out.append('  contradiction')
out+=['#print axioms axis_guard_0','#print axioms axis_guard_1','end Rule137']
(d/'Phase.lean').write_text('\n'.join(out)+'\n');print('kernel steps',nsteps,'bytes',(d/'Phase.lean').stat().st_size)
