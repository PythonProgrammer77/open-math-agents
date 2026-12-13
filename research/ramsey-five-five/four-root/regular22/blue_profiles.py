from independent13 import *
from itertools import combinations_with_replacement
def profile(g,sigma,threshold):
  A=range(3,20)
  f,e=build(20,3,g,False)
  for v in A:
   f.add(*(e[q,v] for q in range(3)))
   f.bounds([e[v,w] for w in range(20) if w!=v],0,12)
  for q in range(3):
   j,k=[i for i in range(3) if i!=q]
   singleton=[f.both(e[q,v],f.both(-e[j,v],-e[k,v])) for v in A]
   f.bounds(singleton,sigma[q],sigma[q])
  free=[e[i,j] for i,j in combinations(A,2) if j>=16]
  f.bounds(free,threshold-65,100-65)
  return f,e
def go():
 a=argparse.ArgumentParser();a.add_argument('--catalog',type=Path,required=True);a.add_argument('--solver',type=Path,required=True);a.add_argument('--seconds',type=int,default=5);a.add_argument('--threshold',type=int,default=87);a.add_argument('--skip',action='store_true');a.add_argument('--survivors',action='store_true');x=a.parse_args()
 g=decode((x.catalog/'r35_13.g6').read_bytes().splitlines()[0]);A=range(3,20)
 for sigma in combinations_with_replacement(range(3),3):
  if sigma==(2,2,2) or x.survivors and sigma not in ((0,2,2),(1,1,2)):continue
  tag='bprof-'+''.join(map(str,sigma))+f'-{x.threshold}';path=Path(tag+'.cnf');prf=Path(tag+'.drat');sat=Path(tag+'.json')
  if x.skip and (sat.exists() or Path(tag+'.drat.gz').exists()):continue
  f,e=profile(g,sigma,x.threshold)
  f.save(path);r=subprocess.run([str(x.solver.resolve()),'-q','-t',str(x.seconds),str(path),str(prf)],capture_output=True);st={0:'TIME',10:'SAT',20:'UNSAT'}[r.returncode]
  if r.returncode==10:
   pos={int(w) for ln in r.stdout.splitlines() if ln.startswith(b'v ') for w in ln.split()[1:] if int(w)>0}
   edges=[(i,j) for i,j in combinations(range(20),2) if (abs(e[i,j]) in pos)==(e[i,j]>0)]
   assert x.threshold<=len(edges)<=100
   masks=[sum(1<<i for i in range(3) if (i,v) in edges) for v in A]
   assert all(masks) and tuple(masks.count(1<<i) for i in range(3))==sigma
   sat.write_text(json.dumps(edges)+'\n');st+=' '+str(len(edges))
  if r.returncode==20:Path(tag+'.drat.gz').write_bytes(gzip.compress(prf.read_bytes(),mtime=0))
  prf.unlink(missing_ok=True);path.unlink(missing_ok=True)
  print(sigma,x.threshold,st,flush=True)
if __name__=='__main__':go()
