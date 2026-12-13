"""Reconstruct and verify the direct crossing-edge refutations and two witnesses."""
from hashlib import sha256
from pathlib import Path
import argparse,json,subprocess
from cap_orbits import graph_formula, audit_witness, maxima

p=argparse.ArgumentParser();p.add_argument('proofs',type=Path);p.add_argument('checker',type=Path);a=p.parse_args()
rows=json.loads((a.proofs/'results.json').read_text())
assert maxima()=={(tuple(r['s']),tuple(r['cap'])):r['orbit'] for r in rows}
counts=[0,0]
for i,r in enumerate(rows,1):
    s=tuple(r['s']);c=tuple(r['cap']);raw,_,_=graph_formula(s,c);stem=a.proofs/f'{i:02}'
    cnf=stem.with_suffix('.cnf');assert cnf.read_bytes()==raw and sha256(raw).hexdigest()==r['cnf']
    if r['status']=='SAT':
        audit_witness(s,c,[[tuple(v) for v in e] for e in r['red_edges']]);counts[1]+=1
        continue
    proof=stem.with_suffix('.drat');assert sha256(proof.read_bytes()).hexdigest()==r['proof']
    check=subprocess.run([str(a.checker.resolve()),str(cnf),str(proof)],capture_output=True)
    assert b's VERIFIED' in check.stdout and (check.returncode==0 or check.returncode==1 and b'c trivial UNSAT' in check.stdout)
    counts[0]+=1
assert counts==[26,2]
print('all 28 direct-edge CNFs reconstructed;',counts[0],'external DRAT refutations;',counts[1],'separately checked graphs')
