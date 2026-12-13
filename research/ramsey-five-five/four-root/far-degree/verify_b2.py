"""Replay the entire two-far receiver test against the archived 66-row frontier."""
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
from hashlib import sha256
import argparse,gzip,json,subprocess
from receiver_sat import formulas,check_witness
P=Path(__file__).resolve().parent

def main():
    arg=argparse.ArgumentParser();arg.add_argument('--checker',required=True,type=Path);arg.add_argument('--frontier',type=Path);a=arg.parse_args()
    keys={tuple(map(int,s.split())) for s in (P/'b2-inputs.tsv').read_text().splitlines()};assert len(keys)==66
    if a.frontier:
        text=a.frontier.read_bytes();assert sha256(text).hexdigest()=='5f56fd15fade523f72b94e842623d28fa13145ce7e16810bfb672b1b8ff35281'
        expected={tuple(map(int,z[:5])) for line in text.decode().splitlines()[1:] for z in [line.split()] if z[-1]=='OPEN' and int(z[0])+int(z[4])==2}
        assert keys==expected
    data=json.loads((P/'b2-models.json').read_text());assert set(data)=={','.join(map(str,n)) for n in keys};counts=Counter()
    for key,rec in data.items():
        n=tuple(map(int,key.split(',')));counts[rec['status']]+=1
        if rec['status']=='SAT':check_witness(n,rec['witness']);continue
        assert rec['status']=='UNSAT' and n==(0,14,24,3,2)
        with TemporaryDirectory() as tmp:
            cnf=Path(tmp)/'input.cnf';proof=Path(tmp)/'proof.drat'
            f,*_=formulas(n);f.save(cnf);assert sha256(cnf.read_bytes()).hexdigest()==rec['cnf_sha256']
            blob=(P/'b2-exclusion.drat.gz').read_bytes();assert sha256(blob).hexdigest()=='dee2baa12d615f7259fcf9ba3c5a13aa507d74cc214a325fca26dee39201ede0'
            proof.write_bytes(gzip.decompress(blob))
            run=subprocess.run([a.checker.resolve(),cnf,proof],capture_output=True,text=True)
            assert 's VERIFIED' in run.stdout
            print('Excluded',n,'with',f.nvars,'variables and',len(f.clauses),'clauses.')
    assert counts=={'SAT':65,'UNSAT':1};print('65 exceptional-core witnesses checked; one DRAT refutation replayed.')
if __name__=='__main__':main()
