"""Recompute all 445-to-319 frontier stages using Python's standard library."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,subprocess,sys
ROOT=Path(__file__).resolve().parent

def run(script,args,recovered,recorded):
    completed=subprocess.run([sys.executable,'-B',str(ROOT/script),*map(str,args)],check=True,capture_output=True,text=True)
    print(completed.stdout,end='',flush=True)
    assert recovered.read_bytes()==(ROOT/recorded).read_bytes(),recorded

def main():
    p=argparse.ArgumentParser();p.add_argument('frontier',type=Path);a=p.parse_args()
    with TemporaryDirectory() as tmp:
        t=Path(tmp)
        run('check_residues.py',[a.frontier,'--output',t/'r.tsv'],t/'r.tsv','residues.tsv')
        run('star_budget.py',[a.frontier,ROOT/'star-certificates.json','--verify','--output',t/'s.tsv'],t/'s.tsv','star-populations.tsv')
        run('joint_stars.py',[t/'s.tsv',ROOT/'joint-certificates.json','--verify','--output',t/'j.tsv'],t/'j.tsv','joint-populations.tsv')
        run('check_integer_frontier.py',[t/'s.tsv',t/'j.tsv','--output',t/'i.tsv'],t/'i.tsv','integer-frontier.tsv')
    print('All archived histograms and certificate ledgers matched.')
if __name__=='__main__':main()
