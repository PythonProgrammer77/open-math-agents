"""Recompute the certified heavy-star and class-pair frontiers using Python's standard library."""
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
        run('own_codegrees.py',[ROOT/'own-codegree-proofs.json','--verify','--output',t/'own.json'],t/'own.json','own-codegrees.json')
        run('reciprocal_books.py',[t/'s.tsv',t/'j.tsv',ROOT/'detail-certificates.json','--verify','--output',t/'book.tsv'],t/'book.tsv','detail-populations.tsv')
        run('intersect_frontiers.py',[t/'i.tsv',t/'book.tsv','--output',t/'intersect.tsv'],t/'intersect.tsv','intersection.tsv')
        for script,args,expected in [('two_class_flags.py',[ROOT/'two-class-integers.json','--verify'],'two-class-verified.txt'),('check_triangle_flags.py',[],'typed-identities.txt')]:
            checked=subprocess.check_output([sys.executable,'-B',str(ROOT/script),*map(str,args)])
            assert checked==(ROOT/expected).read_bytes()
            print(checked.decode(),end='',flush=True)
    print('All archived histograms and certificate ledgers matched.')
if __name__=='__main__':main()
