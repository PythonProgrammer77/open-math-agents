"""Regenerate complete orbit certificates for selected finite census populations."""
from pathlib import Path
import argparse,os,subprocess,sys

if __name__=='__main__':
    cli=argparse.ArgumentParser();cli.add_argument('regular',type=Path);cli.add_argument('ranks',nargs='+',type=int);cli.add_argument('--catalog',type=Path,default=os.environ.get('RAMSEY_CATALOG'));cli.add_argument('--output',type=Path,required=True);a=cli.parse_args()
    if not a.catalog:cli.error('provide --catalog or set RAMSEY_CATALOG')
    base=Path(__file__).resolve().parent;a.output.mkdir(parents=True,exist_ok=True)
    for rank in a.ranks:
        subprocess.run([sys.executable,str(base/'enumerate_row_cases.py'),str(a.catalog),str(a.regular),str(base/'role-matrices.tsv'),str(rank),str(a.output/f'{rank}.json')],check=True)
