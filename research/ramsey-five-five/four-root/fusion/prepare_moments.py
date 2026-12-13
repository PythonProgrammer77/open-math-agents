from pathlib import Path
import gzip
import shutil
import subprocess
import os
HERE=Path(__file__).resolve().parent
CATALOGS=Path(os.environ.get("RAMSEY_CATALOG",HERE/"../../../ramsey-degree-ledger"))
PARENT=Path(os.environ.get("RAMSEY_FOUR_ROOT",HERE/"../../../../coord/ramsey-structure/four-root"))
def process(mode,n,filename,out,log):
    with (gzip.open if filename.suffix=='.gz' else open)(filename,'rb') as source:
        with subprocess.Popen([str(HERE/'moment_catalog'),mode,str(n)],stdin=subprocess.PIPE,stdout=out,stderr=log) as solver:
            shutil.copyfileobj(source,solver.stdin);solver.stdin.close()
            assert solver.wait()==0
with (HERE/'moment-counts.log').open('w') as log:
    with (HERE/'moment-faces.tsv').open('w') as faces:
        for n in range(6,18):
            if n<=8:
                path=PARENT/'small'/f'graph{n}.g6';mode='small'
            else:
                name=f'r44_{n}.g6'+('.gz' if 10<=n<=12 else '')
                path=HERE/name if (HERE/name).exists() else CATALOGS/name
                mode='face'
            process(mode,n,path,faces,log)
    with (HERE/'moment-links.tsv').open('w') as links:
        links.write('2 0 0 2\n2 1 2 0\n');links.flush()
        for n in range(3,14):process('link',n,CATALOGS/f'r35_{n}.g6',links,log)
