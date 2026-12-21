"""Store certificate roots and exact replay sizes for all 63,738 projected exclusions."""
from pathlib import Path
from struct import unpack_from
import sys
def main(d,out):
    with out.open('w') as f:
        for i in range(63739):
            p=d/'support0-cert'/f'{i}.tree'
            if i==63426:
                assert not p.exists();print(i,0,0,file=f);continue
            raw=p.read_bytes();k=unpack_from('<H',raw)[0]
            roots=unpack_from('<'+'H'*k,raw,2);nodes=len(raw)//2-k-1
            assert nodes>0 and len(raw)%2==0
            print(i,k,*roots,nodes,file=f)
if __name__=='__main__':main(Path(sys.argv[1]),Path(sys.argv[2]))
