"""Reconstruct the initial exterior-pencil mask independently from the published signed-profile certificate."""
from Exterior30 import *
from ZeroPencils import data
def main(d):
    o,keys,b,cols,ts=data()
    cert={tuple(k):z for k,z in json.loads((HERE/'zero-pencil-certificate.json').read_text())}
    w=[cert.get(k,0) for k in keys]
    assert sum(a*c for a,c in zip(w,b))==0
    cost=[sum(w[j]*x for j,x in c.items()) for c in cols];assert min(cost)>=0
    good={tuple(sorted(t)) for t,v in zip(ts,cost) if v==0}
    labels=[j for j,c in enumerate(o['multiplicities']) for _ in range(c)]
    ix={tuple(k):j for j,k in enumerate(o['patterns'])}
    B=list(map(int,(d/'exception0.txt').read_text().split()))[5:]
    B=[frozenset(i for i in range(30) if x>>i&1) for x in B];geometry(B)
    tag=[ix[tuple(sorted(labels[i] for i in row))] for row in B]
    arr=sorted(partitions(B))
    alive=bytes(int(tuple(sorted(tag[i] for i in row)) in good) for row in arr)
    print('ordinary exterior pencils',len(arr),'after type certificate',sum(alive),flush=True)
    (d/'zero-initial.bin').write_bytes(alive)
if __name__=='__main__':main(Path(sys.argv[1]))
