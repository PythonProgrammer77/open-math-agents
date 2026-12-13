"""Reconstruct the independent-high CNF byte for byte.

Run with --proof certificate.drat --checker ./drat-trim to reconstruct the
CNF in a temporary directory and independently verify the DRAT refutation.
Only Python's standard library and the chosen DRAT checker are required.
"""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse, subprocess


CORE = b'Ls`?XGRQR@B`Kc'
CNF_HASH = 'cd8aedc78746517dba22aee674963c520b5a1acb2a2d61c862135d33b45f9910'
PROOF_HASH = '7ca8f468cb7cbce09b8d93766c29546466ba94df08f99d98acbe2ca2f8021b44'
CASES = {
    '22-107':(22,4,107,False,CNF_HASH,PROOF_HASH),
    '22-106':(22,4,106,True,'bd798bf86156dee52326048b0378ed116ca01467fe12fea66654685174ead95c','3350cb4394dc965f802654e86a9cd5ae2c46f8b39240f4db9154e970175d7fb1'),
    '20-96-three':(20,3,96,False,'8957dc0ffb3f66fb0affd9d2ec85c82fd8316d240c6a6d70ca77fd0ffaea5510','113ee7854a8ef47893141f3f71e8514cffe0f56b7784a3db608af3f851395e56'),
    '20-97':(20,4,97,True,'ec880fc323541fbdf8c3205dd6e4954bcba909afa0102b724bc91dac8794fe4f','bd9f7029d0e1967869fb94ad4bc4f0691dfdad53fa68f0acbc5b9b4569fd5f5f'),
    '23-111':(23,4,111,True,'f1a54db5d7dfa7b7f7597a72568b5c97c08e4b6c412af8b208cf0d0aa636e4cc','3cc01107e1dd6d967af4f22965c5d3d61306662901250bfbcff46814e27f2617'),
}


class Formula:
    def __init__(self):
        self.nvars=1
        self.clauses=[(1,)]

    def new(self):
        self.nvars+=1
        return self.nvars

    def threshold(self, variables, bound):
        prev=[1]+[-1]*bound
        for j,v in enumerate(variables,1):
            nxt=[1]
            for level in range(1,min(bound,j)+1):
                a,b=prev[level],prev[level-1]
                x=self.new()
                self.clauses.extend([(-a,x),(-b,-v,x),(-x,a,b),(-x,a,v)])
                nxt.append(x)
            prev=nxt+[-1]*(bound+1-len(nxt))
        return prev

    def exactly(self, variables, degree):
        threshold=self.threshold(variables,degree+1)
        self.clauses.extend([(-1,threshold[degree]),(-1,-threshold[degree+1])])

    def conjunction(self,a,b):
        if -1 in (a,b):return -1
        if a==1:return b
        if b==1:return a
        x=self.new()
        self.clauses.extend([(-x,a),(-x,b),(x,-a,-b)])
        return x

    def lex(self, left, right):
        equal=1
        for a,b in zip(left,right):
            self.clauses.append((-equal,-a,b))
            nxt=self.new()
            self.clauses.extend([(-equal,-a,-b,nxt),(-equal,a,b,nxt)])
            equal=nxt

    def write(self,path):
        with path.open('w') as out:
            print('p cnf',self.nvars,len(self.clauses),file=out)
            for row in self.clauses:print(*row,0,file=out)


def core_graph():
    g=[set() for _ in range(13)]
    for y in range(13):
        for x in range(y):
            p=y*(y-1)//2+x
            if (CORE[1+p//6]-63)&(32>>(p%6)):
                g[x].add(y);g[y].add(x)
    assert all(len(s)==4 for s in g)
    return g


def core_permutations(g, image=()):
    u=len(image)
    if u==13:
        yield image;return
    for v in range(13):
        if v not in image and all((i in g[u])==(j in g[v]) for i,j in enumerate(image)):
            yield from core_permutations(g,image+(v,))


def build(n,h,m,strong):
    cnf=Formula();g=core_graph();V=range(n);C=range(1,14);H=range(14,13+h);L=range(13+h,n)
    deficit=9*(n-h)+13*h-2*m
    edges={}
    for u,v in combinations(V,2):
        if u==0:lit=1 if v in C else -1
        elif u in C and v in C:lit=1 if v-1 in g[u-1] else -1
        elif u in H and v in H:lit=-1
        else:lit=cnf.new()
        edges[u,v]=edges[v,u]=lit
    for size,sign in [(4,-1),(5,1)]:
        for subset in combinations(V,size):
            ls=[sign*edges[u,v] for u,v in combinations(subset,2)]
            if 1 not in ls:cnf.clauses.append(tuple(lit for lit in ls if lit!=-1))
    vertex_slack={};slack=[]
    for v in range(1,n):
        ls=[edges[v,w] for w in V if w!=v]
        cap=13 if v in H else 9
        minimum=max(ls.count(1),10 if v in H else 0)
        short=[cnf.new() for _ in range(min(deficit,cap-minimum))]
        for a,b in zip(short,short[1:]):cnf.clauses.append((a,-b))
        cnf.exactly([lit for lit in ls if abs(lit)!=1]+short,cap-ls.count(1))
        vertex_slack[v]=short;slack.extend(short)
    if slack:cnf.clauses.append((-cnf.threshold(slack,deficit+1)[deficit+1],))
    for group in (H,L):
        for u,v in zip(group,group[1:]):
            cnf.lex([edges[u,w] for w in C],[edges[v,w] for w in C])
    first=[edges[14,w] for w in C]
    for perm in core_permutations(g):
        reordered=[first[i] for i in perm]
        if reordered!=first:cnf.lex(first,reordered)
    if strong:
        for v in H:
            for w in (*C,*L):
                conn=edges[v,w]
                if conn==-1:continue
                common=[cnf.conjunction(edges[v,x],edges[w,x]) for x in V if x not in (v,w)]
                count=common.count(1)
                if count>4:
                    cnf.clauses.append((-conn,));continue
                levels=cnf.threshold([lit for lit in common if abs(lit)!=1],5-count)
                cnf.clauses.append((-conn,-levels[5-count]))
                for short in range(len(vertex_slack[v])+1):
                    required=4-short-count
                    if required>0:
                        escape=vertex_slack[v][short] if short<len(vertex_slack[v]) else -1
                        cnf.clauses.append((-conn,escape,levels[required]))
    return cnf


def main():
    p=argparse.ArgumentParser();p.add_argument('--cnf',type=Path)
    p.add_argument('--case',choices=CASES,default='22-107')
    p.add_argument('--proof',type=Path);p.add_argument('--checker',type=Path)
    a=p.parse_args()
    with TemporaryDirectory() as temp:
        path=a.cnf or Path(temp)/'root22.cnf'
        n,h,m,strong,cnf_hash,proof_hash=CASES[a.case]
        formula=build(n,h,m,strong);formula.write(path)
        assert sha256(path.read_bytes()).hexdigest()==cnf_hash
        print('CNF',formula.nvars,'variables',len(formula.clauses),'clauses',cnf_hash,flush=True)
        if a.proof:
            assert a.checker and sha256(a.proof.read_bytes()).hexdigest()==proof_hash
            check=subprocess.run([str(a.checker.resolve()),str(path),str(a.proof)],capture_output=True)
            assert check.returncode==0 and b's VERIFIED' in check.stdout
            print('DRAT verified',proof_hash)


if __name__=='__main__':main()
