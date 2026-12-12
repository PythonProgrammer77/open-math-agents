"""Independent rational replay on every population marked impossible by the C++ filter."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
from aggregate import spec, EDGES, ROOTS

HERE=Path(__file__).resolve().parent
def replay(d,t,c):
    x,limits,model=spec([d]*4,t,c,d)
    bands={k:[0,hi] for k,hi in limits.items() if k.startswith("e_")}
    constraints=[]
    for label,cs,lower,upper in model:
        if label.startswith(("link-choice-","block-","unavoidable-score")):continue
        assert all(k.startswith("e_") and a.denominator==1 and a>0 for k,a in cs.items())
        constraints.append((label,[(k,int(a)) for k,a in cs.items()],int(lower),int(upper)))
    linkrows=[tuple(map(int,row.split())) for row in (HERE/"link-blocks.tsv").read_text().splitlines()[1:]]
    groups=[]
    for ix,(a,b) in enumerate(EDGES):
        u,v=[i for i in ROOTS if i not in (a,b)]
        P=(1<<a)|(1<<b);X=15^(1<<v);Y=15^(1<<u)
        names=[f"e_{min(i,j)}_{max(i,j)}" for i,j in [(P,P),(P,X),(P,Y),(X,Y)]]
        for name in names:bands.setdefault(name,[0,0])
        cases=[(r[4:],Fraction(2*c[ix]-19,r[3])) for r in linkrows if r[:3]==(c[ix],t[v],t[u])]
        assert cases
        groups.append((names,cases))
    cutoff=Fraction(129,2881)
    for roundno in range(250):
        changed=False
        for label,terms,lo,hi in reversed(constraints):
            vmin=sum(m*bands[k][0] for k,m in terms);vmax=sum(m*bands[k][1] for k,m in terms)
            if vmin>hi or vmax<lo:return f"round{roundno} {label} allowed[{lo},{hi}] implied[{vmin},{vmax}]"
            for k,m in terms:
                oldlo,oldhi=bands[k]
                l=max(oldlo,-((vmax-m*oldhi-lo)//m))
                h=min(oldhi,(hi-vmin+m*oldlo)//m)
                if l>h:return f"round{roundno} {label} {k} [{l},{h}]"
                changed|=[l,h]!=bands[k];bands[k]=[l,h]
        maxima=[]
        for ix,(keys,cs) in enumerate(groups):
            keep=[(r,w) for r,w in cs if all(bands[k][0]<=a<=bands[k][1] for a,k in zip(r,keys))]
            if not keep:return f"round{roundno} no marked link {ix}"
            changed|=len(keep)<len(cs);groups[ix]=(keys,keep);maxima.append(max(w for r,w in keep))
        cap=sum(maxima)
        if cap<cutoff:return f"round{roundno} attainable score at most {cap}, required {cutoff}"
        for ix,(keys,cs) in enumerate(groups):
            keep=[(r,w) for r,w in cs if cap-maxima[ix]+w>=cutoff]
            changed|=len(keep)<len(cs);groups[ix]=(keys,keep)
            for j,k in enumerate(keys):
                lo,hi=min(r[j] for r,_ in keep),max(r[j] for r,_ in keep)
                updated=[max(bands[k][0],lo),min(bands[k][1],hi)]
                changed|=updated!=bands[k];bands[k]=updated
        if not changed:return None
    raise RuntimeError("propagation did not stabilize")

def main():
    lines=(HERE/"propagation.tsv").read_text().splitlines()[1:]
    checked=Counter()
    for line in lines:
        a=list(map(int,line.split()));d=a[0];t=a[1:5];c=a[5:11];status=a[11]
        if status>=0:continue
        reason=replay(d,t,c)
        assert reason is not None,(d,t,c)
        checked[d]+=1;print(*a[:-1],reason)
    print("independently refuted",sorted(checked.items()))
if __name__=="__main__":main()
