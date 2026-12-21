"""Review exact R3 levels and recheck selected inputs by trial division."""
import sys
from collections import namedtuple
from math import isqrt
from fractions import Fraction

def read(path):
    with open(path) as f:
        Row=namedtuple('Row',next(f).split())
        prev=5
        for line in f:
            d=Row(*map(int,line.split()))
            assert d.n>prev
            prev=d.n
            assert d.M==isqrt(d.n-1)
            assert d.L==d.n.bit_length()-1
            assert d.G==d.L.bit_length()-1
            assert 1<=d.G<=4
            if d.n<=8192:
                assert d.S0==d.A and not any(d[6:])
            else:
                assert d.G>=3
                assert d.C3==sum(d[14:17])
                assert d.S3==d.A+sum(d[18:21])
                assert d.A<=d.S3<=d.A+d.C3
                if d.G==4:
                    assert d.C4==d.C3+d.first3
                    assert d.S4==d.S3+d.fac3
                    assert d.A<=d.S4<=d.A+d.C4
                else:
                    assert d.C4==d.S4==d.first3==d.fac3==0
                assert d.first0+d.first2<=2
            yield d

def budget(d,j):
    return d.M*j//(d.L*d.G)

def levels(d):
    return [0] if d.n<=8192 else range(3,d.G+1)

def score(d,j):
    s=d.S0 if j==0 else d[2*j]
    c=0 if j==0 else d[2*j+1]
    return s,budget(d,j),c

def detail(d,j):
    s,b,c=score(d,j)
    return f"n={d.n} j={j} M={d.M} L={d.L} G={d.G} A={d.A} S={s} budget={b} C={c}"

def report(data,label):
    print(label,"inputs",len(data),"indices",sum(d.M for d in data))
    lower=[d.n for d in data if all(score(d,j)[0]<=budget(d,j) for j in levels(d))]
    upper=[d.n for d in data if any(score(d,j)[2]>budget(d,j) for j in levels(d))]
    print('H1 failures',len(lower),lower[:10],'H2 failures',len(upper),upper[:10])
    for j in (0,3,4):
        rows=[d for d in data if j in levels(d)]
        if not rows:continue
        vals=[score(d,j) for d in rows]
        print("j",j,"inputs",len(rows),"sum A",sum(d.A for d in rows),
              "sum S",sum(s for s,b,c in vals),"sum C",sum(c for s,b,c in vals))
        print("S<=budget",sum(s<=b for s,b,c in vals),"C>budget",sum(c>b for s,b,c in vals))
        def find(name,metric,func=min):
            idx=func(range(len(rows)),key=lambda i:metric(*vals[i]))
            print(name,metric(*vals[idx]),detail(rows[idx],j))
        find("min S-budget",lambda s,b,c:s-b)
        if j==0:continue
        find("min budget-C",lambda s,b,c:b-c)
        find("min S/budget",lambda s,b,c:Fraction(s,b))
        find("max C/budget",lambda s,b,c:Fraction(c,b),max)
        find("max C",lambda s,b,c:c,max)
        equal=[d for d,(s,b,c) in zip(rows,vals) if b==c]
        print("C=budget",len(equal))
        for d in equal[:10]:print(detail(d,j))
    print("h   hits  first-hit  least-prime-factor-hits")
    sums=list(map(sum,zip(*data)))
    for h in range(4):
        print(h,sums[10+h],sums[14+h],sums[18+h])
    assert not lower and not upper

def primes_to(n):
    ok=bytearray([1])*(n+1)
    ok[0]=ok[1]=0
    for i in range(2,isqrt(n)+1):
        if ok[i]:
            ok[i*i::i]=bytes(1+(n-i*i)//i)
    return [p for p in range(n+1) if ok[p]]

def trial(d,primes):
    def phi(n):
        result=n
        for p in primes:
            if p*p>n:break
            if n%p==0:
                result-=result//p
                while n%p==0:n//=p
        return result-result//n if n>1 else result
    def least(n):
        for p in primes:
            if p*p>n:break
            if n%p==0:return p
        return n
    S=[0]*5
    C=[0]*5
    A=0
    hits=[]
    for k in range(1,d.M+1):
        m=d.n-k*k
        v=phi(k*k)*phi(m)-1
        assert 1<=v<d.n**2
        p=least(v)
        A+=v>=2 and p==v
        for j in levels(d):
            defect=False
            for h in range(j):
                t=isqrt(v+h*h)
                if t>=h+2 and t*t==v+h*h:
                    defect=True
                    if j==d.G:hits.append((k,h,t))
                    if h%2==0:assert k==1 or m<=2
                    if h==0:
                        r=t*t+2
                        assert k==1 and m in (r,2*r) and least(r)==r
            C[j]+=defect
            S[j]+=2<=v<p*(p+2*j)
    assert A==d.A
    for j in levels(d):
        assert (S[j],C[j])==(score(d,j)[0],score(d,j)[2])
        print("verified",detail(d,j))
    if hits:print("   (k,h,t)",*hits)

def main():
    families=list(read(sys.argv[1]))
    interval=list(read(sys.argv[2]))
    assert [d.n for d in interval]==list(range(6,250001))
    cross=[d for d in families if d.n<=250000]
    assert all(d==interval[d.n-6] for d in cross)
    print("overlapping rows identical",len(cross))
    report(families,"targeted")
    report(interval,"legacy")
    critical={6,8192,8193,9804,10600,11063,11700,19384,22050,36186,50628,
              65535,65536,65600,76156,77277,88200,119025,121103}
    for d in interval[8193-6:]:
        if any(score(d,j)[0]-budget(d,j)<=1 or score(d,j)[2]==budget(d,j) for j in levels(d)):
            critical.add(d.n)
    primes=primes_to(max(critical))
    print("trial division rows",len(critical))
    for n in sorted(critical):trial(interval[n-6],primes)
if __name__=='__main__':main()
