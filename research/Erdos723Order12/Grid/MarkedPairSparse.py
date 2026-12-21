"""Count the nine discriminant cosets coming from up to three signed lines at two given points."""
from collections import Counter
from itertools import product
from math import factorial,prod


def falling(n,k):
    v=1
    for i in range(k):v*=max(0,n-i)
    return v


def placements(counts,tags):
    needed=Counter(tags)
    return prod(falling(n,needed[i]) for i,n in enumerate(counts))


def marked_words():
    # Tags 0,1,2,3 denote lines on neither point, O only, P only, or both.
    populations=(132,12,12,1)
    pencils=((1,(0,12,0,1)),(1,(0,0,12,1)),(11,(12,0,0,1)),(144,(11,1,1,0)))
    result=Counter()
    for k in range(4):
        raw=Counter()
        for tags in product(range(4),repeat=k):
            total=placements(populations,tags)
            concur=sum(m*placements(t,tags) for m,t in pencils) if k==3 else 0
            for e in product((-1,1),repeat=k):
                s=sum(e)%3;o=sum(v for t,v in zip(tags,e) if t&1)%3;p=sum(v for t,v in zip(tags,e) if t&2)%3
                residual=int((o+p-s)%3!=0)-int(o!=0)-int(p!=0)
                if k==3:
                    pair=sum(e[i]==e[j] for i in range(3) for j in range(i));options=[(total-concur,33+pair),(concur,36+int(s!=0))]
                else:options=[(total,(0,13,24+int(s!=0))[k])]
                for amount,wt in options:
                    j=wt+residual
                    if not amount:continue
                    assert j%3==2*(o-s)*(p-s)%3
                    raw[s,o,p,wt]+=amount
        for t,n in raw.items():
            q,r=divmod(n,factorial(k));assert not r;result[t]+=q
    return result


def census():
    result=Counter()
    for (s,o,p,wt),n in marked_words().items():
        j=wt-int(o!=0)-int(p!=0)+int((o+p-s)%3!=0)
        result[(o-s)%3,(p-s)%3,j]+=n
    return result


if __name__=='__main__':
    r=census();print('sparse words in common dual of weight at most 38',sorted((j,sum(v for (a,b,k),v in r.items() if j==k)) for j in {j for a,b,j in r if j<=38}));print('sparse at 38:',sum(v for (a,b,k),v in r.items() if k==38))
