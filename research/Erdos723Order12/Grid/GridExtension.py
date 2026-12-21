"""Enumerate direction resolutions, then test all 100 labeled interior cells."""
from collections import Counter
from itertools import combinations
from Boundary import model,pencils


def resolutions(classes,n):
    masks=[sum(1<<j for j in group) for group in classes]
    through=[[i for i,m in enumerate(masks) if m>>j&1] for j in range(n)]
    def dfs(left,selected):
        if not left:
            yield tuple(selected)
            return
        viable=([j for j in options if left&masks[j]==masks[j]]
                for k,options in enumerate(through) if left>>k&1)
        for j in min(viable,key=len):
            yield from dfs(left^masks[j],selected+[j])
    return dfs((1<<n)-1,[])


def audit(cells,traces,verbose=True):
    classes=list(pencils(cells,traces))
    covers=list(resolutions(classes,132))
    local={pt:list(pencils(cells,traces,pt)) for pt in ((r,c) for r in range(2,12) for c in range(2,12))}
    classstats=Counter()
    for cover in covers:
        color={j:k for k,g in enumerate(cover) for j in classes[g]}
        empty=sum(all(len({color[j] for j in p})!=11 for p in opts) for opts in local.values())
        classstats[empty]+=1
    if verbose:
        print('pencil count',len(classes),'resolutions',len(covers),'cell pencil counts',sorted(Counter(map(len,local.values())).items()))
        print('unfillable cells per resolution',sorted(classstats.items()))
    return len(classes),len(covers),classstats


if __name__=='__main__':
    import sys
    for name in sys.argv[1:]:
        audit(*model(name))
