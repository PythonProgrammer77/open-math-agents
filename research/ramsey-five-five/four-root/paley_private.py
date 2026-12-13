"""Check the common sizes of every pair of induced triangle-free eight-sets in Paley(17)."""
from collections import Counter
from itertools import combinations


def main():
    residues={x*x%17 for x in range(1,17)}
    graph=[sum(1<<j for j in range(17) if (i-j)%17 in residues) for i in range(17)]
    triangles=[(1<<a)|(1<<b)|(1<<c) for a,b,c in combinations(range(17),3) if graph[a]>>b&1 and graph[b]>>c&1 and graph[c]>>a&1]
    good=[]
    for part in combinations(range(17),8):
        mask=sum(1<<v for v in part)
        if all(t&mask!=t for t in triangles):good.append(mask)
    sizes=Counter((x&y).bit_count() for x in good for y in good)
    independent=Counter((x&y).bit_count() for x in good for y in good if all(not (graph[v]&x&y) for v in range(17) if (x&y)>>v&1))
    print('triangle-free eight-sets',len(good),'open neighborhoods',len(set(graph)&set(good)))
    print('ordered intersections',dict(sorted(sizes.items())),'independent intersections',dict(sorted(independent.items())))
    assert min(n for n in sizes if n>0)>1
if __name__=='__main__':main()
