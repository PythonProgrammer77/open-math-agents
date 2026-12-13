"""Verify the eight-vertex input to the saturated triangle crossing inequality."""
from itertools import combinations
from collections import Counter


def main():
    edges=lambda x,y: (x-y)%13 in (1,5,8,12)
    shore=[x for x in range(1,13) if not edges(0,x)]
    pairs=lambda S:combinations(S,2)
    valid=lambda S:not any(all(not edges(i,j) for i,j in pairs(q)) for q in combinations(S,3))
    assert len(shore)==8 and sum(edges(x,y) for x,y in pairs(shore))==10
    assert not any(all(edges(x,y) for x,y in pairs(q)) for q in combinations(shore,3))
    options={k:[set(t) for t in combinations(shore,k) if valid(t)] for k in range(9)}
    assert [len(options[k]) for k in range(9)]==[1,8,28,44,28,4,0,0,0]
    fives=options[5];assert all(sorted(sum(edges(x,y) for y in q) for x in q)==[2]*5 for q in fives)
    families=[(a,b) for a,b in combinations(range(4),2) if len(fives[a]&fives[b])==4]
    assert sorted(i for q in families for i in q)==list(range(4))
    for a,b in families:
        intersect=fives[a]&fives[b];outside=set(shore)-(fives[a]|fives[b]);assert len(outside)==2 and edges(*outside)
        assert any(not edges(i,j) for i,j in pairs(intersect))
        print('pentagon pair',sorted(fives[a]),sorted(fives[b]),'common red edge outside',sorted(outside),'shared blue edge',next((i,j) for i,j in pairs(sorted(intersect)) if not edges(i,j)))
    print('shore vertices',shore,'4/5-contact options',len(options[4]),len(options[5]),'family multiplicity bound 2 per pair and 4 per shore')
if __name__=='__main__':main()
