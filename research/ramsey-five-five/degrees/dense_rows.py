"""Join every dense order-24 link with exact host-degree restrictions.

The outer catalog numbers are one-based. A full-degree neighbor is legal only
at a local vertex of degree >=12. The score for any given multiset of host
degrees is the exact maximum of its certified inequality over eligible
placements of full-degree neighbors. The mixed 23/24 theorem forbids 23-roots
with 101 or 102 local triangles from every slot in these rows.
"""
import argparse
from collections import Counter, defaultdict
import csv
from pathlib import Path

from hot_pairs import decode


def maximum_assignment(weights, eligible, full_count):
    """Return the heaviest remaining slots after optimally seating full vertices."""
    if full_count > len(eligible):
        return None
    full_slots = set(sorted(eligible, key=lambda i: weights[i])[:full_count])
    return sorted((w for i,w in enumerate(weights) if i not in full_slots),reverse=True)


def minimum_deficit(weights, required):
    # Each nonfull vertex is already short by one. Give up to five further
    # units to the heaviest remaining slots to reach the supplied margin.
    remaining = max(0,required-sum(weights))
    total = len(weights)
    for w in weights:
        if not remaining:
            return total
        add = min(5,(remaining+w-1)//w)
        total += add
        remaining = max(0,remaining-add*w)
    return None if remaining else total


def allowable(degrees, eligible, weights, margin):
    """Given all 24 host degrees, apply the old scalar/vector-price cut exactly."""
    if len(degrees)!=24 or any(not 18<=value<=24 for value in degrees):
        raise ValueError("expected 24 host degrees in 18..24")
    scores = maximum_assignment(weights,eligible,degrees.count(24))
    if scores is None:
        return False
    deficits = sorted((24-value for value in degrees if value<24),reverse=True)
    return sum(a*b for a,b in zip(scores,deficits)) >= margin


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("catalog",type=Path)
    parser.add_argument("certificates",type=Path)
    parser.add_argument("checks",type=Path)
    parser.add_argument("--size-profile",type=Path)
    args=parser.parse_args()
    signed={}
    for line in args.certificates.read_text().splitlines():
        key,*row=map(int,line.split())
        assert len(row) in (1,24) and all(x<0 for x in row)
        signed[key]=row*24 if len(row)==1 else row
    check={}
    for line in args.checks.read_text().splitlines():
        if line.startswith("verified"):
            continue
        key,e,tri,minimum,margin,bound=map(int,line.split())
        check[key]=(e,tri,margin,bound)
    assert signed.keys()==check.keys() and len(signed)==1027
    size_floor={}
    if args.size_profile:
        for line in args.size_profile.read_text().splitlines():
            key,e,tri,minimum,*columns=map(int,line.split())
            assert len(columns)==25 and check[key][:2]==(e,tri)
            size_floor[key]=minimum
        assert size_floor.keys()==check.keys()
    class_minima=defaultdict(list)
    improvements=[]
    with Path("dense-link-rows.tsv").open("w") as out:
        writer=csv.writer(out,delimiter="\t",lineterminator="\n")
        writer.writerow(["catalog_id","triangles_at_root","full_neighbors",
                         "min_total_neighbor_deficit","old_price_floor","size_dp_floor",
                         "mixed_weighted_floor","price_margin",
                         "eligible_local_vertices_zero_based",
                         "descending_weights_of_nonfull_slots"])
        for key,record in enumerate(args.catalog.read_bytes().splitlines(),1):
            if key not in signed:
                continue
            graph=decode(record)
            degrees=[adj.bit_count() for adj in graph]
            e,tri,margin,old_bound=check[key]
            assert sum(degrees)==2*e and 128<=e<=132
            eligible=[i for i,d in enumerate(degrees) if d>=12]
            weights=[-w for w in signed[key]]
            for full in range(len(eligible)+1):
                scores=maximum_assignment(weights,eligible,full)
                price_floor=minimum_deficit(scores,margin)
                assert price_floor is not None
                extra=0
                if key==259331:
                    assert full==0
                    extra=29
                floor=max(price_floor,extra,size_floor.get(key,0))
                base=max(old_bound,24-full)
                if floor>base:
                    improvements.append((key,e,full,base,floor))
                writer.writerow([key,e,full,floor,price_floor,size_floor.get(key,0),
                                 extra,margin,",".join(map(str,eligible)),
                                 ",".join(map(str,scores))])
                class_minima[e,full].append(floor)
    print("triangles_at_root full_neighbors rows min_deficit max_deficit")
    for (e,full),floors in sorted(class_minima.items()):
        print(e,full,len(floors),min(floors),max(floors))
    print("stronger than separate baseline and old certificate",len(improvements))
    for row in improvements:
        print(*row)


if __name__=="__main__":
    main()
