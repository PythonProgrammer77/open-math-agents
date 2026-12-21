"""Standalone exact checker for the Boolean-square obstruction to the archived spectra."""
from fractions import Fraction
from math import comb
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parents[1]
read=lambda name:json.loads((ROOT/name).read_text())
weights=[[-840,-838,-672],[6882,6882,6734],[-5550,-5550,-5550]]
polys=[['-831','-37/3','10/3','0'],['57175101/8320','77219/5760','-59459/17280','6179/224640'],
       ['-1157175/208','925/48','-925/144','925/1872']]
polys=[list(map(Fraction,row)) for row in polys]
def upper(spectra):
    total=0
    for j,w,p in zip(range(73,76),weights,polys):
        for t in range(min(78,j)+1):
            assert sum(a*3**(g*t) for g,a in enumerate(p)) >= (w[t] if t<3 else 0)
        for a,A in zip(p,spectra):
            total+=a*sum(comb(157-i,j-i)*v for i,v in enumerate(A[:j+1]))
    return total

def spectra(name):
    one=[v if i%3==0 else 0 for i,v in enumerate(read('Enumerators/hamming-witness.json')['witness'])]
    two=list(map(int,read('Overlap/joint-family/genus-two-common-integer.json')['kernel_ordered_pairs']))
    three=list(map(int,read(name)))
    return [[1]+[0]*157,one,two,three]

if __name__=='__main__':
    table=read('Overlap/subset-rank-witness.json')
    direct=sum(w[t]*v for j,w in zip(range(73,76),weights) for _,t,v in table[j] if t<3)
    fixed=upper(spectra('Overlap/joint-family/genus-three-all-positive-integer.json'))
    changed=upper(spectra('Grid/revised-genus-three.json'))
    assert direct==-3521217267362890241484859191044010875379170
    assert fixed==-3521191560590293195539556158381362017793651
    assert changed>=0
    print('Archived rank table gives',direct,'with cubic upper bound',fixed)
    print('Replacement spectrum gives cubic upper bound',changed)
