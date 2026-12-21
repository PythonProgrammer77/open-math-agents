"""Reproduce the integer witness from the saved rational LP solution and affine parameter map."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import json
import re
import tarfile

root = Path(__file__).resolve().parent
with tarfile.open(root/'subset-rank-search.tar.xz') as archive:
    model = json.load(archive.extractfile('affine.json'))
    solution = archive.extractfile('rank.sol').read().decode()

assert solution.startswith('status = OPTIMAL\n')
values = [Counter({(e,t):count for e,t,count in layer}) for layer in model['offset']]
z = {int(i):Fraction(val) for i,val in re.findall(r'^z(\d+) = (\S+)$', solution, re.M)}
for i, parameter in enumerate(model['parameters']):
    t = z.get(i, Fraction(0))
    assert parameter['lower'] <= t <= parameter['upper']
    change = round(t*parameter['scale'])
    for e, h, a in parameter['coefficients']:
        values[parameter['j']][e,h] += change*a

witness = [[[e,h,x] for (e,h),x in sorted(layer.items()) if x] for layer in values]
assert witness == json.loads((root/'subset-rank-witness.json').read_text())
print('Reconstructed the exact subset-rank witness from all',len(model['parameters']),'rational LP parameters.')
