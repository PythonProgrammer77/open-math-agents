"""Verify the blue three-star's source profiles and sharp edge threshold."""
import argparse
import gzip
import json
import subprocess
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from tempfile import TemporaryDirectory

from blue_profiles import profile
from cnf_tools import decode

SURVIVORS = ((0, 2, 2), (1, 1, 2))

def check_witness(path, sigma, threshold):
    edges = set(map(tuple, json.loads(path.read_text())))
    for size, color in ((4, True), (5, False)):
        for vertices in combinations(range(20), size):
            assert not all((e in edges) == color for e in combinations(vertices, 2))
    assert not any(e in edges for e in combinations(range(3), 2))
    masks = [sum(1 << i for i in range(3) if (i, v) in edges) for v in range(3, 20)]
    assert all(masks)
    assert tuple(masks.count(1 << i) for i in range(3)) == sigma
    degrees = [sum(i in e for e in edges) for i in range(20)]
    assert degrees[:3] == [13, 13, 13] and max(degrees[3:]) <= 12
    assert threshold <= len(edges) <= 100
    if threshold == 92:
        assert len(edges) == 92
    print(sigma, 'direct witness, edges', len(edges), flush=True)

def check_refutation(input_path, donor, sigma, threshold, checker, temp):
    formula, _ = profile(donor, sigma, threshold)
    cnf = temp / 'case.cnf'
    proof = temp / 'case.drat'
    formula.save(cnf)
    proof.write_bytes(gzip.decompress(input_path.read_bytes()))
    run = subprocess.run([str(checker), str(cnf), str(proof)], capture_output=True)
    trivial = run.returncode == 1 and b'c trivial UNSAT' in run.stdout
    assert (run.returncode == 0 or trivial) and b's VERIFIED' in run.stdout
    print(sigma, threshold, 'VERIFIED', sha256(cnf.read_bytes()).hexdigest(),
          sha256(proof.read_bytes()).hexdigest(), flush=True)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--catalog', required=True, type=Path)
    parser.add_argument('--checker', required=True, type=Path)
    parser.add_argument('--cases', type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    raw = (args.catalog / 'r35_13.g6').read_bytes()
    assert sha256(raw).hexdigest() == 'eb4d3f787f07ed14c0a82a83bee170ed096c24b6a7e971fded185ca1a760798f'
    donor = decode(raw)
    with TemporaryDirectory() as tmp:
        for sigma in combinations_with_replacement(range(3), 3):
            if sigma == (2, 2, 2):
                continue
            tag = 'bprof-' + ''.join(map(str, sigma))
            if sigma in SURVIVORS:
                for threshold in (87, 92):
                    check_witness(args.cases / f'{tag}-{threshold}.json', sigma, threshold)
                threshold = 93
            else:
                threshold = 87
            check_refutation(args.cases / f'{tag}-{threshold}.drat.gz', donor, sigma,
                             threshold, args.checker.resolve(), Path(tmp))
    print('All nine source profiles and both sharp local ceilings checked.')

if __name__ == '__main__':
    main()
