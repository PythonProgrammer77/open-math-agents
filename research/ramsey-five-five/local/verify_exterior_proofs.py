"""Hash and independently check every 36-vertex exterior refutation."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import subprocess


def main():
    p = argparse.ArgumentParser()
    p.add_argument('cnf_directory', type=Path)
    p.add_argument('proof_directory', type=Path)
    p.add_argument('manifest', type=Path)
    p.add_argument('drat_trim', type=Path)
    p.add_argument('--jobs', type=int, default=1)
    args = p.parse_args()
    records = [line.split() for line in args.manifest.read_text().splitlines()]
    if len(records) != 1365 or [int(r[0]) for r in records] != list(range(1, 1366)):
        raise ValueError('expected one proof for each of the 1365 ordered alignments')
    checker = str(args.drat_trim.resolve())

    def validate(record):
        idx, status, expected_cnf, expected_proof = record
        cnf = args.cnf_directory / f'{idx}.cnf'
        proof = args.proof_directory / f'{idx}.drat'
        if status != 'VERIFIED' or sha256(cnf.read_bytes()).hexdigest() != expected_cnf:
            raise ValueError(f'CNF digest or status mismatch for case {idx}')
        if sha256(proof.read_bytes()).hexdigest() != expected_proof:
            raise ValueError(f'proof digest mismatch for case {idx}')
        result = subprocess.run([checker, str(cnf), str(proof)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode or b's VERIFIED' not in result.stdout:
            raise RuntimeError(f'proof {idx} failed: {result.stdout[-800:]}')

    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        for _ in executor.map(validate, records):
            pass
    print('1365 exterior CNFs and proof hashes matched; drat-trim verified all 1365 refutations')


if __name__ == '__main__':
    main()
