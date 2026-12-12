"""Verify two induced graph isomorphisms against McKay's numbered catalog."""

import hashlib
import json
import sys
from pathlib import Path

from parity import decode


def main(catalog_path):
    here = Path(__file__).resolve().parent
    data = catalog_path.read_bytes()
    certificate = json.loads((here / "card.json").read_text())
    assert hashlib.sha256(data).hexdigest() == certificate["catalog_sha256"]
    card = decode(data.decode().splitlines()[certificate["record_number"] - 1])
    seeds = (here / "near43_2defect.g6").read_text().splitlines()
    assert len(seeds) == len(certificate["permutations"]) == 2

    for idx, (record, permutation) in enumerate(zip(seeds, certificate["permutations"]), 1):
        graph = decode(record)
        assert len(graph) == 43 and len(card) == 42
        assert sorted(permutation) == list(range(42))
        for i, image_i in enumerate(permutation):
            for j, image_j in enumerate(permutation):
                # Original vertex zero is deleted. Indices in both graphs start at zero.
                source_edge = (graph[i + 1] >> (j + 1)) & 1
                target_edge = (card[image_i] >> image_j) & 1
                assert source_edge == target_edge, (idx, i, j)
        print(f"Seed {idx} minus vertex zero matches catalog record {certificate['record_number']}")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
