#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
for tool in pisano lift-sieve gap-pisano gap-lift; do
  c++ -O3 -std=c++17 "$here/$tool.cpp" -o "$out/$tool"
done
"$out/pisano" 27720 240 6000 "$out/pairs.tsv"
"$out/lift-sieve" 27720 0 1000000000 "$out/pairs.tsv" "$out/survivors-1b.tsv"
"$out/gap-pisano" 27720 180 4000 "$out/gaps.tsv"
"$out/gap-lift" 27720 0 1000000000 "$out/gaps.tsv" "$out/gap-survivors-1b.tsv"
cp "$here/crosscheck.py" "$out/"
python3 "$out/crosscheck.py"
