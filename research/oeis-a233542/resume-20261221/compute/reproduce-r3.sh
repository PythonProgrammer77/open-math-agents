#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
g++ -std=c++20 -march=native -O3 -fopenmp r3.cpp -o "$tmp/r3"
python3 families.py > "$tmp/families.txt"
python3 - <<'PY' > "$tmp/slice.txt"
for n in range(6,250001):
    print(n,'legacy')
PY
"$tmp/r3" < "$tmp/families.txt" > "$tmp/families.out"
"$tmp/r3" < "$tmp/slice.txt" > "$tmp/slice.out"
(cd "$tmp" && sha256sum -c -) <<'SHA'
18c5b933347a2f02b58ed521e1d4c2f106496a8d323ca719c8bc7625bceda8de  families.txt
e6574040d2087c5ceef810865785d86ccb787f458db34807d9b891bd73b47a21  families.out
51cc656027da270bf3f629a8bc45ae3f95d07878b27051308b8c42b383d66bf6  slice.out
SHA
python3 r3.py "$tmp/families.out" "$tmp/slice.out" > "$tmp/r3.log"
diff -u r3.log "$tmp/r3.log"
echo 'Reproduced the R3 log.'
