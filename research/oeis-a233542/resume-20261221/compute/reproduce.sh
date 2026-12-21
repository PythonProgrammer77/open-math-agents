#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
g++ -std=c++20 -march=native -O3 -fopenmp attack.cpp -o "$tmp/attack"
python3 families.py > "$tmp/families.txt"
python3 - <<'PY' > "$tmp/slice.txt"
for n in range(32769,250001):
    print(n,'legacy')
PY
"$tmp/attack" < "$tmp/families.txt" > "$tmp/cases.out"
"$tmp/attack" < "$tmp/slice.txt" > "$tmp/slice.out"
(cd "$tmp" && sha256sum -c -) <<'SHA'
18c5b933347a2f02b58ed521e1d4c2f106496a8d323ca719c8bc7625bceda8de  families.txt
30ccf2c36fb3eb700750d162a012ce7f90ae783ac987b46d684dd82f68b497a4  cases.out
eab121af78a3988fdf52aa541da26d3734951dbf28662959de605ed7147c407a  slice.txt
e922e686e3945d004e11609ed70a3834b96ddcac42d0cf023b7610cd0ee8c0a9  slice.out
SHA
python3 summarize.py "$tmp/cases.out" > "$tmp/summary.log"
python3 summarize.py "$tmp/slice.out" > "$tmp/slice.log"
python3 certify.py "$tmp/cases.out" > "$tmp/cert.log"
python3 certify.py "$tmp/slice.out" > "$tmp/slice.cert.log"
for output in summary.log slice.log cert.log slice.cert.log
do
    diff -u "$output" "$tmp/$output"
done
echo 'Reproduced all four logs.'
