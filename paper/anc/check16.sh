#!/usr/bin/env bash
# Run with bash from anywhere. No downloaded data or solver required.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
for name in extremes middle minors; do
    g++ -std=c++20 -Wall -Wextra -O3 -fopenmp "$name.cpp" -o "$tmp/$name"
done
"$tmp/extremes" "$tmp/prefix" > "$tmp/middle-sets"
"$tmp/middle" --classify < "$tmp/middle-sets" > "$tmp/suffix"
python3 -u classes.py "$tmp/middle-sets" "$tmp/prefix" "$tmp/suffix" "$tmp/circuits"
"$tmp/minors" < "$tmp/circuits"
