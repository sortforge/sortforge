#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
nvcc -O3 -arch=native -std=c++17 "$ROOT/cuda/sortforge_surf64.cu" -o "$ROOT/target/sortforge_surf64"
echo "Built $ROOT/target/sortforge_surf64"
