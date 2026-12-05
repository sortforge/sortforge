#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
nvcc -O3 -arch=native -std=c++17 "$ROOT/cuda/sortforge_gpu.cu" -o "$ROOT/target/sortforge_gpu"
echo "Built $ROOT/target/sortforge_gpu"
