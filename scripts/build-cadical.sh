#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
DIR="$ROOT/third_party/cadical"
CADICAL_TAG="${CADICAL_TAG:-rel-3.1.0}"

if [ ! -d "$DIR" ]; then
  mkdir -p "$ROOT/third_party"
  git clone --depth 1 --branch "$CADICAL_TAG" https://github.com/arminbiere/cadical.git "$DIR"
fi

cd "$DIR"
./configure
make -j"$(nproc 2>/dev/null || echo 4)"
echo "Built $DIR/build/libcadical.a and $DIR/build/cadical (tag=$CADICAL_TAG)"
