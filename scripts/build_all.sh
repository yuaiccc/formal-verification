#!/bin/bash
# 一键构建全部三个 Lean 4 子项目
set -e

ROOT_DIR="$(cd "$(dirname "$0")/.." && pwd)"
PROJECTS=("trading" "ml" "contract")
PASS=0
FAIL=0

for proj in "${PROJECTS[@]}"; do
  dir="$ROOT_DIR/$proj"
  if [ ! -f "$dir/lakefile.toml" ]; then
    echo "  [SKIP] $proj — no lakefile.toml"
    continue
  fi
  echo ""
  echo "========================================"
  echo "  Building: $proj"
  echo "========================================"
  cd "$dir"
  if lake build 2>&1; then
    echo "  [PASS] $proj"
    PASS=$((PASS + 1))
  else
    echo "  [FAIL] $proj"
    FAIL=$((FAIL + 1))
  fi
done

echo ""
echo "========================================"
echo "  Build Summary: $PASS passed, $FAIL failed"
echo "========================================"

exit $FAIL
