#!/bin/bash
# 扫描所有 .lean 文件中的 sorry（排除 .lake 和 .git 目录）
set -e

ROOT_DIR="$(cd "$(dirname "$0")/.." && pwd)"
FOUND=0

for proj in trading ml contract; do
  dir="$ROOT_DIR/$proj"
  if [ ! -d "$dir" ]; then
    continue
  fi
  echo "Scanning $proj/..."
  # Use find + grep, excluding .lake directory
  while IFS= read -r line; do
    # Skip lines that are comments (containing "零 sorry" etc.)
    if echo "$line" | grep -q "sorry" && ! echo "$line" | grep -qE '(零 sorry|no sorry|zero sorry|without sorry)'; then
      echo "  FOUND: $line"
      FOUND=$((FOUND + 1))
    fi
  done < <(grep -rn "sorry" "$dir" --include="*.lean" --exclude-dir=".lake" 2>/dev/null || true)
done

echo ""
if [ "$FOUND" -gt 0 ]; then
  echo "Found $FOUND sorry(s) — please eliminate them!"
  exit 1
else
  echo "No sorry found — all proofs are complete!"
  exit 0
fi
