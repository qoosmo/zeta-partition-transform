#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if grep -En '\b(sorry|admit|sorryAx|axiom|unsafe)\b' PPZ/Chapter01.lean; then
  echo "Forbidden token in Chapter 1 source" >&2
  exit 1
fi
diff -u \
  <(sed -nE 's/^theorem ([^ :]+).*/PPZ.Chapter01.\1/p' PPZ/Chapter01.lean) \
  <(sed -nE 's/^#print axioms (.*)/\1/p' PPZ/Audit.lean)
lake build
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
lake env lean -DwarningAsError=true PPZ/Audit.lean | tee "$tmp"
expected=$(grep -c '^theorem ' PPZ/Chapter01.lean)
actual=$(grep -c 'depends on axioms:' "$tmp")
test "$actual" -eq "$expected"
if grep 'depends on axioms:' "$tmp" | grep -vE 'depends on axioms: \[(propext(, )?)?(Classical\.choice(, )?)?(Quot\.sound)?\]$'; then
  echo "Unexpected axiom dependency" >&2
  exit 1
fi
echo "PASS: $actual named theorems audited; no admitted proofs."
