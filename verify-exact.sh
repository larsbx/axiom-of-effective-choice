#!/usr/bin/env bash
# From the repository root, after cache retrieval, run lake env bash verify-exact.sh
set -euo pipefail
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
audit() {
  local mod="$1" fixture="$2"
  lean -j 2 -o "$tmp/$mod.olean" "$mod.lean" > "$tmp/$mod.txt" ||
    { cat "$tmp/$mod.txt"; return 1; }
  diff -u "$fixture" "$tmp/$mod.txt"
  if grep -E 'sorryAx|ofReduceBool|trustCompiler' "$tmp/$mod.txt"; then return 1; fi
  printf '%s passed (%s declarations)\n' "$mod" "$(grep -c "^'" "$tmp/$mod.txt")"
}
status=0
for mod in AEC Quantitative SATPadding ComplexityResources SATCheckerClock SATPaddingClock BinarySATWire BinarySATArithmetic BinarySATChecker BinarySATPadding; do
  printf '\nLean preflight %s\n' "$mod"
  lean -j 2 -o "$tmp/$mod.olean" "$mod.lean" > "$tmp/$mod.txt" || status=1
  cat "$tmp/$mod.txt"
done
exit "$status"
