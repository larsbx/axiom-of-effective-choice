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
  if lean -j 2 -o "$tmp/$mod.olean" "$mod.lean" > "$tmp/$mod.txt"; then
    cat "$tmp/$mod.txt"
  else
    status=1
    cat "$tmp/$mod.txt"
    if [[ "$mod" == BinarySAT* ]]; then
      printf 'Non-verifying downstream interface for %s\n' "$mod"
      mkdir -p "$tmp/interface"
      python3 - "$mod.lean" "$tmp/interface/$mod.lean" <<'PYTHON'
from pathlib import Path
from sys import argv
import re
source = Path(argv[1]).read_text()
source = source.replace("set_option warningAsError true", "set_option warningAsError false")
boundary = r"(?=^(?:(?:private )?(?:theorem|def|abbrev|structure|instance) |end |namespace |#print |/--|/-!|open |variable |set_option )|\Z)"
pattern = r"(?ms)^(?:private )?theorem "+r".*?"+boundary
def interface(m):
    header, sep, _ = m.group().partition(":=")
    return header + sep + " by sorry\n\n"
Path(argv[2]).write_text(re.sub(pattern, interface, source))
PYTHON
      lean -j 2 --root="$tmp/interface" -o "$tmp/$mod.olean" "$tmp/interface/$mod.lean" > "$tmp/$mod.interface.txt" || cat "$tmp/$mod.interface.txt"
    fi
  fi
done
exit "$status"
