#!/usr/bin/env bash
# Isolated native benchmark build. Run from the repository root.
# All changes are confined to temporary copies. The repository audit uses
# the original modules and pinned Mathlib, independently of this build.
set -euo pipefail
out="$(realpath -m "${1:?specify the path of the new executable}")"
[[ ! -e "$out" ]] || { echo "Destination exists: $out" >&2; exit 1; }
lean --version | grep -F 'commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
modules=(AEC ComplexityResources SATPadding SATCheckerClock SATPaddingClock
  BinarySATWire BinarySATArithmetic BinarySATChecker BinarySATPadding
  CompactSAT CompactSATContracts CompactSATGrades CompactSATSize CompactSATTime
  CompactSATBudget LinearSATValidation LinearSATPadding LinearSATGrades)
cp SATBenchmark.lean "$tmp/"
for mod in "${modules[@]}"; do cp "$mod.lean" "$tmp/"; done
cd "$tmp"
export LEAN_PATH=.
mkdir native

# The runtime does not use SATPadding's permutation theory. Retain the
# CNF definitions and proofs up to modelEquiv. Supply the few proof lemmas
# that otherwise arrive transitively via Mathlib, with proofs checked here.
sed -i '1,2cimport Std\nnotation "ℕ" => Nat' SATPadding.lean
sed -i '/^open MulAction Quantitative$/d; /^def modelEquiv/,$d' SATPadding.lean
cat >> SATPadding.lean <<'LEAN'
end AEC.Complexity.SAT
theorem le_rfl {a : Nat} : a ≤ a := Nat.le_refl _
theorem Nat.le.trans {a b c : Nat} (h : a ≤ b) (g : b ≤ c) : a ≤ c := Nat.le_trans h g
theorem Eq.le {a b : Nat} (h : a = b) : a ≤ b := Nat.le_of_eq h
theorem Iff.not {a b : Prop} (h : a ↔ b) : ¬a ↔ ¬b := not_congr h
LEAN
sed -i 's/short\.le/(Nat.le_of_lt short)/g' BinarySATWire.lean
cat > congrArg.lean <<'LEAN'
theorem congrArg₂ {α β γ : Type} (f : α → β → γ) {a a' : α} {b b' : β} (p : a = a') (q : b = b') : f a b = f a' b' := by cases p; cases q; rfl
LEAN
sed -i '1r congrArg.lean' BinarySATPadding.lean
for mod in "${modules[@]}"; do
  lean -j2 -c "native/$mod.c" -o "$mod.olean" "$mod.lean" > "native/$mod.log" ||
    { cat "native/$mod.log" >&2; exit 1; }
  leanc -O3 -c "native/$mod.c" -o "native/$mod.o"
done
lean -c SATBenchmark.c SATBenchmark.lean
leanc -O3 -o satBench SATBenchmark.c native/*.o
install -m 755 satBench "$out"
