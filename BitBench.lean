import BitControls

set_option warningAsError true
open AEC.RootCert

structure Sample where
  name : String
  low : Code
  valid : Valid low
  shape : Bit.Shape
  found : Bool
  paired : Bool := false

def suite : List Sample :=
  let two := fun name s f paired => Sample.mk name [-2,0] Tests.valid_two s f paired
  let a : ℚ := 2^127 + 1
  let q : ℚ := -(2^89+3) / (2^61+1)
  [two "norm-32" ⟨1,1,31⟩ false true,
   two "norm-64" ⟨1,1,63⟩ false true,
   two "norm-96" ⟨1,1,95⟩ false true,
   two "norm-512" ⟨1,1,511⟩ false false,
   two "unit-127" ⟨1,0,126⟩ true true,
   two "signed-9" ⟨q^9,0,8⟩ true false,
   two "perfect-9" ⟨a^9,0,8⟩ true false,
   two "neighbor-9" ⟨a^9+1,0,8⟩ false false,
   two "shifted-77" ⟨(-3/5)^11,77,10⟩ true false,
   ⟨"cubic-128",[-2,0,0],Fast.Tests.valid_cubic,⟨3,0,127⟩,false,false⟩]

def validate (t : Sample) (p : Equation) (r : Option ProofCode) : IO Unit := do
  unless r.isSome == t.found do throw <| IO.userError s!"wrong verdict {t.name}"
  if let some c := r then
    unless check (monicCode t.low) p c do throw <| IO.userError s!"invalid proof {t.name}"

@[noinline] def timed (t : Sample) (p : Equation) (old : Bool) : IO ℕ := do
  let start ← IO.monoNanosNow
  let r := if old then Radix.select t.low p t.valid else Bit.select t.low p t.valid
  let stop ← IO.monoNanosNow
  validate t p r
  return stop - start

def median (xs : List ℕ) := (xs.mergeSort (· ≤ ·)).getD (xs.length / 2) 0

def exercise (t : Sample) (reps : ℕ) : IO Unit := do
  let p := Bit.target t.shape
  let v := Bit.bounded t.low p
  if v == .unknown then throw <| IO.userError s!"unsupported {t.name}"
  validate t p (Bit.answer v)
  if t.paired then
    let some c := Radix.direct t.low p | throw <| IO.userError s!"baseline miss {t.name}"
    unless Radix.validDirect t.low p c do throw <| IO.userError "baseline invalid"
  let mut fast := []
  let mut old := []
  for i in [:reps] do
    if t.paired && i%2 == 0 then old := (← timed t p true) :: old
    fast := (← timed t p false) :: fast
    if t.paired && i%2 != 0 then old := (← timed t p true) :: old
  let status := if t.found then "found" else "absent"
  let previous := if t.paired then toString (median old) else "unmeasured"
  IO.println s!"{t.name},{Bit.inputBits t.low p},{status},{median fast},{previous}"

def controls : IO Unit := do
  for p in [[], [[-3],[],[1]], [[0,-1],[],[1]], [[-1/16],[],[1]], [[-8],[],[],[1]]] do
    let (v,c) := Bit.run true [-2,0] p
    unless v == Bit.bounded [-2,0] p && c ≤ Bit.budget (Bit.inputBits [-2,0] p) do
      throw <| IO.userError "counter mismatch"
  let p : Equation := [[0,-1],[],[1]]
  let some c := Bit.select [1,-6] p Fast.Tests.valid_unit | throw <| IO.userError "lost fixed root"
  unless check [1,-6,1] p c do throw <| IO.userError "invalid fallback"
  unless (Bit.select [-2,0] p Tests.valid_two).isNone do throw <| IO.userError "false hit"
  unless (Bit.select [-2,0] [] Tests.valid_two).isSome do throw <| IO.userError "zero equation"

def main (args : List String) : IO Unit := do
  let full := args == ["--bench"]
  unless full || args.isEmpty do throw <| IO.userError "usage: BitBench.lean [--bench]"
  controls
  IO.println "case,input_bits,verdict,bit_ns,radix_ns"
  for t in suite do exercise t (if full then 5 else 1)
