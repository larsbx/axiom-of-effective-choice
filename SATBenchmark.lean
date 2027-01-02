import LinearSATGrades

/-! Native measurements use one process per case, arm and sample.
The separate check command compares every output bit and both model clocks. -/
set_option warningAsError true
open AEC.Complexity.SAT.Binary AEC.Complexity.SAT.Binary.Compact

namespace SATBench

inductive Input where
  | validator (f : Formula)
  | producer (x : Request) (limit : Bits)

def sample (kind : String) (n : Nat) : IO Input := do
  let zero : Bits × Bool := ([], true)
  let narrow : Formula := ⟨[true], [List.replicate n zero]⟩
  let padZero := fun (f : Formula) =>
    Input.producer ⟨(writeFormula f []).output, []⟩ []
  match kind with
  | "validate-wide" => return .validator (wide n)
  | "validate-narrow" => return .validator narrow
  | "validate-sparse" => return .validator ⟨(wide n).count, [[zero]]⟩
  | "validate-full" =>
    let count := List.replicate 12 true
    let idx := false :: List.replicate 11 true
    return .validator ⟨count, [List.replicate n (idx, true)]⟩
  | "pad-wide" => return padZero (wide n)
  | "pad-narrow" => return padZero narrow
  | "pad-pairs" => return .producer (spike n) (spike n).pairs
  | "pad-invalid" => return .producer ⟨[true], (spike n).pairs⟩ (spike n).pairs
  | "pad-refuse" => return .producer (spike (n+1)) (spike n).pairs
  | _ => throw (IO.userError s!"unknown case {kind}")

/-- Report clock, witness, replay and model workspace. Validator-only
runs have no producer grade. -/
def report (arm : String) (steps lower upper response witness replay verify space budget : Nat) :
    IO Unit := do
  unless lower ≤ steps && steps ≤ upper && response ≤ witness && replay ≤ verify &&
      space ≤ budget do throw (IO.userError s!"{arm} grade violation")
  IO.println s!"{arm},{steps},{lower},{upper},{response},{witness},{replay},{verify},{space},{budget}"

def checkCase (input : Input) : IO Unit := do
  match input with
  | .validator f =>
    let a := validate f
    let b := Linear.validate f
    unless a.output && a.output == b.output do throw (IO.userError "validator mismatch")
    IO.println s!"{f.size},0,0,valid"
    report "original" a.time (comparisonWork f) (comparisonWork f + cnfSize f.clauses)
      0 0 0 0 0 0
    report "linear" b.time ((f.size + 1) / 2) f.size 0 0 0 0 0 0
  | .producer x limit =>
    let cap := (Linear.prepare limit).output
    let b := value limit
    let a := bounded b x
    let t := Linear.bounded cap x
    unless a.output == t.output do throw (IO.userError "response mismatch")
    let tag ← match a.output with
      | [false] => pure "refusal"
      | [true, false] => pure "invalid"
      | true :: true :: out => do
        let some f := (parse x.input).output | throw (IO.userError "unparsed success")
        let r := x.pairs.length
        let v := comparisonWork f
        let l := out.length
        unless r+v+l ≤ a.time && a.time ≤ r+v+4*l+14 && 3*r+l+4 ≤ t.time &&
            t.time ≤ 3*r+4*l+13 && l == wireLength x.input.length f.count (value x.pairs) do
          throw (IO.userError "tight clock or length violation")
        pure "success"
      | _ => throw (IO.userError "bad tag")
    IO.println s!"{x.input.length},{x.pairs.length},{b},{tag}"
    let l := a.output.length
    let old := compactCost b x.size
    let new := Linear.timeBudget b x.size
    let w := Linear.responseBudget b x.size
    let cmp := (same a.output t.output).time
    report "original" a.time l old l old (a.time + cmp) (2*old+1) (a.time+l) (2*old)
    report "linear" t.time l new l w (t.time + cmp) (new+w+1) (t.time+l) (new+w)

/-- Force cap preparation outside the per-call closure in both arms. -/
@[noinline] def originalWork (b : Nat) (x : Request) : IO (IO.Ref (Unit → Nat)) :=
  IO.mkRef fun _ => (bounded b x).time

@[noinline] def linearWork (cap : Linear.Limit) (x : Request) : IO (IO.Ref (Unit → Nat)) :=
  IO.mkRef fun _ => (Linear.bounded cap x).time

def work (input : Input) (fast : Bool) : IO (IO.Ref (Unit → Nat)) :=
  match input with
  | .validator f =>
    if fast then IO.mkRef fun _ => (Linear.validate f).time
    else IO.mkRef fun _ => (validate f).time
  | .producer x limit =>
    if fast then linearWork (Linear.prepare limit).output x
    else originalWork (value limit) x

def peakKiB : IO Nat := do
  let status ← IO.FS.readFile "/proc/self/status"
  for row in status.splitOn "\n" do
    if row.startsWith "VmHWM:" then
      for token in row.splitToList Char.isWhitespace do
        if let some n := token.toNat? then return n
  throw (IO.userError "Linux VmHWM unavailable")

/-- Read through an IO reference on each invocation to prevent hoisting.
The sum and allocation counter also expose accidental constant folding. -/
@[noinline] def batch (ch : IO.Ref (Unit → Nat)) (n expected : Nat) : IO (Nat × Nat) := do
  let mut acc := 0
  let h ← IO.getNumHeartbeats
  let start ← IO.monoNanosNow
  for _ in [:n] do
    acc := acc + (← ch.get) ()
  let dt := (← IO.monoNanosNow) - start
  let beats := (← IO.getNumHeartbeats) - h
  unless acc == n * expected do throw (IO.userError "inconsistent clock")
  return (dt, beats)

def measure (input : Input) (fast : Bool) (target : Nat) : IO Unit := do
  let ch ← work input fast
  let _ ← peakKiB
  let before ← peakKiB
  let steps := (← ch.get) ()
  let after ← peakKiB
  let mut n := 1
  for _ in [:24] do
    let (dt, _) ← batch ch n steps
    if dt ≥ target then
      let (ns, heartbeats) ← batch ch n steps
      IO.println s!"{steps},{before},{after},{n},{ns},{heartbeats}"
      return
    n := n*2
  throw (IO.userError "calibration failed")

end SATBench

def main (args : List String) : IO Unit := do
  match args with
  | ["check", kind, n] => SATBench.checkCase (← SATBench.sample kind n.toNat!)
  | ["measure", kind, n, arm, target] =>
    unless arm == "original" || arm == "linear" do throw (IO.userError "unknown arm")
    SATBench.measure (← SATBench.sample kind n.toNat!) (arm == "linear") target.toNat!
  | ["smoke"] =>
    for kind in ["validate-wide", "validate-narrow", "validate-sparse", "validate-full",
                 "pad-wide", "pad-narrow", "pad-pairs", "pad-invalid", "pad-refuse"] do
      SATBench.checkCase (← SATBench.sample kind 5)
  | _ => throw (IO.userError "expected smoke, check KIND N or measure KIND N ARM TARGET_NS")
