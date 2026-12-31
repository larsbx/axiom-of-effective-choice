import FastControls

set_option warningAsError true
open AEC.RootCert

inductive Mode (low : Code) (p : Equation) where
  | any
  | full (h : NonzeroInput low p)

structure Case where
  label : String
  low : Code
  valid : Valid low
  target : Equation
  found : Bool
  mode : Mode low target

def Case.fast (c : Case) : Evidence :=
  match c.mode with
  | .any => Fast.generate {} c.low c.target c.valid
  | .full h => .inr (Fast.generateCover {} c.low c.target h)

def Case.baseline (c : Case) : Evidence :=
  match c.mode with
  | .any => generate c.low c.target [] c.valid
  | .full h => .inr (generateCover c.low c.target [] h)

def Case.inspect (c : Case) (limit : ℕ) : Option (ℕ × Evidence) :=
  match c.mode with
  | .any => Fast.bounded c.low c.target limit 0
  | .full _ => (Fast.inspectTrials (verifyGeneral c.low c.target) limit 0).map
      (fun (i,g) => (i,.inr g))

def casesToRun : List Case :=
  let two := fun name p found => Case.mk name [-2,0] Tests.valid_two p found .any
  let outside : Equation := [[-3],[],[1]]
  [two "zero" [] true,
   two "Y+1" [[1],[1]] true,
   two "Y^2-1" [[-1],[],[1]] true,
   two "Y-1" [[-1],[1]] true,
   two "Y-X" [[0,-1],[1]] true,
   ⟨"unit-root",[1,-6],Fast.Tests.valid_unit,[[0,-1],[],[1]],true,.any⟩,
   two "fourth-root" [[0,-1],[],[1]] false,
   two "shift" outside false,
   ⟨"sixth-root",[-2,0,0],Fast.Tests.valid_cubic,[[0,-1],[],[1]],false,.any⟩,
   two "nonmonic" [[-1,1],[0,1]] true,
   two "repeated" (emul outside outside) false,
   two "mixed" (emul [[-2,-1],[1]] outside) true,
   ⟨"both-roots",[-2,0],Tests.valid_two,[[-2],[],[1]],true,.full Fast.Tests.split_input⟩]

def validate (c : Case) (e : Evidence) : IO Unit := do
  unless accepts c.low c.target e && (result c.low c.target e).isSome == c.found do
    throw <| IO.userError s!"bad certificate or verdict for {c.label}"

/-- Keep a failed run of either unbounded search out of the benchmark.
    The prefix theorem guarantees exact first hits or a strict index cutoff. -/
def preflight (c : Case) (limit : ℕ) : IO (Option ℕ) := do
  let candidate := match c.mode with
    | .any => Fast.evidence? {} c.low c.target
    | .full _ => (Fast.cover? {} c.low c.target).map Sum.inr
  let some e := candidate
    | throw <| IO.userError s!"accelerator missed {c.label}"
  validate c e
  match c.inspect limit with
  | none => return none
  | some (i,old) =>
    validate c old
    unless old == c.baseline do
      throw <| IO.userError "prefix mismatch"
    return some i

def median (xs : List ℕ) := (xs.mergeSort (· ≤ ·)).getD (xs.length / 2) 0

/-- All data are passed at runtime. Read the clock before rechecking the result. -/
@[noinline] def timed (c : Case) (limit : ℕ) (idx : Option ℕ) (fast : Bool) : IO ℕ := do
  let start ← IO.monoNanosNow
  let answer :=
    if fast then some c.fast
    else if idx.isSome then some c.baseline
    else (c.inspect limit).map Prod.snd
  let finish ← IO.monoNanosNow
  match answer with
  | some e => validate c e
  | none => if fast || idx.isSome then throw <| IO.userError "unexpected miss"
  return finish - start

def measureCase (c : Case) (limit reps : ℕ) : IO Unit := do
  let idx ← preflight c limit
  let mut fast := []
  let mut old := []
  for i in [:reps] do
    let first ← timed c limit idx (i % 2 == 0)
    let second ← timed c limit idx (i % 2 != 0)
    fast := (if i % 2 == 0 then first else second) :: fast
    old := (if i % 2 == 0 then second else first) :: old
  let status := if idx.isSome then "completed" else "capped"
  let verdict := if c.found then "found" else "absent"
  IO.println s!"{c.label},{verdict},{median fast},{status},{idx.map Nat.succ |>.getD limit},{median old}"

def controls : IO Unit := do
  let low : Code := [-2,0]
  let outside : Equation := [[-3],[],[1]]
  let mixed := emul [[0,-1],[1]] outside
  for (p,hits,excluded) in [(mixed,1,1), (emul outside outside,0,2), ([[-5/2],[],[1]],0,1),
      ([[-2],[],[1]],2,0), ([[5]],0,0)] do
    let some (cs,bs,_,r) := Fast.cover? {} low p
      | throw <| IO.userError "expected full cover"
    unless cs.length == hits && bs.length == excluded do throw <| IO.userError "wrong multiplicity"
    if verifyGeneral low p (cs,bs,[],r) then throw <| IO.userError "lost multiplier"
  for b in [({shifts := [0]} : Fast.Budget), {branches := 1}, {height := 0}, {dimension := 3}] do
    if (Fast.evidence? b low outside).isSome then throw <| IO.userError "budget ignored"
  let disabled : Fast.Budget := {quick := false, dimension := 0}
  let target : Equation := [[1],[1]]
  unless (Fast.evidence? disabled low target).isNone &&
      (Fast.bounded low target 365 0).isSome && (Fast.bounded low target 364 0).isNone do
    throw <| IO.userError "fallback boundary"
  let old := generate low target [] Tests.valid_two
  unless Fast.generate disabled low target Tests.valid_two == old && accepts low target old do
    throw <| IO.userError "fallback mismatch"

def main (args : List String) : IO Unit := do
  controls
  let bench := args == ["--bench"]
  unless bench || args.isEmpty do throw <| IO.userError "usage: FastBench.lean [--bench]"
  IO.println "case,verdict,fast_ns,baseline,trials,baseline_ns"
  for c in casesToRun do
    measureCase c (if bench then 8192 else 32) (if bench then 5 else 1)
