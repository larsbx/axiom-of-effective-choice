import AdaptiveControls

set_option warningAsError true
open AEC.RootCert

structure Case where
  label : String
  low : Code
  valid : Valid low
  p : Equation
  stage : ℕ
  found : Bool

def powEq (p : Equation) (n : ℕ) : Equation := (List.replicate n p).foldl emul [[1]]

def casesToRun : List Case :=
  let two := fun name p stage found => Case.mk name [-2,0] Tests.valid_two p stage found
  let lin : Equation := [[-2,-1],[1]]
  let outside : Equation := [[-3],[],[1]]
  let distinct := (List.range 7).foldl (fun r i => emul r [[-(i:ℚ)-2,-1],[1]]) [[1]]
  [two "repeated-linear" (powEq lin 8) 1 true,
   two "repeated-shift" (powEq outside 4) 1 false,
   two "mixed" (emul (powEq lin 5) outside) 1 true,
   two "nonmonic" (powEq [[-1,1],[0,1]] 7) 1 true,
   ⟨"cubic-base",[-2,0,0],Fast.Tests.valid_cubic,powEq lin 5,1,true⟩,
   two "fourth-powers" (powEq [[0,-1],[],[1]] 5) 1 false,
   two "sixth-powers" (powEq [[0,-1],[],[],[1]] 3) 1 false,
   two "distinct" distinct 2 true,
   two "height-311" [[-311],[],[1]] 3 false]

def validate (c : Case) (e : Evidence) : IO Unit := do
  unless accepts c.low c.p e && (result c.low c.p e).isSome == c.found do
    throw <| IO.userError s!"bad evidence or verdict for {c.label}"

def preflight (c : Case) : IO String := do
  if (Fast.evidence? {} c.low c.p).isSome then
    throw <| IO.userError s!"unexpected default hit for {c.label}"
  for k in [:c.stage] do
    if (Adaptive.round c.low c.p k).isSome then
      throw <| IO.userError s!"earlier success for {c.label}"
  let some e := Adaptive.round c.low c.p c.stage
    | throw <| IO.userError s!"expected round missed {c.label}"
  validate c e
  let fast := Fast.evidence? (Adaptive.budget c.low c.p c.stage) c.low c.p
  if c.label == "distinct" then
    unless fast.isNone && e.getLeft?.isSome do throw <| IO.userError "expected coordinate hit"
    return "coordinates"
  unless fast == some e do throw <| IO.userError "expected widened proposal"
  return "widened"

def median (xs : List ℕ) := (xs.mergeSort (· ≤ ·)).getD (xs.length / 2) 0

/-- Compare the total adaptive generator to the exact capped prefix of #5.
    The old prefix is expected to miss every stress case. -/
@[noinline] def timed (c : Case) (limit : ℕ) (adaptive : Bool) : IO ℕ := do
  let start ← IO.monoNanosNow
  let e := if adaptive then some (Adaptive.generate c.low c.p c.valid)
    else (Fast.bounded c.low c.p limit 0).map Prod.snd
  let stop ← IO.monoNanosNow
  if adaptive then
    let some answer := e | throw <| IO.userError "missing result"
    validate c answer
  else if e.isSome then throw <| IO.userError s!"unexpected baseline hit for {c.label}"
  return stop - start

def bench (c : Case) (reps limit : ℕ) : IO Unit := do
  let route ← preflight c
  let mut times := []
  let mut old := []
  for i in [:reps] do
    let a ← timed c limit (i % 2 == 0)
    let b ← timed c limit (i % 2 != 0)
    times := (if i % 2 == 0 then a else b) :: times
    old := (if i % 2 == 0 then b else a) :: old
  let verdict := if c.found then "found" else "absent"
  IO.println s!"{c.label},{verdict},{c.stage},{route},{median times},capped,{limit},{median old}"

/-- Bypass every speculative proposal. Time the complete arithmetic stage
    alone and recheck both its result and a damaged multiplier. -/
@[noinline] def direct (low : Code) (p : Equation) (k : ℕ) (found : Bool) : IO ℕ := do
  let start ← IO.monoNanosNow
  let g := Adaptive.arithmetic low p k
  let stop ← IO.monoNanosNow
  let some (cs,bs,q,r) := g | throw <| IO.userError "arithmetic miss"
  unless verifyGeneral low p (cs,bs,q,r) && (!cs.isEmpty) == found &&
      !(verifyGeneral low p (cs,bs,[],r)) do throw <| IO.userError "arithmetic control failed"
  return stop - start

def controls (reps : ℕ) : IO Unit := do
  let low : Code := [-2,0]
  let split : Equation := [[-2],[],[1]]
  let cover := Adaptive.generateCover low split Fast.Tests.split_input
  unless verifyGeneral low split cover && cover.1.length == 2 do
    throw <| IO.userError "incomplete split"
  unless (Adaptive.select low [[-2,0,1]] Tests.valid_two).isSome &&
      (Adaptive.select low [[0,-1],[],[1]] Tests.valid_two).isNone &&
      (Adaptive.select [1,-6] [[0,-1],[],[1]] Fast.Tests.valid_unit).map Prod.fst ==
        some [-1/2,1/2] do throw <| IO.userError "selector regression"
  for (name,m,p,k,found) in [("direct-split",low,split,1,true),
      ("direct-outside",[0],[[1],[],[1]],2,false)] do
    let _ ← direct m p k found
    let mut times := []
    for _ in [:reps] do times := (← direct m p k found) :: times
    let verdict := if found then "found" else "absent"
    IO.println s!"{name},{verdict},{k},arithmetic,{median times},unmeasured,,"

def main (args : List String) : IO Unit := do
  let full := args == ["--bench"]
  unless full || args.isEmpty do throw <| IO.userError "usage: AdaptiveBench.lean [--bench]"
  let reps := if full then 5 else 1
  IO.println "case,verdict,round,route,adaptive_ns,baseline,trials,baseline_ns"
  for c in casesToRun do bench c reps (if full then 8192 else 32)
  controls reps
