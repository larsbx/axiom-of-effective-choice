import Work
import FastControls

set_option warningAsError true
open AEC.RootCert

structure Stress where
  name : String
  low : Code
  valid : Valid low
  p : Equation
  found : Bool
  compare : Bool := true

def powerOf (p : Equation) (n : ℕ) := (List.replicate n p).foldl emul [[1]]
def distinct (n : ℕ) : Equation :=
  (List.range n).foldl (fun r i => emul r [[-(i:ℚ)-2,-1],[1]]) [[1]]

def suite : List Stress :=
  let two := fun name p found => Stress.mk name [-2,0] Tests.valid_two p found true
  [two "linear-16" (powerOf [[-101,-3],[1]] 16) true,
   two "nonmonic-14" (powerOf [[-1,1],[0,1]] 14) true,
   ⟨"cubic-base-12",[-2,0,0],Fast.Tests.valid_cubic,powerOf [[-2,-1],[1]] 12,true,true⟩,
   two "fourth-8" (powerOf [[0,-1],[],[1]] 8) false,
   two "sixth-4" (powerOf [[0,-1],[],[],[1]] 4) false,
   two "distinct-10" (distinct 10) true,
   ⟨"degree-16",[-2,0],Tests.valid_two,List.replicate 1 [0,-1] ++
      List.replicate 15 [] ++ [[1]],false,false⟩,
   ⟨"degree-32",[-2,0],Tests.valid_two,[[0,-1]] ++
      List.replicate 31 [] ++ [[1]],false,false⟩]

def validate (t : Stress) (e : Option ProofCode) : IO Unit := do
  unless e.isSome == t.found do throw <| IO.userError s!"wrong verdict for {t.name}"
  if let some c := e then
    unless check (monicCode t.low) t.p c do throw <| IO.userError "invalid root"

@[noinline] def timeCase (t : Stress) (old : Bool) : IO ℕ := do
  let start ← IO.monoNanosNow
  let v := if old then Adaptive.select t.low t.p t.valid else Radix.select t.low t.p t.valid
  let stop ← IO.monoNanosNow
  validate t v
  return stop - start

def median (xs : List ℕ) := (xs.mergeSort (· ≤ ·)).getD (xs.length / 2) 0

def runCase (t : Stress) (reps : ℕ) : IO Unit := do
  let some d := Radix.direct t.low t.p | throw <| IO.userError s!"direct miss {t.name}"
  unless Radix.validDirect t.low t.p d do throw <| IO.userError "rejected proposal"
  if let .inr g := d then
    if verifyCover t.low t.p [] {g with multiplier := []} then
      throw <| IO.userError "missing multiplier"
  if t.compare then
    let some a := (List.range 3).findSome? (Adaptive.round t.low t.p)
      | throw <| IO.userError s!"adaptive missed preflight {t.name}"
    unless accepts t.low t.p a do throw <| IO.userError "baseline invalid"
    validate t (result t.low t.p a)
  let mut times := []
  let mut old := []
  for i in [:reps] do
    if t.compare && i%2 == 0 then old := (← timeCase t true) :: old
    times := (← timeCase t false) :: times
    if t.compare && i%2 != 0 then old := (← timeCase t true) :: old
  let verdict := if t.found then "found" else "absent"
  let prev := if t.compare then toString (median old) else "unmeasured"
  IO.println s!"{t.name},{verdict},{median times},{prev}"


/-- Force the digit and elimination route, even if a quick certificate exists. -/
@[noinline] def exactCase (low : Code) (p : Equation) (expected : Bool) : IO ℕ := do
  let start ← IO.monoNanosNow
  let cs := Radix.stage low p 3
  let stop ← IO.monoNanosNow
  let some menu := cs | throw <| IO.userError "no solved batch"
  unless (scan (monicCode low) p menu).isSome == expected &&
      menu.all (check (monicCode low) p) do throw <| IO.userError "bad elimination result"
  return stop - start

def exercise (reps : ℕ) : IO Unit := do
  for (name,low,p,found) in [("digit-linear",[-2,0],[[0,-1],[1]],true),
      ("digit-outside",[0],[[1],[],[1]],false)] do
    let _ ← exactCase low p found
    let mut ns := []
    for _ in [:reps] do ns := (← exactCase low p found) :: ns
    let verdict := if found then "found" else "absent"
    IO.println s!"{name},{verdict},{median ns},unmeasured"

def main (args : List String) : IO Unit := do
  let full := args == ["--bench"]
  unless full || args.isEmpty do throw <| IO.userError "usage: RadixBench.lean [--bench]"
  IO.println "case,verdict,radix_ns,adaptive_ns"
  for t in suite do runCase t (if full then 5 else 1)
  exercise (if full then 5 else 1)
