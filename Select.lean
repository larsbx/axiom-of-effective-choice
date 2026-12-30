import ExactKernel

open AEC.Exact

private def parseRat (s : String) : Option Rat := do
  match s.splitOn "/" with
  | [a] => return (← a.toInt? : Int)
  | [a,b] =>
    let d ← b.toNat?
    guard (d ≠ 0)
    return (← a.toInt? : Int) / (d : Rat)
  | _ => none

/-- Arguments are trace and norm, each an integer or a fraction. -/
def main (args : List String) : IO UInt32 := do
  let [some t, some n] := args.map parseRat
    | IO.eprintln "usage: Select.lean trace norm (integers or a/b, b > 0)"
      return 2
  match solve ⟨t,n⟩ with
  | .invalid =>
    IO.eprintln "invalid (reducible quadratic)"
    return 2
  | .absent => IO.println "absent"
  | .root (a,b) => IO.println s!"root [{a}, {b}]"
  return 0
