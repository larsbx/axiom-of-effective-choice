import LinearSATGrades

/-! Executable differential checks against the original validator and capped producer. -/
set_option warningAsError true
open AEC.Complexity.SAT.Binary AEC.Complexity.SAT.Binary.Compact

private def words : Nat → List Bits
  | 0 => [[]]
  | n + 1 => [] :: (words n).flatMap (fun bs => [false :: bs, true :: bs])

def main : IO Unit := do
  let mut comparisons := 0
  for count in words 5 do
    for index in words 5 do
      let f : Formula := ⟨count, [[(index, true)], [(index, false)]]⟩
      let v := Linear.validate f
      unless v.output == (validate f).output && v.time ≤ f.size && f.size ≤ 2 * v.time do
        throw (IO.userError s!"count {count}, index {index}")
      comparisons := comparisons + 1
  let mut passed := 0
  let mut refused := 0
  let mut invalid := 0
  let extra : List Formula := [wide 4, ⟨[true], [[([true], false)]]⟩,
    ⟨[false, false], [[]]⟩, ⟨[true, true], [[([], true), ([false, true], false)]]⟩]
  for src in words 6 ++ extra.map (fun f => (writeFormula f []).output) do
    for req in words 3 do
      let x : Request := ⟨src, req⟩
      for limit in words 3 do
        let cap := (Linear.prepare limit).output
        let run := Linear.bounded cap x
        let b := value limit
        unless run.output == (bounded b x).output && run.time ≤ Linear.timeBudget b x.size &&
            run.output.length ≤ Linear.responseBudget b x.size do
          throw (IO.userError s!"source {src}, request {req}, cap {limit}")
        match run.output with
        | [false] =>
          unless b < value req && run.time == req.length + 3 do throw (IO.userError "overflow")
          refused := refused + 1
        | [true, false] =>
          unless run.time ≤ req.length + 2 * src.length + 8 do throw (IO.userError "invalid")
          invalid := invalid + 1
        | true :: true :: out =>
          unless 3 * req.length + out.length + 4 ≤ run.time &&
              run.time ≤ 3 * req.length + 4 * out.length + 13 do throw (IO.userError "success")
          passed := passed + 1
        | _ => throw (IO.userError "bad tag")
  IO.println s!"validation {comparisons}, padded {passed}, invalid {invalid}, refused {refused}"
  for m in [0, 8, 32, 128, 512] do
    let x : Request := ⟨(writeFormula (wide m) []).output, []⟩
    let old := bounded 0 x
    let fast := Linear.bounded (Linear.prepare []).output x
    unless fast.output == old.output && fast.time ≤ 20 * m + 37 do throw (IO.userError "wide")
    IO.println s!"wide {m}, bits {x.input.length}, original {old.time}, linear {fast.time}"
  let x := spike 128
  let over := Linear.bounded (Linear.prepare [true]).output x
  let bad := Linear.bounded (Linear.prepare x.pairs).output ⟨[true], x.pairs⟩
  unless over.output == [false] && over.time == 132 && bad.output == [true, false] &&
      bad.time ≤ 139 do throw (IO.userError "large request")
  IO.println s!"2^128 pairs, refusal {over.time}, malformed source {bad.time}"
