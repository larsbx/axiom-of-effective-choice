import LinearSATPadding

/-! AEC charges for the linear producer and controls against the original padder. -/
set_option warningAsError true

namespace AEC.Complexity.SAT.Binary.Compact.Linear

/-- The verifier and the local eligibility judgment depend only on the
response. Production and verification clocks live in the machine and encoding. -/
theorem same_task (cap : Limit) :
    task (bounded cap) = task (Compact.bounded (value cap.bits)) := by
  unfold task
  simp only [bounded_eq]

/-- The cap is part of the program. Only the binary request and source
are counted in the per-run input size. -/
def timeBudget (b n : Nat) : Nat :=
  4 * n + 45 * b + 8 * b * widthBudget n b + 13

def responseBudget (b n : Nat) : Nat :=
  n + 20 * b + 8 * b * widthBudget n b + 2

theorem improves (b n : Nat) :
    timeBudget b n + (n * n + n + 4 * b + 1) = compactCost b n := by
  simp only [timeBudget, compactCost, Nat.mul_add, Nat.mul_two]
  omega

theorem all_inputs (cap : Limit) (x : Request) :
    (bounded cap x).time ≤ timeBudget (value cap.bits) x.size ∧
      (bounded cap x).output.length ≤ responseBudget (value cap.bits) x.size := by
  have n : x.size = x.input.length + x.pairs.length := rfl
  unfold timeBudget responseBudget
  by_cases ok : value x.pairs ≤ value cap.bits
  · cases h : (expand x).output with
    | none =>
      obtain ⟨out, t⟩ := invalid_linear ok h
      rw [out]
      simp only [List.length_cons, List.length_nil]
      omega
    | some out =>
      have old := (expand_eq x).symm.trans h
      cases hp : (parse x.input).output with
      | none => simp [Compact.expand, pad, hp] at old
      | some f =>
        have sz := parse_size hp
        have small := Nat.le_trans (count_width_le_size f) (show f.size ≤ x.size by omega)
        have len := wire_budget (s := x.input.length) small ok
        rw [← expand_exact hp old] at len
        have cost := (expand_cost h).2
        rw [(admitted ok).1, (admitted ok).2, h]
        simp only [reply, List.length_cons]
        omega
  · obtain ⟨out, t⟩ := refusal_exact (cap := cap) (x := x) (by omega)
    rw [out, t]
    simp only [List.length_cons, List.length_nil]
    omega

def evidenceBudget (b : Nat) : EvidenceBudget :=
  ⟨responseBudget b, fun _ => 0, fun n => timeBudget b n + responseBudget b n + 1⟩

def productionBudget (b : Nat) : ProductionBudget :=
  ⟨timeBudget b, fun n => timeBudget b n + responseBudget b n⟩

/-- Even an arbitrarily long bad proposal is compared for at most the
length of the expected wire plus one step. -/
theorem replay_bound (cap : Limit) (x : (task (bounded cap)).Input)
    (z : Proposal (task (bounded cap)) x) :
    (encoding (bounded cap)).verifyTime x z ≤
      (evidenceBudget (value cap.bits)).verify ((encoding (bounded cap)).size x) := by
  obtain ⟨time, len⟩ := all_inputs cap x.val
  have cmp := (same_spec (bounded cap x.val).output z.1).2
  change (bounded cap x.val).time + (same (bounded cap x.val).output z.1).time ≤
    timeBudget (value cap.bits) x.val.size + responseBudget (value cap.bits) x.val.size + 1
  omega

def uniform (cap : Limit) :
    Uniform (encoding (bounded cap)) (machine (bounded cap))
      (evidenceBudget (value cap.bits)) (productionBudget (value cap.bits)) where
  program := ()
  pair x := ⟨(bounded cap x.val).output, (), (same_spec _ _).1.mpr rfl⟩
  emits _ := rfl
  production x := ⟨(all_inputs cap x.val).1,
    Nat.add_le_add (all_inputs cap x.val).1 (all_inputs cap x.val).2⟩
  evidence x := ⟨(all_inputs cap x.val).2, Nat.le_refl _, replay_bound cap x _⟩

/-- The unchanged zero-pair wire that forced quadratic time in #25. -/
theorem wide_control (m : Nat) :
    let x : Request := ⟨(writeFormula (wide m) []).output, []⟩
    let cap := (prepare []).output
    (bounded cap x).output = true :: true :: x.input ∧
    m * (m + 1) + (5 * m + 6) ≤ (Compact.bounded 0 x).time ∧
    (bounded cap x).time ≤ 20 * m + 37 := by
  let x : Request := ⟨(writeFormula (wide m) []).output, []⟩
  let cap := (prepare []).output
  obtain ⟨eq, size, slow⟩ := validation_control m
  have h : (expand x).output = some x.input := (expand_eq x).trans eq
  have ok : value x.pairs ≤ value cap.bits := Nat.le_refl _
  have t := (bounded_tight ok h).2
  have sz : x.input.length = 5 * m + 6 := size
  change _ ∧ _ ∧ (bounded cap x).time ≤ _
  refine ⟨?_, ?_, ?_⟩
  · change (bounded cap x).output = _
    rw [(admitted ok).1, h]
    rfl
  · rw [size] at slow
    exact slow
  · rw [sz, show x.pairs.length = 0 from rfl] at t
    omega

/-- Strict comparison, a count whose only one is high, redundant zeros
on both sides, and zero count with and without a literal. -/
theorem comparison_controls :
    (validate ⟨[false, false, true], [[([true, true], true)]]⟩).output = true ∧
    (validate ⟨[true, false, false], [[([true], true)]]⟩).output = false ∧
    (validate ⟨[true], [[([false, false, false], false)]]⟩).output = true ∧
    (validate ⟨[true], [[([false, true], false)]]⟩).output = false ∧
    (validate ⟨[false], [[([], true)]]⟩).output = false ∧
    (validate ⟨[], [[]]⟩).output = true := by decide

theorem request_controls :
    (bounded (prepare [false, true, false]).output (spike 1)).output =
      (Compact.bounded 2 (spike 1)).output ∧
    (bounded (prepare [true]).output ⟨[true], [false, true]⟩).output = [false] ∧
    (bounded (prepare []).output ⟨[true], [false]⟩).output = [true, false] ∧
    (bounded (prepare []).output ⟨[false, false, true], []⟩).output = [true, false] := by
  refine ⟨bounded_eq _ _, rfl, ?_, ?_⟩
  · rw [bounded_eq, bounded_spec]
    have bad : (parse [true]).output = none := by
      simp [parse, readFormula, readPair, readList, readBit]
    simp [prepare, trim, value, Compact.expand, pad, bad, reply]
  · rw [bounded_eq, bounded_spec]
    have h : (parse [false, false, true]).output = none := by
      have h := binary_controls.2.1
      cases e : (parse [false, false, true]).output <;> simp_all
    simp [prepare, trim, value, Compact.expand, pad, h, reply]

end AEC.Complexity.SAT.Binary.Compact.Linear

#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.same_task
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.timeBudget
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.responseBudget
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.improves
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.all_inputs
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.evidenceBudget
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.productionBudget
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.replay_bound
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.uniform
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.wide_control
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.comparison_controls
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.request_controls
