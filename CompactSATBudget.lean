import CompactSATTime
import CompactSATGrades

/-! All-input resource grade for the existing capped producer, plus two sharpness controls. -/
set_option warningAsError true

namespace AEC.Complexity.SAT.Binary.Compact

def widthBudget (n cap : Nat) : Nat := max n (digits (2 * cap)) + 1

theorem width_budget {bs : Bits} {n k cap : Nat} (small : bs.length ≤ n) (ok : k ≤ cap) :
    finalWidth bs k ≤ widthBudget n cap := by
  let m := max n (digits (2 * cap))
  have a : bs.length ≤ m := Nat.le_trans small (Nat.le_max_left _ _)
  have b : 2 * cap < 2 ^ m := (digits_le _ _).mp (Nat.le_max_right _ _)
  have c := Nat.lt_of_lt_of_le (value_bound bs) (Nat.pow_le_pow_right (by decide) a)
  change max _ _ ≤ m + 1
  refine Nat.max_le.mpr ⟨by omega, (digits_le _ _).mpr ?_⟩
  rw [Nat.pow_succ]
  omega

theorem width_growth (bs : Bits) (k : Nat) : finalWidth bs k ≤ bs.length + 2 * k := by
  have h := (fresh_width bs (List.replicate k ())).1
  rwa [fresh_width_exact, List.length_replicate] at h

theorem wire_budget {bs : Bits} {s n k cap : Nat} (small : bs.length ≤ n) (ok : k ≤ cap) :
    wireLength s bs k ≤ s + 20 * k + 8 * cap * widthBudget n cap := by
  have scale := Nat.mul_le_mul (Nat.mul_le_mul_left 8 ok) (width_budget small ok)
  have growth := width_growth bs k
  have h := (wire_bounds s bs k).2
  omega

/-- This grade uses only the compact input size and the program's cap. -/
def compactCost (cap n : Nat) : Nat :=
  n * (n + 2) + 3 * n + 49 * cap + 8 * cap * widthBudget n cap + 14

theorem compact_time (cap : Nat) (x : Request) :
    (bounded cap x).time ≤ compactCost cap x.size := by
  have n : x.size = x.input.length + x.pairs.length := rfl
  have s : x.input.length ≤ x.size := by omega
  unfold compactCost
  by_cases ok : value x.pairs ≤ cap
  · have a := admitted_time (x := x) ok
    have prep : (bounded cap x).time ≤ (expand x).time + 5 * value x.pairs +
        x.pairs.length + 6 := by split at a <;> omega
    cases h : (expand x).output with
    | none =>
      have t := invalid_time h
      have := Nat.mul_le_mul s (Nat.add_le_add_right s 2)
      omega
    | some out =>
      cases hp : (parse x.input).output with
      | none => simp [expand, pad, hp] at h
      | some f =>
        have sz := parse_size hp
        have count := Nat.le_trans (count_width_le_size f) (Nat.le_trans (Nat.le_of_eq sz) s)
        have body := Nat.le_trans (cnfSize_le_size f) (Nat.le_trans (Nat.le_of_eq sz) s)
        have v := Nat.le_trans (validate_time f)
          (Nat.mul_le_mul body (Nat.add_le_add_right count 2))
        have upper := wire_budget (s := x.input.length) count ok
        rw [← expand_exact hp h] at upper
        have t := (expand_cost hp h).2
        have w := ones_le f.count
        have len : f.clauses.length ≤ cnfSize f.clauses := Clock.list_length_le_size _ _
        have p := parse_time x.input
        simp only [Formula.size, wordSize_eq] at sz
        omega
  · have := refusal_linear (x := x) (show cap < value x.pairs by omega)
    omega

def compactUniform (cap : Nat) :=
  certified (bounded cap) (compactCost cap) (compact_time cap) (bounded_length cap)

/-- The full capped clock has the same growth as the emitted wire on the
exponential family, even when the cap is much larger than the request. -/
theorem spike_time (m cap : Nat) (ok : 2 ^ m ≤ cap) :
    let size := 8 * 2 ^ m * (m + 2) + 2 * m + 10
    m + 1 + size ≤ (bounded cap (spike m)).time ∧
      (bounded cap (spike m)).time ≤ m + 1 + 4 * size + 14 := by
  obtain ⟨out, h, len⟩ := spike_length m
  have hp : (parse (spike m).input).output = some ⟨[], []⟩ := parse_roundtrip _
  have a : value (spike m).pairs ≤ cap := by rw [(spike_spec m).2.1]; exact ok
  have b := bounded_tight hp h a
  have r : (spike m).pairs.length = m + 1 := by
    simp only [spike, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  rw [len, r] at b
  exact b

/-- One clause, repeated references to variable zero, and a wide count of one. -/
def wide (m : Nat) : Formula :=
  ⟨true :: List.replicate m false, [List.replicate m ([], true)]⟩

theorem wide_clause (m : Nat) :
    clauseSize (List.replicate m ([], true)) = 3 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, clauseSize, Clock.listSize, literalSize,
      wordSize_eq, List.length_nil] at ih ⊢
    omega

theorem wide_spec (m : Nat) :
    (wide m).size = 5 * m + 6 ∧ (validate (wide m)).output = true ∧
      comparisonWork (wide m) = m * (m + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Formula.size, wide, wordSize_eq, List.length_cons, List.length_replicate,
      cnfSize, Clock.listSize, wide_clause]
    omega
  · simp only [validate, Clock.scan_all, List.all_eq_true, wide, List.mem_singleton]
    intro c hc
    subst c
    intro l hl
    have e : l = ([], true) := (List.mem_replicate.mp hl).2
    subst l
    apply (lessWith_output _ _ _).mpr
    left
    simp only [value, Bool.toNat_true]
    omega
  · simp only [comparisonWork, literals, wide, List.length_cons, List.length_replicate,
      Nat.add_zero]

/-- Output alone cannot bound this implementation's time, even with zero pairs. -/
theorem validation_control (m : Nat) :
    let x : Request := ⟨(writeFormula (wide m) []).output, []⟩
    (expand x).output = some x.input ∧ x.input.length = 5 * m + 6 ∧
      m * (m + 1) + x.input.length ≤ (bounded 0 x).time := by
  let x : Request := ⟨(writeFormula (wide m) []).output, []⟩
  obtain ⟨sz, v, work⟩ := wide_spec m
  have hp : (parse x.input).output = some (wide m) := parse_roundtrip _
  have h : (expand x).output = some x.input := by
    simp only [expand, pad, hp, padTree, v, ite_true, construct,
      (Clock.appendTimed_spec _ _).1]
    change some (writeFormula ⟨(wide m).count, (wide m).clauses ++ []⟩ []).output = _
    rw [List.append_nil]
  have t := (bounded_tight hp h (show value x.pairs ≤ 0 from Nat.le_refl _)).1
  rw [work, show x.pairs.length = 0 from rfl, Nat.zero_add] at t
  exact ⟨h, (parse_size hp).symm.trans sz, t⟩

end AEC.Complexity.SAT.Binary.Compact

#print axioms AEC.Complexity.SAT.Binary.Compact.widthBudget
#print axioms AEC.Complexity.SAT.Binary.Compact.width_budget
#print axioms AEC.Complexity.SAT.Binary.Compact.width_growth
#print axioms AEC.Complexity.SAT.Binary.Compact.wire_budget
#print axioms AEC.Complexity.SAT.Binary.Compact.compactCost
#print axioms AEC.Complexity.SAT.Binary.Compact.compact_time
#print axioms AEC.Complexity.SAT.Binary.Compact.compactUniform
#print axioms AEC.Complexity.SAT.Binary.Compact.spike_time
#print axioms AEC.Complexity.SAT.Binary.Compact.wide
#print axioms AEC.Complexity.SAT.Binary.Compact.wide_clause
#print axioms AEC.Complexity.SAT.Binary.Compact.wide_spec
#print axioms AEC.Complexity.SAT.Binary.Compact.validation_control
