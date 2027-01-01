import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite controls for the difference between pointwise and shared advice. -/
set_option warningAsError true

namespace AEC.Complexity.FiniteAdvice

open scoped BigOperators

variable {Input Tape : Type*} [DecidableEq Tape]

/-- There is one tape good for every test when the summed bad-tape count
is strictly below the number of available tapes. -/
theorem common_tape (tests : Finset Input) (tapes : Finset Tape)
    (bad : Input → Finset Tape) (budget : (∑ x ∈ tests, (bad x).card) < tapes.card) :
    ∃ t ∈ tapes, ∀ x ∈ tests, t ∉ bad x := by
  classical
  by_contra! fail
  have covered : tapes ⊆ tests.biUnion bad := by
    intro t ht
    exact Finset.mem_biUnion.mpr (fail t ht)
  exact budget.not_ge ((Finset.card_le_card covered).trans Finset.card_biUnion_le)

/-- The uniform per-test estimate used after error amplification. -/
theorem common_tape_of_bound (tests : Finset Input) (tapes : Finset Tape)
    (bad : Input → Finset Tape) (errorCount : ℕ)
    (perTest : ∀ x ∈ tests, (bad x).card ≤ errorCount)
    (budget : tests.card * errorCount < tapes.card) :
    ∃ t ∈ tapes, ∀ x ∈ tests, t ∉ bad x := by
  apply common_tape
  calc
    (∑ x ∈ tests, (bad x).card) ≤ ∑ _x ∈ tests, errorCount := Finset.sum_le_sum perTest
    _ = tests.card * errorCount := Finset.sum_const_nat (fun _ _ => rfl)
    _ < tapes.card := budget

/-- Pointwise good tapes need not agree even in the two-tape model. -/
theorem two_tapes :
    (∀ x : Bool, ∃ t : Bool, t ∉ ({x} : Finset Bool)) ∧
      ¬ (∃ t : Bool, ∀ x : Bool, t ∉ ({x} : Finset Bool)) := by
  refine ⟨fun x => ⟨!x, by cases x <;> decide⟩, ?_⟩
  rintro ⟨t, ht⟩
  exact ht t (Finset.mem_singleton_self t)

/-- Complete a finite query transcript by returning one fixed bit on all unseen tapes. -/
def complete (seen : Finset Tape) (answer : Tape → Bool) (bit : Bool) (t : Tape) : Bool :=
  if t ∈ seen then answer t else bit

def errors (tapes : Finset Tape) (answer : Tape → Bool) (bit : Bool) : Finset Tape :=
  tapes.filter fun t => answer t ≠ bit

theorem complete_on_seen (seen : Finset Tape) (answer : Tape → Bool) (bit : Bool)
    {t : Tape} (ht : t ∈ seen) :
    complete seen answer bit t = answer t := by simp [complete, ht]

theorem errors_complete (seen tapes : Finset Tape) (contained : seen ⊆ tapes)
    (answer : Tape → Bool) (bit : Bool) :
    errors tapes (complete seen answer bit) bit = errors seen answer bit := by
  ext t
  by_cases ht : t ∈ seen
  · simp [errors, complete, ht, contained ht]
  · simp [errors, complete, ht]

/-- A transcript with at most b replies of each kind is compatible with
both correct bits under an error allowance of b. -/
theorem two_completions (seen tapes : Finset Tape) (contained : seen ⊆ tapes)
    (answer : Tape → Bool) (b : ℕ)
    (zero : (errors seen answer true).card ≤ b)
    (one : (errors seen answer false).card ≤ b) :
    ∀ bit : Bool, ∃ f : Tape → Bool, (∀ t ∈ seen, f t = answer t) ∧
      (errors tapes f bit).card ≤ b := by
  intro bit
  refine ⟨complete seen answer bit, fun _ ht => complete_on_seen seen answer bit ht, ?_⟩
  rw [errors_complete seen tapes contained]
  cases bit
  · exact one
  · exact zero

omit [DecidableEq Tape] in
/-- More than twice the error allowance determines the bit uniquely
whenever the observed sample comes from a valid run. -/
theorem unique_bit_on_sample (seen : Finset Tape) (answer : Tape → Bool) (b : ℕ)
    (size : 2 * b < seen.card) (bit₁ bit₂ : Bool)
    (fits₁ : (errors seen answer bit₁).card ≤ b)
    (fits₂ : (errors seen answer bit₂).card ≤ b) :
    bit₁ = bit₂ := by
  have complement : seen.filter (fun t => ¬ answer t ≠ false) = errors seen answer true := by
    ext t
    cases h : answer t <;> simp [errors, h]
  have split := Finset.card_filter_add_card_filter_not (s := seen) (fun t => answer t ≠ false)
  rw [complement] at split
  change (errors seen answer false).card + (errors seen answer true).card = seen.card at split
  cases bit₁ <;> cases bit₂
  · rfl
  · omega
  · omega
  · rfl

end AEC.Complexity.FiniteAdvice

#print axioms AEC.Complexity.FiniteAdvice.common_tape
#print axioms AEC.Complexity.FiniteAdvice.common_tape_of_bound
#print axioms AEC.Complexity.FiniteAdvice.two_tapes
#print axioms AEC.Complexity.FiniteAdvice.complete
#print axioms AEC.Complexity.FiniteAdvice.errors
#print axioms AEC.Complexity.FiniteAdvice.complete_on_seen
#print axioms AEC.Complexity.FiniteAdvice.errors_complete
#print axioms AEC.Complexity.FiniteAdvice.two_completions
#print axioms AEC.Complexity.FiniteAdvice.unique_bit_on_sample
