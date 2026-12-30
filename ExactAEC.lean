import ExactKernel
import AEC
import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option warningAsError true

namespace AEC.Exact

theorem approx_eq (q : ℚ) : approx q = Rat.sqrt q := rfl

theorem search_sound {m : Quad} {x : Coord} (h : search m = some x) :
    mul m x x = gen := by
  simp only [search] at h
  split at h
  · cases h
    assumption
  · split at h
    · cases h
      assumption
    · contradiction

private theorem trial_passes (m : Quad) (r b : ℚ) (hn : r*r = m.n)
    (hb : b*b*(2*r + m.t) = 1) : mul m (trial m r) (trial m r) = gen := by
  have hd : 2*r + m.t ≠ 0 := by
    intro h
    simp [h] at hb
  have he : Rat.sqrt ((2*r + m.t)⁻¹) * Rat.sqrt ((2*r + m.t)⁻¹) = (2*r + m.t)⁻¹ :=
    (Rat.exists_mul_self _).mp ⟨b, eq_inv_of_mul_eq_one_left hb⟩
  apply Prod.ext
  · simp only [mul, trial, approx_eq, one_div, gen, ← hn]
    ring
  · simp only [mul, trial, approx_eq, one_div, gen]
    let u := Rat.sqrt ((2*r + m.t)⁻¹)
    change r*u*u + u*(r*u) + m.t*u*u = 1
    rw [show r*u*u + u*(r*u) + m.t*u*u = u*u*(2*r + m.t) by ring]
    exact (congrArg (· * (2*r + m.t)) he).trans (inv_mul_cancel₀ hd)

theorem search_complete (m : Quad) (x : Coord) (h : mul m x x = gen) :
    ∃ y, search m = some y := by
  obtain ⟨a,b⟩ := x
  have h₀ := congrArg Prod.fst h
  have h₁ := congrArg Prod.snd h
  simp only [mul, gen] at h₀ h₁
  have hb : b ≠ 0 := by
    intro e
    simp [e] at h₁
  have hr : a/b*(a/b) = m.n := by
    field_simp
    linear_combination h₀
  have he : b*b*(2*(a/b) + m.t) = 1 := by
    field_simp
    linear_combination h₁
  have good := trial_passes m (a/b) b hr he
  have hs := (Rat.exists_mul_self m.n).mp ⟨a/b,hr⟩
  have sign : a/b = Rat.sqrt m.n ∨ a/b = -Rat.sqrt m.n :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [sq] using hr.trans hs.symm)
  rcases sign with e | e <;> rw [e] at good
  · simp [search, approx_eq, good]
  · simp only [search, approx_eq, good, ↓reduceIte]
    split <;> exact ⟨_, rfl⟩

theorem search_none_iff (m : Quad) :
    search m = none ↔ ¬ ∃ x, mul m x x = gen := by
  constructor
  · rintro h ⟨x,hx⟩
    obtain ⟨y,hy⟩ := search_complete m x hx
    simp [h] at hy
  · intro h
    cases e : search m with
    | none => rfl
    | some x => exact (h ⟨x, search_sound e⟩).elim

theorem solve_root_iff (m : Quad) (x : Coord) :
    solve m = .root x ↔ valid m = true ∧ search m = some x := by
  cases h : search m <;> cases v : valid m <;> simp [solve, h, v]

theorem solve_absent_iff (m : Quad) :
    solve m = .absent ↔ valid m = true ∧ ¬ ∃ x, mul m x x = gen := by
  rw [← search_none_iff]
  cases h : search m <;> cases v : valid m <;> simp [solve, h, v]

theorem solve_invalid_iff (m : Quad) : solve m = .invalid ↔ valid m = false := by
  cases h : search m <;> cases v : valid m <;> simp [solve, h, v]

/-- A total specification. Every successful result has a witness among two probes. -/
theorem terminates (m : Quad) :
    (solve m = .invalid ∧ valid m = false) ∨
    (solve m = .absent ∧ valid m = true ∧ ¬ ∃ x, mul m x x = gen) ∨
    ∃ x, solve m = .root x ∧ valid m = true ∧ mul m x x = gen ∧
      (x = trial m (approx m.n) ∨ x = trial m (-approx m.n)) := by
  cases h : solve m with
  | invalid => exact .inl ⟨rfl, (solve_invalid_iff _).mp h⟩
  | absent => exact .inr (.inl ⟨rfl, (solve_absent_iff _).mp h⟩)
  | root x =>
    obtain ⟨v,hx⟩ := (solve_root_iff _ _).mp h
    refine .inr (.inr ⟨x,rfl,v,search_sound hx,?_⟩)
    simp only [search] at hx
    split at hx
    · exact .inl (Option.some.inj hx).symm
    · split at hx
      · exact .inr (Option.some.inj hx).symm
      · contradiction

def problem : Problem where
  Code := Quad
  WF m := valid m = true ∧ ∃ x, mul m x x = gen
  Witness _ := Coord
  Eligible m x := mul m.val x x = gen
  Forbidden _ _ := False
  Evidence _ _ := Unit
  verify m x _ := decide (mul m.val x x = gen)
  verify_sound _ _ _ h := ⟨of_decide_eq_true h, id⟩

private theorem isSome (b : problem.Input) : (search b.val).isSome = true := by
  obtain ⟨x,hx⟩ := b.property.2
  obtain ⟨y,hy⟩ := search_complete b.val x hx
  simp [hy]

def pick (b : problem.Input) : Coord := (search b.val).get (isSome b)

theorem pick_spec (b : problem.Input) : search b.val = some (pick b) :=
  (Option.some_get (isSome b)).symm

/-- The grade fixes the deterministic rule, including the tie break. -/
def selector : Solution problem (fun f => ∀ b, search b.val = some (f b)) where
  rule := pick
  admissible := pick_spec
  certificates b := ⟨(), decide_eq_true (search_sound (pick_spec b))⟩

end AEC.Exact

#print axioms AEC.Exact.approx_eq
#print axioms AEC.Exact.search_sound
#print axioms AEC.Exact.trial_passes
#print axioms AEC.Exact.search_complete
#print axioms AEC.Exact.search_none_iff
#print axioms AEC.Exact.solve_root_iff
#print axioms AEC.Exact.solve_absent_iff
#print axioms AEC.Exact.solve_invalid_iff
#print axioms AEC.Exact.terminates
#print axioms AEC.Exact.problem
#print axioms AEC.Exact.isSome
#print axioms AEC.Exact.pick
#print axioms AEC.Exact.pick_spec
#print axioms AEC.Exact.selector
