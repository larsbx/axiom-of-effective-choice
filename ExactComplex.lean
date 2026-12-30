import ComplexAEC
import ExactAEC
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.Real.Sqrt

set_option warningAsError true

namespace AEC.Exact
open Polynomial ComplexCase

noncomputable def poly (m : Quad) : ℚ[X] := X^2 - (C m.t * X - C m.n)

def Models (m : Quad) (z : ℂ) : Prop := z^2 = (m.t : ℂ)*z - m.n

noncomputable def atZ (z : ℂ) (x : Coord) : ℂ := (x.1 : ℂ) + (x.2 : ℂ)*z

variable {m : Quad} {z w : ℂ}

theorem poly_monic (m : Quad) : (poly m).Monic := by
  apply monic_X_pow_sub
  exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt
    (lt_of_le_of_lt (degree_C_mul_X_le _) (by norm_num))
    (lt_of_le_of_lt degree_C_le (by norm_num)))

theorem poly_degree (m : Quad) : (poly m).natDegree = 2 := by
  rw [show poly m = C (1 : ℚ)*X^2 + C (-m.t)*X + C m.n by
    simp only [poly, map_one, map_neg]; ring]
  exact natDegree_quadratic one_ne_zero

theorem no_rat (v : valid m = true) (q : ℚ) : q^2 ≠ m.t*q - m.n := by
  intro h
  simp only [valid, decide_eq_true_eq] at v
  rw [approx_eq] at v
  apply v
  apply (Rat.exists_mul_self _).mp
  refine ⟨2*q - m.t, ?_⟩
  linear_combination 4*h

theorem poly_irreducible (v : valid m = true) : Irreducible (poly m) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [poly_degree]; decide
  · intro q
    simpa [Polynomial.IsRoot.def, poly, sub_eq_zero] using no_rat v q

theorem valid_iff (m : Quad) : valid m = true ↔ Irreducible (poly m) := by
  refine ⟨poly_irreducible, fun hi => ?_⟩
  have hzero := (irreducible_iff_roots_eq_zero_of_degree_le_three
    (show 2 ≤ (poly m).natDegree by rw [poly_degree])
    (show (poly m).natDegree ≤ 3 by rw [poly_degree]; decide)).mp hi
  simp only [valid, decide_eq_true_eq]
  rw [approx_eq]
  intro h
  let d := Rat.sqrt (m.t*m.t - 4*m.n)
  have hd : d*d = m.t*m.t - 4*m.n := h
  have hr : ((m.t+d)/2) ∈ (poly m).roots := by
    apply (mem_roots (poly_monic m).ne_zero).mpr
    simp only [IsRoot.def, poly, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    linear_combination hd / 4
  simp [hzero] at hr

theorem aeval_zero (hz : Models m z) : aeval z (poly m) = 0 := by
  simpa [Models, poly, sub_eq_zero] using hz

theorem minimal (v : valid m = true) (hz : Models m z) :
    poly m = minpoly ℚ z :=
  minpoly.eq_of_irreducible_of_monic (poly_irreducible v) (aeval_zero hz) (poly_monic m)

theorem models_map (e : ℂ ≃+* ℂ) (hz : Models m z) : Models m (e z) := by
  unfold Models at *
  simpa using congrArg e hz

theorem atZ_map (e : ℂ ≃+* ℂ) (z : ℂ) (x : Coord) :
    e (atZ z x) = atZ (e z) x := by simp [atZ]

theorem atZ_mem (z : ℂ) (x : Coord) : atZ z x ∈ GeneratedField z := by
  have rat (r : ℚ) : (r : ℂ) ∈ GeneratedField z := by
    simp
  exact (GeneratedField z).add_mem (rat x.1) ((GeneratedField z).mul_mem (rat x.2)
    (IntermediateField.mem_adjoin_simple_self ℚ z))

theorem atZ_mul (hz : Models m z) (x y : Coord) :
    atZ z (mul m x y) = atZ z x * atZ z y := by
  simp only [atZ, mul]
  push_cast
  unfold Models at hz
  linear_combination - (x.2 : ℂ)*y.2*hz

theorem atZ_injective (v : valid m = true) (hz : Models m z) :
    Function.Injective (atZ z) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [atZ] at h
  by_cases he : b = d
  · subst d
    have hac : a = c := Rat.cast_injective (α := ℂ) (add_right_cancel h)
    rw [hac]
  · have hd : (b : ℂ) - d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
    have eq : z = (((c-a)/(b-d) : ℚ) : ℂ) := by
      push_cast
      apply (eq_div_iff hd).mpr
      linear_combination h
    unfold Models at hz
    rw [eq] at hz
    exact (no_rat v ((c-a)/(b-d)) (by exact_mod_cast hz)).elim

theorem coordinates (hz : Models m z) (hw : w ∈ GeneratedField z) :
    ∃ x, atZ z x = w := by
  have alg : IsAlgebraic ℚ z := ⟨poly m, (poly_monic m).ne_zero, aeval_zero hz⟩
  change w ∈ (GeneratedField z).toSubalgebra at hw
  rw [GeneratedField, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic alg] at hw
  induction hw using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl : y = z := hy
    exact ⟨gen, by simp [atZ, gen]⟩
  | algebraMap r => exact ⟨(r,0), by simp [atZ]⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨(x.1+y.1,x.2+y.2), by simp [atZ]; ring⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨mul m x y, atZ_mul hz x y⟩

theorem sound (hz : Models m z) {x : Coord} (h : solve m = .root x) :
    atZ z x ^ 2 = z ∧ ∀ e : ℂ ≃+* ℂ, e z = z → e (atZ z x) = atZ z x := by
  refine ⟨?_, fun e he => (atZ_map e z x).trans (by rw [he])⟩
  rw [sq, ← atZ_mul hz, search_sound ((solve_root_iff _ _).mp h).2]
  simp [atZ, gen]

theorem absent_iff (v : valid m = true) (hz : Models m z) :
    solve m = .absent ↔ ¬ Admissible z := by
  rw [solve_absent_iff, and_iff_right v]
  apply not_congr
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨atZ z x, atZ_mem z x, ?_⟩
    rw [sq, ← atZ_mul hz, hx]
    simp [gen, atZ]
  · rintro ⟨w,hw,hs⟩
    obtain ⟨x,rfl⟩ := coordinates hz hw
    refine ⟨x, atZ_injective v hz ?_⟩
    rw [atZ_mul hz, ← sq, hs]
    simp [gen, atZ]

/-- The same complex input cannot acquire two different accepted codes. -/
theorem code_unique {m' : Quad} (v : valid m = true)
    (hz : Models m z) (hz' : Models m' z) : m = m' := by
  have h : atZ z (-m.n,m.t) = atZ z (-m'.n,m'.t) := by
    simp only [atZ, Rat.cast_neg]
    rw [add_comm, ← sub_eq_add_neg, add_comm (-(m'.n : ℂ)), ← sub_eq_add_neg]
    exact hz.symm.trans hz'
  have e := atZ_injective v hz h
  simp only [Prod.mk.injEq, neg_inj] at e
  cases m
  cases m'
  simp_all only

/-- Only the interpretation of an output code uses complex arithmetic. -/
noncomputable def interpret (m : Quad) (z : ℂ) := (search m).map (atZ z)

theorem natural {m' : Quad} (v : valid m = true) (hz : Models m z)
    (e : ℂ ≃+* ℂ) (hw : Models m' (e z)) :
    (interpret m z).map e = interpret m' (e z) := by
  rw [← code_unique v (models_map e hz) hw]
  unfold interpret
  cases search m <;> simp [atZ_map]

theorem complete (v : valid m = true) (hz : Models m z) :
    (∃ x, solve m = .root x) ↔
      ∃ w : ℂ, w^2 = z ∧ ∀ e : ℂ ≃+* ℂ, e z = z → e w = w := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_, sound hz hx⟩
  · intro h
    cases hs : search m with
    | some x => exact ⟨x, (solve_root_iff m x).mpr ⟨v,hs⟩⟩
    | none =>
      have fail := (solve_absent_iff m).mpr ⟨v, (search_none_iff m).mp hs⟩
      exact ((absent_iff v hz).mp fail ((fixed_root_exists_iff z).mp h)).elim

theorem positive_model (s : ℂ) (hs : s^2 = 2) :
    Models ⟨6,1⟩ (3+2*s) := by
  norm_num [Models]
  linear_combination 4*hs

theorem positive_value (s : ℂ) (hs : s^2 = 2) :
    interpret ⟨6,1⟩ (3+2*s) = some (1+s) ∧ (1+s)^2 = 3+2*s := by
  have hx := ((solve_root_iff _ _).mp positive).2
  constructor
  · rw [interpret, hx, Option.map_some]
    congr 1
    norm_num [atZ]
    ring
  · linear_combination hs

theorem negative_value (s : ℂ) (hs : s^2 = 2) :
    ¬ ∃ w : ℂ, w^2 = s ∧ ∀ e : ℂ ≃+* ℂ, e s = s → e w = w := by
  have hz : Models ⟨0,-2⟩ s := by simpa [Models] using hs
  rw [fixed_root_exists_iff]
  exact (absent_iff ((solve_absent_iff _).mp negative).1 hz).mp negative

theorem sqrt_two_cases :
    let s : ℂ := (Real.sqrt 2 : ℝ)
    interpret ⟨6,1⟩ (3+2*s) = some (1+s) ∧ (1+s)^2 = 3+2*s ∧
      ¬ ∃ w : ℂ, w^2 = s ∧ ∀ e : ℂ ≃+* ℂ, e s = s → e w = w := by
  intro s
  have hs : s^2 = 2 := by
    dsimp [s]
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  exact ⟨(positive_value s hs).1, (positive_value s hs).2, negative_value s hs⟩

end AEC.Exact

#print axioms AEC.Exact.poly
#print axioms AEC.Exact.Models
#print axioms AEC.Exact.atZ
#print axioms AEC.Exact.poly_monic
#print axioms AEC.Exact.poly_degree
#print axioms AEC.Exact.no_rat
#print axioms AEC.Exact.poly_irreducible
#print axioms AEC.Exact.valid_iff
#print axioms AEC.Exact.aeval_zero
#print axioms AEC.Exact.minimal
#print axioms AEC.Exact.models_map
#print axioms AEC.Exact.atZ_map
#print axioms AEC.Exact.atZ_mem
#print axioms AEC.Exact.atZ_mul
#print axioms AEC.Exact.atZ_injective
#print axioms AEC.Exact.coordinates
#print axioms AEC.Exact.sound
#print axioms AEC.Exact.absent_iff
#print axioms AEC.Exact.code_unique
#print axioms AEC.Exact.interpret
#print axioms AEC.Exact.natural
#print axioms AEC.Exact.complete
#print axioms AEC.Exact.positive_model
#print axioms AEC.Exact.positive_value
#print axioms AEC.Exact.negative_value
#print axioms AEC.Exact.sqrt_two_cases
