import Coverage
import Mathlib.FieldTheory.PrimitiveElement

set_option warningAsError true

namespace AEC.RootCert
open Polynomial ComplexCase

variable {z w : ℂ}

theorem conjugate_mem (hz : IsAlgebraic ℚ z) (e : ℂ ≃+* ℂ) :
    e z ∈ ((minpoly ℚ z).map (algebraMap ℚ ℂ)).roots := by
  have hn : ((minpoly ℚ z).map (algebraMap ℚ ℂ)) ≠ 0 :=
    ((minpoly.monic hz.isIntegral).map _).ne_zero
  rw [mem_roots hn, IsRoot.def, eval_map_algebraMap]
  have he := val_map e z (minpoly ℚ z).coeffList.reverse
  simpa only [val, ofCoeffList_reverse_coeffList, minpoly.aeval, map_zero] using he.symm

theorem fixed_in_simple {t : ℂ} (hw : IsAlgebraic ℚ w)
    (fix : ∀ e : ℂ ≃+* ℂ, e t = t → e w = w) : w ∈ GeneratedField t := by
  obtain ⟨x,hx⟩ := algebraic_fixed_mem_range (hw.tower_top (GeneratedField t)) (fun e he =>
    fix e (he ⟨t, IntermediateField.mem_adjoin_simple_self ℚ t⟩))
  change (x : ℂ) = w at hx
  exact hx ▸ x.property

/-- Avoid collisions between distinct conjugate pairs. The coefficient of w stays one. -/
theorem primitive_shift (hz : IsAlgebraic ℚ z) (hw : IsAlgebraic ℚ w) :
    ∃ c : ℚ, z ∈ GeneratedField (w + c * z) ∧ w ∈ GeneratedField (w + c * z) := by
  obtain ⟨c,hc⟩ := Field.primitive_element_inf_aux_exists_c
    (algebraMap ℚ ℂ) w z (minpoly ℚ w) (minpoly ℚ z)
  have fix : ∀ e : ℂ ≃+* ℂ, e (w + c * z) = w + c * z → e z = z ∧ e w = w := by
    intro e he
    rw [map_add, map_mul, map_ratCast] at he
    have hz' : e z = z := by
      by_contra hn
      apply hc (e w) (conjugate_mem hw e) (e z) (conjugate_mem hz e)
      rw [div_eq_iff (sub_ne_zero.mpr hn)]
      change -(e w - w) = (c : ℂ) * (e z - z)
      linear_combination -he
    exact ⟨hz', by rw [hz'] at he; exact add_right_cancel he⟩
  exact ⟨c, fixed_in_simple hz (fun e he => (fix e he).1),
    fixed_in_simple hw (fun e he => (fix e he).2)⟩

theorem primitive_shift_eq (hz : IsAlgebraic ℚ z) (hw : IsAlgebraic ℚ w) :
    ∃ c : ℚ, GeneratedField (w + c * z) = GeneratedField w ⊔ GeneratedField z := by
  obtain ⟨c,hz',hw'⟩ := primitive_shift hz hw
  let L := GeneratedField w ⊔ GeneratedField z
  have mw : w ∈ L := IntermediateField.adjoin_simple_le_iff.mp
    (show GeneratedField w ≤ L from le_sup_left)
  have mz : z ∈ L := IntermediateField.adjoin_simple_le_iff.mp
    (show GeneratedField z ≤ L from le_sup_right)
  exact ⟨c,le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr
    (L.add_mem mw (L.mul_mem (by simp) mz))) (sup_le
      (IntermediateField.adjoin_simple_le_iff.mpr hw')
      (IntermediateField.adjoin_simple_le_iff.mpr hz'))⟩

theorem strict_degree {t : ℂ} (hz : IsAlgebraic ℚ z) (ht : IsAlgebraic ℚ t)
    (hz' : z ∈ GeneratedField t) (hw' : w ∈ GeneratedField t)
    (out : w ∉ GeneratedField z) :
    (minpoly ℚ z).natDegree < (minpoly ℚ t).natDegree := by
  have : FiniteDimensional ℚ (GeneratedField t) :=
    IntermediateField.adjoin.finiteDimensional ht.isIntegral
  have hle : GeneratedField z ≤ GeneratedField t :=
    IntermediateField.adjoin_simple_le_iff.mpr hz'
  apply lt_of_not_ge
  intro h
  have rank : Module.finrank ℚ (GeneratedField t) ≤ Module.finrank ℚ (GeneratedField z) := by
    unfold GeneratedField
    rw [IntermediateField.adjoin.finrank ht.isIntegral, IntermediateField.adjoin.finrank hz.isIntegral]
    exact h
  have eq := IntermediateField.eq_of_le_of_finrank_le hle rank
  exact out (eq.symm ▸ hw')

theorem shift_algebraic {E : Type} [Field E] [CharZero E] {x y : E}
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) (c : ℚ) :
    IsAlgebraic ℚ (x + (c : E) * y) := by
  have hc : IsAlgebraic ℚ (c : E) := isAlgebraic_ratCast ℚ c
  exact hx.add (hc.mul hy)

theorem shift_degree (hz : IsAlgebraic ℚ z) (hw : IsAlgebraic ℚ w)
    (out : w ∉ GeneratedField z) :
    ∃ c : ℚ, IsAlgebraic ℚ (w + c * z) ∧
      (minpoly ℚ z).natDegree < (minpoly ℚ (w + c * z)).natDegree := by
  obtain ⟨c,hz',hw'⟩ := primitive_shift hz hw
  have ht : IsAlgebraic ℚ (w + c * z) := shift_algebraic hw hz c
  exact ⟨c,ht,strict_degree (t := w + (c : ℂ) * z) (w := w) hz ht hz' hw' out⟩

end AEC.RootCert

#print axioms AEC.RootCert.conjugate_mem
#print axioms AEC.RootCert.fixed_in_simple
#print axioms AEC.RootCert.primitive_shift
#print axioms AEC.RootCert.primitive_shift_eq
#print axioms AEC.RootCert.strict_degree
#print axioms AEC.RootCert.shift_algebraic
#print axioms AEC.RootCert.shift_degree
