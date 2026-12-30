import ExactKernel
import ComplexAEC
import Mathlib.Algebra.Polynomial.CoeffList

set_option warningAsError true

namespace AEC.RootCert
open Polynomial ComplexCase

theorem times_spec (p q : Code) :
    ofCoeffList (times p q) = ofCoeffList p * ofCoeffList q := by
  induction p with
  | nil => simp [times]
  | cons a p ih =>
    rw [times, plus, ofCoeffList_zipWithAll_add, ofCoeffList_map_mul,
      ofCoeffList_zero_cons, ih, ofCoeffList_cons, add_mul, mul_assoc]

theorem zero_spec (p : Code) :
    p.all (fun a => decide (a = 0)) = true ↔ ofCoeffList p = 0 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq, ih, ofCoeffList_cons]
    constructor
    · rintro ⟨rfl,h⟩
      simp [h]
    · intro h
      have ha : a = 0 := by simpa using congrArg (Polynomial.eval 0) h
      exact ⟨ha, by simpa [ha, X_ne_zero] using h⟩

theorem check_spec (m : Code) (p : Equation) (c : ProofCode) :
    check m p c = true ↔
    ofCoeffList (substCode c.1 p) = ofCoeffList m * ofCoeffList c.2 := by
  rw [check, zero_spec, ofCoeffList_zipWithAll_sub, sub_eq_zero, times_spec]

noncomputable def val (z : ℂ) (r : Code) : ℂ := aeval z (ofCoeffList r)

theorem val_mem (z : ℂ) (r : Code) : val z r ∈ GeneratedField z :=
  (IntermediateField.mem_adjoin_simple_iff ℚ _).mpr ⟨ofCoeffList r, 1, by simp [val]⟩

noncomputable def coeffAt (z : ℂ) (r : Code) : GeneratedField z := ⟨val z r, val_mem z r⟩

noncomputable def equation (z : ℂ) (p : Equation) : (GeneratedField z)[X] :=
  ofCoeffList (p.map (coeffAt z))

theorem subst_spec (z : ℂ) (r : Code) (p : Equation) :
    aeval z (ofCoeffList (substCode r p)) = aeval (val z r) (equation z p) := by
  induction p with
  | nil => simp [substCode, equation]
  | cons a p ih =>
    rw [substCode, plus, ofCoeffList_zipWithAll_add, times_spec, map_add, map_mul, ih]
    unfold equation
    rw [List.map_cons, ofCoeffList_cons, map_add, map_mul, aeval_X, aeval_C]
    rfl

variable {z w : ℂ} {m : Code} {p : Equation} {c : ProofCode} {menu : List ProofCode}

theorem sound (hm : aeval z (ofCoeffList m) = 0) (ok : check m p c = true) :
    aeval (val z c.1) (equation z p) = 0 := by
  rw [← subst_spec, (check_spec _ _ _).mp ok, map_mul, hm, zero_mul]

theorem val_map (e : ℂ ≃+* ℂ) (z : ℂ) (r : Code) : e (val z r) = val (e z) r := by
  induction r with
  | nil => simp [val]
  | cons a r ih =>
    simp only [val, ofCoeffList_cons, map_add, map_mul, aeval_X, aeval_C] at *
    simp [ih]

theorem scan_natural (e : ℂ ≃+* ℂ) (z : ℂ) (m : Code) (p : Equation)
    (menu : List ProofCode) :
    ((scan m p menu).map (fun c => val z c.1)).map e =
      (scan m p menu).map (fun c => val (e z) c.1) := by
  cases scan m p menu <;> simp [val_map]

def FixedRoot (z : ℂ) (p : Equation) (w : ℂ) : Prop :=
  aeval w (equation z p) = 0 ∧ ∀ e : ℂ ≃+* ℂ, e z = z → e w = w

theorem scan_sound (hm : aeval z (ofCoeffList m) = 0) (h : scan m p menu = some c) :
    FixedRoot z p (val z c.1) := by
  refine ⟨sound hm (List.find?_some h), fun e he => ?_⟩
  rw [val_map, he]

/-- For a nonzero target, the fixed root is algebraic over the coefficient field. -/
theorem fixed_mem (hp : equation z p ≠ 0) (h : FixedRoot z p w) : w ∈ GeneratedField z := by
  have alg : IsAlgebraic (GeneratedField z) w := ⟨equation z p, hp, h.1⟩
  obtain ⟨x,hx⟩ := algebraic_fixed_mem_range alg (fun e he =>
    h.2 e (he ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩))
  change (x : ℂ) = w at hx
  exact hx ▸ x.property

/-- Completeness of the proof format for every algebraic generator. -/
theorem certificate_iff (hz : IsAlgebraic ℚ z) (hm : ofCoeffList m = minpoly ℚ z)
    (hp : equation z p ≠ 0) :
    FixedRoot z p w ↔ ∃ c, check m p c = true ∧ val z c.1 = w := by
  constructor
  · intro h
    have mem := fixed_mem hp h
    change w ∈ (GeneratedField z).toSubalgebra at mem
    rw [GeneratedField, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hz] at mem
    obtain ⟨r,hr⟩ := Algebra.adjoin_mem_exists_aeval ℚ z mem
    let l := r.coeffList.reverse
    have hv : val z l = w := by rwa [val, show ofCoeffList l = r from ofCoeffList_reverse_coeffList r]
    have hd : minpoly ℚ z ∣ ofCoeffList (substCode l p) := by
      apply minpoly.dvd
      rw [subst_spec, hv, h.1]
    obtain ⟨q,hq⟩ := hd
    exact ⟨(l,q.coeffList.reverse), (check_spec _ _ _).mpr
      (by simpa only [hm, ofCoeffList_reverse_coeffList] using hq), hv⟩
  · rintro ⟨c,hc,rfl⟩
    have hzero : aeval z (ofCoeffList m) = 0 := by rw [hm, minpoly.aeval]
    refine ⟨sound hzero hc, fun e he => ?_⟩
    rw [val_map, he]

/-- A generator must supply a representative for every certifiable value.
    This premise is independent of the order of the menu. -/
def Covers (z : ℂ) (m : Code) (p : Equation) (menu : List ProofCode) : Prop :=
  ∀ c, check m p c = true → ∃ d ∈ menu, check m p d = true ∧ val z d.1 = val z c.1

theorem miss_iff (hz : IsAlgebraic ℚ z) (hm : ofCoeffList m = minpoly ℚ z)
    (hp : equation z p ≠ 0) (coverage : Covers z m p menu) :
    scan m p menu = none ↔ ¬ ∃ w, FixedRoot z p w := by
  constructor
  · rintro miss ⟨w,hw⟩
    obtain ⟨c,hc,_⟩ := (certificate_iff hz hm hp).mp hw
    obtain ⟨d,hd,ok,_⟩ := coverage c hc
    exact List.find?_eq_none.mp miss d hd ok
  · intro h
    cases hs : scan m p menu with
    | none => rfl
    | some c =>
      exact (h ⟨_, scan_sound (by rw [hm, minpoly.aeval]) hs⟩).elim

end AEC.RootCert

#print axioms AEC.RootCert.times_spec
#print axioms AEC.RootCert.zero_spec
#print axioms AEC.RootCert.check_spec
#print axioms AEC.RootCert.val
#print axioms AEC.RootCert.val_mem
#print axioms AEC.RootCert.coeffAt
#print axioms AEC.RootCert.equation
#print axioms AEC.RootCert.subst_spec
#print axioms AEC.RootCert.sound
#print axioms AEC.RootCert.val_map
#print axioms AEC.RootCert.scan_natural
#print axioms AEC.RootCert.FixedRoot
#print axioms AEC.RootCert.scan_sound
#print axioms AEC.RootCert.fixed_mem
#print axioms AEC.RootCert.certificate_iff
#print axioms AEC.RootCert.Covers
#print axioms AEC.RootCert.miss_iff
