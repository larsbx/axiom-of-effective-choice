import PrimitiveShift
import Kronecker

set_option warningAsError true

namespace AEC.RootCert
open Polynomial ComplexCase

/-- A rational shift, the lower coefficients of a monic polynomial, and its witness. -/
abbrev Exclusion := ℚ × Code × Witness

def excludes (d : ℕ) (b : Exclusion) : Bool :=
  decide (d < b.2.1.length) && kronecker (monicCode b.2.1) b.2.2

def shiftBy (c : ℚ) : Code → Equation
  | [] => []
  | a :: l => eadd [[a]] (emul [[0,c],[1]] (shiftBy c l))

def product : List Exclusion → Equation
  | [] => [[1]]
  | b :: bs => emul (shiftBy b.1 (monicCode b.2.1)) (product bs)

/-- Product of field-root factors and exclusions, minus F times the lifted quotient. -/
def residual (p : Equation) (cs : List ProofCode) (bs : List Exclusion) (q : Equation) :=
  eadd (emul (linears cs) (product bs)) (eneg (emul p q))

abbrev GeneralProof := List ProofCode × List Exclusion × Equation × Equation

def verifyGeneral (low : Code) (p : Equation) (proof : GeneralProof) : Bool :=
  let (cs, bs, q, r) := proof
  cs.all (check (monicCode low) p) && bs.all (excludes low.length) &&
    same (residual p cs bs q) (scale (monicCode low) r)

variable {z w : ℂ} {low : Code} {p : Equation}

theorem shiftBy_spec (z y : ℂ) (c : ℚ) (l : Code) :
    ev z y (shiftBy c l) = aeval (y + c * z) (ofCoeffList l) := by
  induction l with
  | nil => simp [shiftBy, ev]
  | cons a l ih =>
    rw [shiftBy, ev_add, ev_mul, ih, ofCoeffList_cons, map_add, map_mul, aeval_X, aeval_C]
    simp [ev, val, ofCoeffList_cons]
    left
    ring

theorem exclusions_nonzero (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) (hw : w ∈ GeneratedField z)
    (bs : List Exclusion) (ok : bs.all (excludes low.length) = true) :
    ev z w (product bs) ≠ 0 := by
  induction bs with
  | nil => simp [product, ev, val, ofCoeffList_cons]
  | cons b bs ih =>
    rw [List.all_cons, Bool.and_eq_true, excludes, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [product, ev_mul, shiftBy_spec]
    refine mul_ne_zero (fun root => ?_) (ih ok.2)
    have mem : w + b.1 * z ∈ GeneratedField z := (GeneratedField z).add_mem hw
      ((GeneratedField z).mul_mem (by simp)
        (IntermediateField.mem_adjoin_simple_self ℚ z))
    have dvd := degree_divides hz hm (kronecker_sound ok.1.2) (monic_list b.2.1).1 mem root
    have pos : 0 < low.length := by
      rw [← (monic_list low).2]; unfold monicCode at hm; rw [hm]
      exact minpoly.natDegree_pos hz.isIntegral
    rw [monicCode, (monic_list b.2.1).2] at dvd
    exact (Nat.not_le_of_lt ok.1.1) (Nat.le_of_dvd pos dvd)

theorem general_field (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) {proof : GeneralProof}
    (ok : verifyGeneral low p proof = true) (hw : w ∈ GeneratedField z)
    (root : aeval w (equation z p) = 0) :
    ∃ d ∈ proof.1, check (monicCode low) p d = true ∧ val z d.1 = w := by
  obtain ⟨cs,bs,q,r⟩ := proof
  simp only [verifyGeneral, Bool.and_eq_true] at ok
  obtain ⟨⟨checked,hb⟩,hs⟩ := ok
  have h := same_sound z w _ _ hs
  rw [residual, ev_add, ev_mul, eneg, ev_scale, ev_mul, ev_spec z w p, root,
    zero_mul, mul_zero, add_zero, ev_scale, val, hm, minpoly.aeval, zero_mul] at h
  obtain ⟨c,hc,e⟩ := ev_linears z w cs
    ((mul_eq_zero.mp h).resolve_right (exclusions_nonzero hz hm hw bs hb))
  exact ⟨c,hc,List.all_eq_true.mp checked c hc,e⟩

theorem general_covers (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) {proof : GeneralProof}
    (ok : verifyGeneral low p proof = true) : Covers z (monicCode low) p proof.1 :=
  fun c hc => general_field hz hm ok (val_mem z c.1) (sound (by rw [hm,minpoly.aeval]) hc)

theorem exclusion_exists (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z)
    (hw : IsAlgebraic ℚ w) (out : w ∉ GeneratedField z) :
    ∃ b : Exclusion, excludes low.length b = true ∧
      ev z w (shiftBy b.1 (monicCode b.2.1)) = 0 := by
  obtain ⟨c,ht,hd⟩ := shift_degree hz hw out
  have mon := minpoly.monic ht.isIntegral
  obtain ⟨l,hl⟩ := coeffList_eq_cons_leadingCoeff mon.ne_zero
  rw [mon.leadingCoeff] at hl
  have e : ofCoeffList (monicCode l.reverse) = minpoly ℚ (w + c * z) := by
    simpa only [hl, List.reverse_cons, monicCode] using
      ofCoeffList_reverse_coeffList (minpoly ℚ (w + c * z))
  obtain ⟨cert,hcert⟩ := kronecker_complete (p := monicCode l.reverse)
    (by rw [e]; exact minpoly.irreducible ht.isIntegral)
  rw [← hm, ← e, monicCode, monicCode, (monic_list low).2, (monic_list l.reverse).2] at hd
  refine ⟨(c,l.reverse,cert), by simp only [excludes, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hd,hcert⟩, ?_⟩
  change ev z w (shiftBy c (monicCode l.reverse)) = 0
  rw [shiftBy_spec, e, minpoly.aeval]

/-- The executable arithmetic represents multiplication over the generated field. -/
theorem equation_ext (z : ℂ) {f g : (GeneratedField z)[X]}
    (h : ∀ y : ℂ, aeval y f = aeval y g) : f = g := by
  apply Polynomial.map_injective (algebraMap (GeneratedField z) ℂ) (algebraMap (GeneratedField z) ℂ).injective
  apply Polynomial.funext
  intro y
  rw [eval_map_algebraMap, eval_map_algebraMap, h]

theorem equation_mul (z : ℂ) (p q : Equation) :
    equation z (emul p q) = equation z p * equation z q := by
  apply equation_ext
  intro y
  rw [map_mul, ← ev_spec, ev_mul, ev_spec, ev_spec]

theorem represent (hz : IsAlgebraic ℚ z) (mem : w ∈ GeneratedField z) :
    ∃ r, val z r = w := by
  change w ∈ (GeneratedField z).toSubalgebra at mem
  rw [GeneratedField, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hz] at mem
  obtain ⟨r,hr⟩ := Algebra.adjoin_mem_exists_aeval ℚ z mem
  exact ⟨r.coeffList.reverse, by rwa [val, ofCoeffList_reverse_coeffList]⟩

theorem coeff_surjective (hz : IsAlgebraic ℚ z) : Function.Surjective (coeffAt z) := by
  intro x
  obtain ⟨r,hr⟩ := represent hz x.property
  exact ⟨r, Subtype.ext hr⟩

theorem equation_surjective (hz : IsAlgebraic ℚ z) : Function.Surjective (equation z) := by
  have surj := coeff_surjective hz
  intro f
  have surjList : Function.Surjective (List.map (coeffAt z)) := by
    intro xs
    induction xs with
    | nil => exact ⟨[], rfl⟩
    | cons a xs ih =>
      obtain ⟨r,rfl⟩ := surj a
      obtain ⟨t,rfl⟩ := ih
      exact ⟨r :: t, rfl⟩
  obtain ⟨l,hl⟩ := surjList f.coeffList.reverse
  exact ⟨l, by rw [equation, hl, ofCoeffList_reverse_coeffList]⟩

theorem lift_correction {m : Code} (hm : ofCoeffList m = minpoly ℚ z)
    (p : Equation) (hp : equation z p = 0) : ∃ r, same p (scale m r) = true := by
  induction p with
  | nil => exact ⟨[], rfl⟩
  | cons a p ih =>
    change ofCoeffList (coeffAt z a :: p.map (coeffAt z)) = 0 at hp
    rw [ofCoeffList_cons] at hp
    have ha : coeffAt z a = 0 := by simpa using congrArg (Polynomial.eval 0) hp
    obtain ⟨r,hr⟩ := ih (by simpa [ha, X_ne_zero, equation] using hp)
    have hd : ofCoeffList m ∣ ofCoeffList a := by
      rw [hm]
      exact minpoly.dvd ℚ z (congrArg Subtype.val ha)
    obtain ⟨q,hq⟩ := hd
    refine ⟨q.coeffList.reverse :: r, ?_⟩
    rw [same, scale, List.map_cons, eneg, scale, List.map_cons, eadd, List.all_cons, Bool.and_eq_true]
    refine ⟨?_,hr⟩
    rw [zero_spec, plus, ofCoeffList_zipWithAll_add, times_spec, times_spec,
      ofCoeffList_reverse_coeffList, hq]
    simp [ofCoeffList_cons]

theorem linears_append (z : ℂ) (cs ds : List ProofCode) :
    equation z (linears (cs ++ ds)) = equation z (linears cs) * equation z (linears ds) := by
  induction cs with
  | nil =>
    apply equation_ext
    intro y
    rw [map_mul, ← ev_spec, ← ev_spec]
    simp [linears, ev, val, ofCoeffList_cons, ev_spec z y (linears ds)]
  | cons c cs ih =>
    rw [List.cons_append, linears, equation_mul, ih, linears, equation_mul, mul_assoc]

theorem product_append (z : ℂ) (bs ds : List Exclusion) :
    equation z (product (bs ++ ds)) = equation z (product bs) * equation z (product ds) := by
  induction bs with
  | nil =>
    apply equation_ext
    intro y
    rw [map_mul, ← ev_spec, ← ev_spec]
    simp [product, ev, val, ofCoeffList_cons, ev_spec z y (product ds)]
  | cons b bs ih =>
    rw [List.cons_append, product, equation_mul, ih, product, equation_mul, mul_assoc]

def DivisibleCover (z : ℂ) (low : Code) (p : Equation) (f : (GeneratedField z)[X]) :=
  ∃ (cs : List ProofCode) (bs : List Exclusion),
    cs.all (check (monicCode low) p) = true ∧ bs.all (excludes low.length) = true ∧
    f ∣ equation z (linears cs) * equation z (product bs)

theorem combine_covers {f g : (GeneratedField z)[X]}
    (hf : DivisibleCover z low p f) (hg : DivisibleCover z low p g) :
    DivisibleCover z low p (f * g) := by
  obtain ⟨cs,bs,hc,hb,df⟩ := hf
  obtain ⟨ds,es,hd,he,dg⟩ := hg
  refine ⟨cs ++ ds,bs ++ es, by simp [hc,hd],by simp [hb,he],?_⟩
  rw [linears_append, product_append, mul_mul_mul_comm]
  exact mul_dvd_mul df dg

theorem irreducible_cover (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) (hp : equation z p ≠ 0)
    {f : (GeneratedField z)[X]} (hi : Irreducible f) (hd : f ∣ equation z p) :
    DivisibleCover z low p f := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ f (degree_pos_of_irreducible hi).ne'
  have alg : IsAlgebraic (GeneratedField z) w := ⟨f,hi.ne_zero,hw⟩
  have dvd : ∀ g : (GeneratedField z)[X], aeval w g = 0 → f ∣ g := by
    intro g hg
    exact dvd_trans ((minpoly.irreducible alg.isIntegral).dvd_symm hi
      (minpoly.dvd (GeneratedField z) w hw)) (minpoly.dvd (GeneratedField z) w hg)
  have := IntermediateField.adjoin.finiteDimensional hz.isIntegral
  have aw : IsAlgebraic ℚ w := alg.restrictScalars ℚ
  by_cases mem : w ∈ GeneratedField z
  · have fixed : FixedRoot z p w := by
      refine ⟨aeval_eq_zero_of_dvd_aeval_eq_zero hd hw, fun e he => ?_⟩
      obtain ⟨r,h⟩ := represent hz mem
      rw [← h, val_map, he]
    obtain ⟨c,hc,e⟩ := (certificate_iff hz hm hp).mp fixed
    refine ⟨[c],[],by simp [hc],rfl,dvd_mul_of_dvd_left (dvd _ ?_) _⟩
    rw [← ev_spec, linears, ev_mul, ← e]
    simp [ev, val, times_spec, ofCoeffList_cons]
  · obtain ⟨b,hb,root⟩ := exclusion_exists hz hm aw mem
    refine ⟨[],[b],rfl,by simp [hb],dvd_mul_of_dvd_right (dvd _ ?_) _⟩
    rw [← ev_spec, product, ev_mul, root, zero_mul]

theorem general_complete (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) (hp : equation z p ≠ 0) :
    ∃ proof, verifyGeneral low p proof = true := by
  have all : ∀ f : (GeneratedField z)[X], f ∣ equation z p → DivisibleCover z low p f := by
    intro f
    induction f using WfDvdMonoid.induction_on_irreducible with
    | zero => exact fun h => (hp (zero_dvd_iff.mp h)).elim
    | unit u hu => exact fun _ => ⟨[],[],rfl,rfl,hu.dvd⟩
    | mul a i _ hi ih =>
      intro hd
      exact combine_covers (irreducible_cover hz hm hp hi
        (dvd_trans (dvd_mul_right _ _) hd)) (ih (dvd_trans (dvd_mul_left _ _) hd))
  obtain ⟨cs,bs,hc,hb,q,hq⟩ := all _ (dvd_refl _)
  obtain ⟨l,rfl⟩ := equation_surjective hz q
  have zero : equation z (residual p cs bs l) = 0 := by
    apply equation_ext
    intro y
    rw [← ev_spec, residual, ev_add, ev_mul, eneg, ev_scale, ev_mul, map_zero,
      ev_spec, ev_spec, ← map_mul, hq, map_mul, ev_spec, ev_spec]
    simp [val, ofCoeffList_cons]
  obtain ⟨r,hr⟩ := lift_correction hm _ zero
  exact ⟨(cs,bs,l,r), by simp only [verifyGeneral, Bool.and_eq_true]; exact ⟨⟨hc,hb⟩,hr⟩⟩

end AEC.RootCert

#print axioms AEC.RootCert.Exclusion
#print axioms AEC.RootCert.excludes
#print axioms AEC.RootCert.shiftBy
#print axioms AEC.RootCert.product
#print axioms AEC.RootCert.residual
#print axioms AEC.RootCert.GeneralProof
#print axioms AEC.RootCert.verifyGeneral
#print axioms AEC.RootCert.shiftBy_spec
#print axioms AEC.RootCert.exclusions_nonzero
#print axioms AEC.RootCert.general_field
#print axioms AEC.RootCert.general_covers
#print axioms AEC.RootCert.exclusion_exists
#print axioms AEC.RootCert.equation_ext
#print axioms AEC.RootCert.equation_mul
#print axioms AEC.RootCert.represent
#print axioms AEC.RootCert.coeff_surjective
#print axioms AEC.RootCert.equation_surjective
#print axioms AEC.RootCert.lift_correction
#print axioms AEC.RootCert.linears_append
#print axioms AEC.RootCert.product_append
#print axioms AEC.RootCert.DivisibleCover
#print axioms AEC.RootCert.combine_covers
#print axioms AEC.RootCert.irreducible_cover
#print axioms AEC.RootCert.general_complete
