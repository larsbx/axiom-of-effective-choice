import BitCost
import Generate
import Mathlib.RingTheory.Norm.Basic

set_option warningAsError true
namespace AEC.RootCert.Bit
open Polynomial ComplexCase

theorem mono_eq (a k) : ofCoeffList (mono a k) = C a * X^k := by
  unfold mono
  induction k with
  | zero => simp [ofCoeffList_cons]
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,ofCoeffList_cons,ih,map_zero,zero_add,pow_succ]
    ring

theorem subst_tail (r : Code) (t : ℕ) :
    ofCoeffList (substCode r (List.replicate t [] ++ [[1]])) = ofCoeffList r ^ t := by
  induction t with
  | zero => simp [substCode,plus,ofCoeffList_zipWithAll_add,times_spec,ofCoeffList_cons]
  | succ t ih =>
    rw [List.replicate_succ,List.cons_append,substCode,plus,ofCoeffList_zipWithAll_add,
      times_spec,ih,ofCoeffList_nil,zero_add,pow_succ']

theorem witness_check {b low s w} (hit : (generate b low s).1 = .found w) (m : Code) :
    check m (target s) (decode w) = true := by
  obtain ⟨hq,hj⟩ := propose_ok ((found_iff _ _ _ _).mp hit)
  apply (check_spec _ _ _).mpr
  simp only [target,List.cons_append,decode,substCode,plus,ofCoeffList_zipWithAll_add,
    times_spec,subst_tail,mono_eq,ofCoeffList_nil,mul_zero]
  rw [← pow_succ',mul_pow,← map_pow,← pow_mul,hq,hj,map_neg,neg_mul,neg_add_cancel]

theorem tail_eq (z : ℂ) (t : ℕ) :
    equation z (List.replicate t [] ++ [[1]]) = X^t := by
  have h : coeffAt z [1] = 1 := by
    apply Subtype.ext
    change val z [1] = 1
    simp [val,ofCoeffList_cons]
  have g : coeffAt z [] = 0 := by
    apply Subtype.ext
    change val z [] = 0
    simp [val]
  unfold equation
  induction t with
  | zero => simp [ofCoeffList_cons,h]
  | succ t ih =>
    rw [List.replicate_succ,List.cons_append,List.map_cons,ofCoeffList_cons,ih,g,map_zero,
      zero_add,pow_succ']

theorem target_eq (z : ℂ) (s : Shape) :
    equation z (target s) =
    X^(s.t+1) - C (algebraMap ℚ (GeneratedField z) s.a *
    IntermediateField.AdjoinSimple.gen ℚ z ^ s.k) := by
  have h : coeffAt z (mono (-s.a) s.k) =
      -(algebraMap ℚ (GeneratedField z) s.a * IntermediateField.AdjoinSimple.gen ℚ z ^ s.k) := by
    apply Subtype.ext
    change val z (mono (-s.a) s.k) = _
    rw [val,mono_eq,map_mul,map_pow,aeval_X,aeval_C,map_neg,neg_mul]
    rfl
  rw [target,List.cons_append,equation,List.map_cons,ofCoeffList_cons,h,map_neg]
  change -_ + X * equation z _ = _
  rw [tail_eq,← pow_succ',sub_eq_add_neg,add_comm]

theorem target_ne (z : ℂ) (s : Shape) : equation z (target s) ≠ 0 := by
  rw [target_eq,sub_ne_zero]
  intro e
  have h := congrArg (fun p : (GeneratedField z)[X] => p.coeff (s.t+1)) e
  simp only [coeff_X_pow,coeff_C] at h
  simp at h

variable {low : Code} {z w : ℂ}

theorem norm_gen (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) :
    Algebra.norm ℚ (IntermediateField.AdjoinSimple.gen ℚ z) = signed low := by
  have inj := (algebraMap (GeneratedField z) ℂ).injective
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
    (IntermediateField.adjoin.powerBasis hz.isIntegral)
  rw [IntermediateField.adjoin.powerBasis_gen,IntermediateField.adjoin.powerBasis_dim,
    ← minpoly.algebraMap_eq inj,IntermediateField.AdjoinSimple.algebraMap_gen,
    ← hm,monicCode,(monic_list low).2] at h
  have c : (ofCoeffList (low ++ [1])).coeff 0 = low.headD 1 := by
    rw [coeff_ofCoeffList]
    cases low <;> rfl
  rw [h,c,signed]
  split
  · rename_i he
    rw [(Nat.even_iff.mpr he).neg_pow,one_pow,one_mul]
  rename_i he
  rw [(Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp he)).neg_pow,one_pow,neg_one_mul]

theorem necessary (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) {s : Shape}
    (h : FixedRoot z (target s) w) : ∃ q : ℚ, q^(s.t+1) = normValue low s := by
  let y : GeneratedField z := ⟨w,fixed_mem (target_ne z s) h⟩
  have e : y^(s.t+1) = algebraMap ℚ (GeneratedField z) s.a *
      IntermediateField.AdjoinSimple.gen ℚ z ^ s.k := by
    apply (algebraMap (GeneratedField z) ℂ).injective
    rw [map_pow]
    have he := h.1
    rw [target_eq,map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero] at he
    exact he
  refine ⟨Algebra.norm ℚ y, ?_⟩
  have d : Module.finrank ℚ (GeneratedField z) = low.length := by
    rw [IntermediateField.adjoin.finrank hz.isIntegral,← hm,monicCode,(monic_list _).2]
  rw [← map_pow,e,map_mul,map_pow,Algebra.norm_algebraMap,d,norm_gen hz hm]
  rfl

theorem run_check {b p v} (h : (run b low p).1 = .found v) :
    check (monicCode low) p (decode v) = true := by
  rw [run_val] at h
  cases hs : parse p with
  | none => rw [hs] at h; contradiction
  | some s =>
    rw [hs] at h
    rw [(parse_iff _ _).mp hs]
    exact witness_check (b := b) (low := low) h _

theorem run_absent (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) {b p}
    (h : (run b low p).1 = .absent) : ¬ ∃ w, FixedRoot z p w := by
  rw [run_val] at h
  cases hs : parse p with
  | none => rw [hs] at h; contradiction
  | some s =>
    rw [hs] at h
    rw [(parse_iff _ _).mp hs]
    rintro ⟨_,hw⟩
    exact ((absent_iff b low s).mp h).2 (necessary hz hm hw)

end AEC.RootCert.Bit

#print axioms AEC.RootCert.Bit.mono_eq
#print axioms AEC.RootCert.Bit.subst_tail
#print axioms AEC.RootCert.Bit.witness_check
#print axioms AEC.RootCert.Bit.tail_eq
#print axioms AEC.RootCert.Bit.target_eq
#print axioms AEC.RootCert.Bit.target_ne
#print axioms AEC.RootCert.Bit.norm_gen
#print axioms AEC.RootCert.Bit.necessary
#print axioms AEC.RootCert.Bit.run_check
#print axioms AEC.RootCert.Bit.run_absent
