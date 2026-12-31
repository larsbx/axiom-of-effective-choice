import SpanSolve

set_option warningAsError true

namespace AEC.RootCert.Adaptive
open Polynomial ComplexCase

def powers (c : ℚ) (k : ℕ) : List Row :=
  (List.range k).map fun i => {v := shiftBy c (power i), b := power i}

def target (c : ℚ) (k : ℕ) : Row := {v := shiftBy c (power k), b := power k}

def testPower (low : Code) (p : Equation) (n : ℕ) (c : ℚ) (k : ℕ) : Option Code :=
  let l := columns low p n ++ powers c k
  let s := solve l.length l (target c k)
  if same s.v [] then some (Fast.trim s.b) else none

def relation (low : Code) (p : Equation) (n : ℕ) (c : ℚ) : Option Code :=
  (List.range (n+1)).findSome? (testPower low p n c)

theorem raw_shift (c : ℚ) (b : Code) :
    raw (shiftBy c b) = aeval (raw [[0,c],[1]]) (ofCoeffList b) := by
  induction b with
  | nil => simp [shiftBy]
  | cons a b ih =>
    rw [shiftBy, raw_add, raw_mul, ih, ofCoeffList_cons, map_add, map_mul, aeval_X, aeval_C]
    simp [raw_cons,ofCoeffList_cons,Polynomial.algebraMap_apply]

variable {z w : ℂ} {low : Code} {p : Equation}

theorem relation_spec (hm : ofCoeffList (monicCode low) = minpoly ℚ z)
    (hw : aeval w (equation z p) = 0) {n : ℕ} {c : ℚ} {b : Code}
    (h : relation low p n c = some b) :
    ofCoeffList b ≠ 0 ∧ aeval (w + c * z) (ofCoeffList b) = 0 := by
  obtain ⟨k,_,hk⟩ := List.exists_of_findSome?_eq_some h
  let l := columns low p n ++ powers c k
  let s := solve l.length l (target c k)
  let P := fun (x : Row) (d : ℚ) =>
    (ofCoeffList x.b).coeff k = d ∧ ev z w x.v = aeval (w + c * z) (ofCoeffList x.b)
  have add : ∀ x y a d, P x d → P y 0 → P (axpy a x y) d := by
    intro x y a d hx hy
    simp only [P,axpy,ev_add,ev_scale,plus,ofCoeffList_zipWithAll_add,times_spec] at *
    simp [val, ofCoeffList_cons, hx,hy,coeff_C_mul]
  have cols : ∀ x ∈ l, P x 0 := by
    intro x hx
    rcases List.mem_append.mp hx with base|extra
    · rcases List.mem_append.mp base with h|h <;>
        obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h <;>
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      · simp [P,ev_mul,ev_spec z w p,hw]
      · simp [P,ev_mul,ev,val,hm,minpoly.aeval]
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp extra
      simp [P,shiftBy_spec,power_eq,coeff_X_pow,(List.mem_range.mp hi).ne', -coeff_ofCoeffList]
  have hs : P s 1 := solve_keeps P add _ l _ cols (by simp [P,target,shiftBy_spec,power_eq, -coeff_ofCoeffList])
  change (if same s.v [] then some (Fast.trim s.b) else none) = some b at hk
  split at hk
  · rename_i he
    cases hk
    rw [Fast.trim_spec]
    exact ⟨fun heq => by simpa [heq] using hs.1, hs.2.symm.trans (same_sound z w _ _ he)⟩
  contradiction

theorem shift_dvd (hz : IsAlgebraic ℚ z) (hp : equation z p ≠ 0) (c : ℚ) :
    ∃ a : ℚ[X], a.Monic ∧ equation z p ∣ equation z (shiftBy c a.coeffList.reverse) := by
  have : FiniteDimensional ℚ (GeneratedField z) :=
    IntermediateField.adjoin.finiteDimensional hz.isIntegral
  let S := fun a : ℚ[X] => equation z (shiftBy c a.coeffList.reverse)
  have spec (a : ℚ[X]) (y : ℂ) : aeval y (S a) = aeval (y + c * z) a := by
    unfold S; rw [← ev_spec, shiftBy_spec, ofCoeffList_reverse_coeffList]
  have all : ∀ f : (GeneratedField z)[X], f ≠ 0 → ∃ a : ℚ[X], a.Monic ∧ f ∣ S a := by
    intro f
    induction f using WfDvdMonoid.induction_on_irreducible with
    | zero => exact fun h => (h rfl).elim
    | unit u hu => exact fun _ => ⟨1,monic_one,hu.dvd⟩
    | mul f g nf hi ih =>
      intro _
      obtain ⟨a,ma,da⟩ := ih nf
      obtain ⟨w,hw⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ g (degree_pos_of_irreducible hi).ne'
      have alg : IsAlgebraic (GeneratedField z) w := ⟨g,hi.ne_zero,hw⟩
      have ht := shift_algebraic (alg.restrictScalars ℚ) hz c
      let b := minpoly ℚ (w + c * z)
      have db : g ∣ S b := by
        refine dvd_trans ((minpoly.irreducible alg.isIntegral).dvd_symm hi
          (minpoly.dvd (GeneratedField z) w hw)) (minpoly.dvd (GeneratedField z) w ?_)
        rw [spec]; exact minpoly.aeval _ _
      have mul : S (b*a) = S b * S a := by
        apply equation_ext
        intro y
        rw [map_mul, spec, spec, spec, map_mul]
      exact ⟨b*a,(minpoly.monic ht.isIntegral).mul ma,mul.symm ▸ mul_dvd_mul db da⟩
  exact all _ hp

theorem powers_span {c : ℚ} {a : ℚ[X]} (ha : a.Monic) {l : List Row}
    (hs : powers c a.natDegree ⊆ l)
    (h : raw (shiftBy c a.coeffList.reverse) ∈ space l) :
    raw (target c a.natDegree).v ∈ space l := by
  rw [raw_shift, ofCoeffList_reverse_coeffList] at h
  let t := raw [[0,c],[1]]
  have eq := a.as_sum_range_C_mul_X_pow
  rw [Finset.sum_range_succ, coeff_natDegree, ha.leadingCoeff, map_one, one_mul] at eq
  have small : aeval t (∑ i ∈ Finset.range a.natDegree, C (a.coeff i) * X ^ i) ∈ space l := by
    rw [map_sum]
    apply Submodule.sum_mem
    intro i hi
    have hc := col (hs (List.mem_map.mpr ⟨i,List.mem_range.mpr (Finset.mem_range.mp hi),rfl⟩))
    change raw (shiftBy c (power i)) ∈ space l at hc
    rw [raw_shift, power_eq] at hc
    rw [map_mul, aeval_C, ← Algebra.smul_def]
    exact (space l).smul_mem _ hc
  change raw (shiftBy c (power a.natDegree)) ∈ space l
  rw [raw_shift,power_eq]
  rw [eq, map_add] at h
  exact (Submodule.add_mem_iff_right _ small).mp h

theorem relation_exists (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) (hp : equation z p ≠ 0) (c : ℚ) :
    ∃ N, ∀ n ≥ N, ∃ b, relation low p n c = some b := by
  obtain ⟨a,ma,dvd⟩ := shift_dvd hz hp c
  obtain ⟨N,hN⟩ := eventually_mem hz hm dvd
  refine ⟨max N a.natDegree, fun n hn => ?_⟩
  cases h : relation low p n c with
  | some b => exact ⟨b,rfl⟩
  | none =>
    let l := columns low p n ++ powers c a.natDegree
    have le : space (columns low p n) ≤ space l := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      exact col (List.mem_append_left _ hx)
    have ht : raw (target c a.natDegree).v ∈ space l :=
      powers_span ma (List.subset_append_right _ _) (le (hN n (by omega)))
    have eq := solve_zero l.length l _ le_rfl ht
    have hs := same_of_raw _ [] eq
    have he := List.findSome?_eq_none_iff.mp h a.natDegree (List.mem_range.mpr (by omega))
    unfold testPower at he
    simp only [l,List.length_append] at hs
    simp [hs] at he

end AEC.RootCert.Adaptive

#print axioms AEC.RootCert.Adaptive.powers
#print axioms AEC.RootCert.Adaptive.target
#print axioms AEC.RootCert.Adaptive.testPower
#print axioms AEC.RootCert.Adaptive.relation
#print axioms AEC.RootCert.Adaptive.raw_shift
#print axioms AEC.RootCert.Adaptive.relation_spec
#print axioms AEC.RootCert.Adaptive.shift_dvd
#print axioms AEC.RootCert.Adaptive.powers_span
#print axioms AEC.RootCert.Adaptive.relation_exists
