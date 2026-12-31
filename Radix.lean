import AdaptiveGenerate
import Mathlib.Analysis.Polynomial.MahlerMeasure

set_option warningAsError true

namespace AEC.RootCert.Radix
open Polynomial Adaptive

def mass (l : List ℤ) : ℕ := ∑ i ∈ Finset.range l.length, (l.getD i 0).natAbs
def height (l : List ℤ) := 2^l.length * mass l
def base (h : ℕ) : ℤ := 2 * (h : ℤ) + 1

def digits (h : ℕ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n+1, v =>
    let a := (v + h) % base h - h
    a :: digits h n ((v - a) / base h)

theorem length_digits (h n : ℕ) (v : ℤ) : (digits h n v).length = n := by
  induction n generalizing v <;> simp [digits, *]

theorem degree_bound {l : List ℤ} (nz : ofCoeffList l ≠ 0) :
    (ofCoeffList l).natDegree < l.length := by
  by_contra! h
  apply leadingCoeff_ne_zero.mpr nz
  rw [← coeff_natDegree,coeff_ofCoeffList,List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
  rfl

theorem unpack (h n : ℕ) (g : ℤ[X]) (endg : ∀ i ≥ n, g.coeff i = 0)
    (small : ∀ i, (g.coeff i).natAbs ≤ h) :
    ofCoeffList (digits h n (eval (base h) g)) = g := by
  induction n generalizing g with
  | zero =>
    rw [digits,ofCoeffList_nil]
    ext i; rw [endg i (Nat.zero_le _),coeff_zero]
  | succ n ih =>
    have e : eval (base h) g = eval (base h) (divX g) * base h + g.coeff 0 := by
      simpa using congrArg (eval (base h)) (divX_mul_X_add g).symm
    have b := small 0
    have hb : base h > 0 := by unfold base; omega
    have a : (eval (base h) g + h) % base h - h = g.coeff 0 := by
      rw [e,add_assoc,add_comm,Int.add_mul_emod_self_right,Int.emod_eq_of_lt
        (by omega) (by unfold base; omega)]
      omega
    rw [digits,a,e,add_sub_cancel_right,Int.mul_ediv_cancel _ (by omega : base h ≠ 0),
      ofCoeffList_cons,ih (divX g) (fun i hi => by rw [coeff_divX,endg _ (by omega)])
        (fun i => by rw [coeff_divX]; exact small _),mul_comm,add_comm,divX_mul_X_add]

theorem coeff_bound {l : List ℤ} (nz : ofCoeffList l ≠ 0) {g : ℤ[X]}
    (hg : g ∣ ofCoeffList l) (i : ℕ) : (g.coeff i).natAbs ≤ height l := by
  let j := Int.castRingHom ℂ
  have inj : Function.Injective j := Int.cast_injective
  have deg := degree_bound nz
  have le := natDegree_le_of_dvd hg nz
  have m : ((ofCoeffList l).map j).mahlerMeasure ≤ (mass l : ℝ) := by
    apply (mahlerMeasure_le_sum_norm_coeff _).trans
    rw [sum_over_range' _ (fun _ => norm_zero) l.length (by
      rw [natDegree_map_eq_of_injective inj]; exact deg)]
    simp [mass,coeff_map,coeff_ofCoeffList,j]
  obtain ⟨q,hq⟩ := hg
  have nq : q ≠ 0 := by intro e; simp [e] at hq; exact nz hq
  have mo : 1 ≤ (q.map j).mahlerMeasure := by
    apply one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
    rw [leadingCoeff_map_of_injective inj]
    simp only [j,Int.coe_castRingHom,Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr nq)
  have bound := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i
    (g.map j) (q.map j) mo
  rw [← Polynomial.map_mul,← hq,natDegree_map_eq_of_injective inj,coeff_map] at bound
  have le' : g.natDegree.choose i ≤ 2^l.length :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have he := bound.trans (mul_le_mul (Nat.cast_le.mpr le') m (mahlerMeasure_nonneg _) (by positivity))
  simp only [j,Int.coe_castRingHom,Complex.norm_intCast] at he
  unfold height
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs]
  exact_mod_cast he

def sample (l : List ℤ) := atInt (base (height l)) l

theorem recover {l : List ℤ} (nz : ofCoeffList l ≠ 0) {g : ℤ[X]} (hg : g ∣ ofCoeffList l) :
    ofCoeffList (digits (height l) l.length (eval (base (height l)) g)) = g :=
  unpack _ _ _ (fun _ hi => coeff_eq_zero_of_natDegree_lt
    ((lt_of_le_of_lt (natDegree_le_of_dvd hg nz) (degree_bound nz)).trans_le hi)) (coeff_bound nz hg)

theorem sample_ne {l : List ℤ} (nz : ofCoeffList l ≠ 0) : sample l ≠ 0 := by
  rw [sample,atInt_spec]
  intro e
  apply nz
  rw [← recover nz (dvd_refl _),e]
  simpa using unpack (height l) l.length 0 (by simp) (by simp)

def pairs (v : ℤ) : List ℤ :=
  ((integers (Nat.sqrt v.natAbs)).filter (fun a => decide (a ∣ v))).flatMap
    fun a => [a,v/a]

theorem mem_pairs {a v : ℤ} (nv : v ≠ 0) (h : a ∣ v) : a ∈ pairs v := by
  obtain ⟨u,rfl⟩ := h
  by_cases le : a.natAbs ≤ Nat.sqrt (a*u).natAbs
  · exact List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr ⟨integers_mem le,
      decide_eq_true (dvd_mul_right _ _)⟩,List.mem_cons_self⟩
  have hu : u.natAbs ≤ Nat.sqrt (a*u).natAbs := by
    rw [Nat.le_sqrt,Int.natAbs_mul] at le ⊢
    exact Nat.mul_le_mul_right _ (le_of_not_ge (fun ge => le (Nat.mul_le_mul_left _ ge)))
  exact List.mem_flatMap.mpr ⟨u,List.mem_filter.mpr ⟨integers_mem hu,
    decide_eq_true (dvd_mul_left _ _)⟩,by simp [Int.mul_ediv_cancel _ (right_ne_zero_of_mul nv)]⟩

def pool (d : ℕ) (l : List ℤ) : List Code :=
  let h := height l
  ((pairs (sample l)).map fun v => Fast.trim (liftInt (digits h l.length v))).filter
    (fun u => !equalCode u [] && decide (u.length ≤ d+1))

theorem pool_small {d : ℕ} {l : List ℤ} {u : Code} (h : u ∈ pool d l) :
    ofCoeffList u ≠ 0 ∧ (ofCoeffList u).natDegree ≤ d := by
  have he := (List.mem_filter.mp h).2
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, equalCode_spec,
    ofCoeffList_nil,decide_eq_true_eq] at he
  refine ⟨he.1,?_⟩
  by_contra! hge
  exact (leadingCoeff_ne_zero.mpr he.1 (coeff_natDegree.symm.trans (Fast.coeff_high u (by omega))))

theorem pool_complete {d : ℕ} {b : Code} (nz : ofCoeffList b ≠ 0) {B : ℚ[X]}
    (ir : Irreducible B) (hd : B ∣ ofCoeffList b) (le : B.natDegree ≤ d) :
    ∃ u ∈ pool d (clear b), B ∣ ofCoeffList u := by
  have h : B ∣ (ofCoeffList (clear b)).map (Int.castRingHom ℚ) := by
    rw [(clearing b).2]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨g,hg,a,ha,e⟩ := integral_divisor ir h
  let l := clear b
  let v := eval (base (height l)) g
  let u := liftInt (digits (height l) l.length v)
  have eq : ofCoeffList u = C a * B := by
    unfold u v
    rw [liftInt,← map_ofCoeffList,recover (clearnz nz) hg,e]
  have nu := mul_ne_zero (C_ne_zero.mpr ha) ir.ne_zero
  obtain ⟨t,s,ht,hs⟩ := trim_end u (by rwa [eq])
  have he := (Fast.trim_spec u).trans eq
  have len : (Fast.trim u).length ≤ d+1 := by
    rw [ht,scaled _ hs] at he
    have he' := congrArg natDegree he
    rw [natDegree_C_mul hs,natDegree_C_mul ha,monicCode,(monic_list _).2,List.length_map] at he'
    simp [ht,he',le]
  refine ⟨Fast.trim u,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨v,
    mem_pairs (sample_ne (clearnz nz)) ?_,rfl⟩,?_⟩,by rw [he]; exact dvd_mul_left _ _⟩
  · rw [sample,atInt_spec]
    exact map_dvd (evalRingHom _) hg
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, equalCode_spec,
    ofCoeffList_nil,decide_eq_true_eq,he]
  exact ⟨nu,len⟩

end AEC.RootCert.Radix

#print axioms AEC.RootCert.Radix.mass
#print axioms AEC.RootCert.Radix.height
#print axioms AEC.RootCert.Radix.base
#print axioms AEC.RootCert.Radix.digits
#print axioms AEC.RootCert.Radix.length_digits
#print axioms AEC.RootCert.Radix.degree_bound
#print axioms AEC.RootCert.Radix.unpack
#print axioms AEC.RootCert.Radix.coeff_bound
#print axioms AEC.RootCert.Radix.sample
#print axioms AEC.RootCert.Radix.recover
#print axioms AEC.RootCert.Radix.sample_ne
#print axioms AEC.RootCert.Radix.pairs
#print axioms AEC.RootCert.Radix.mem_pairs
#print axioms AEC.RootCert.Radix.pool
#print axioms AEC.RootCert.Radix.pool_small
#print axioms AEC.RootCert.Radix.pool_complete
