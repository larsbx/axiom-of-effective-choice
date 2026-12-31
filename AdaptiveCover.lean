import Relations
import RationalFactors

set_option warningAsError true

namespace AEC.RootCert.Adaptive
open Polynomial ComplexCase

variable {z : ℂ} {low : Code} {p : Equation}

/-- Rational shifts and coefficients of increasing height. -/
def rationals (n : ℕ) : Code :=
  ((integers n).flatMap fun a : ℤ => (List.range n).map fun i => (a : ℚ) / ↑(i+1)).dedup

theorem rationals_mem (a : ℚ) : ∃ N, ∀ n ≥ N, a ∈ rationals n := by
  refine ⟨max a.num.natAbs a.den,fun n hn => ?_⟩
  have := a.den_pos
  rw [rationals,List.mem_dedup]
  refine List.mem_flatMap.mpr ⟨a.num,integers_mem (x := a.num) (n := n) (by omega),List.mem_map.mpr
    ⟨a.den-1,List.mem_range.mpr (by omega),?_⟩⟩
  rw [Nat.sub_add_cancel (by omega),Rat.num_div_den]

/-- Field elements only. All quotients are computed by division or elimination. -/
def expressions (n : ℕ) : ℕ → List Code
  | 0 => [[]]
  | d+1 =>
    let rest := expressions n d
    [] :: (rationals n).flatMap (fun a => rest.map (a :: ·))

theorem expressions_mem (r : Code) (d : ℕ) (len : r.length ≤ d) :
    ∃ N, ∀ n ≥ N, r ∈ expressions n d := by
  induction r generalizing d with
  | nil => exact ⟨0,fun n _ => by cases d <;> simp [expressions]⟩
  | cons a r ih =>
    cases d with
    | zero => simp at len
    | succ d =>
      obtain ⟨N,hN⟩ := ih d (by simpa using len)
      obtain ⟨M,hM⟩ := rationals_mem a
      exact ⟨max M N, fun n hn => List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
        ⟨a,hM n (by omega),List.mem_map.mpr ⟨r,hN n (by omega),rfl⟩⟩))⟩

def hits (low : Code) (p : Equation) (n : ℕ) :=
  ((expressions n low.length).map (Fast.localProof low p)).filter (check (monicCode low) p)

/-- Reduce a field root to at most d coordinates before raising their height. -/
theorem eventually_hit (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z)
    {w : ℂ} (mem : w ∈ GeneratedField z) (root : aeval w (equation z p) = 0) :
    ∃ N, ∀ n ≥ N, ∃ c ∈ hits low p n, val z c.1 = w := by
  obtain ⟨r,hr⟩ := represent hz mem
  obtain ⟨len,eq⟩ := Fast.byMonic_spec low r
  let t := (Fast.byMonic low r).2
  have hv : val z t = w := by
    rw [val,eq,hm,map_add,map_mul,minpoly.aeval,zero_mul,zero_add] at hr
    exact hr
  obtain ⟨N,hN⟩ := expressions_mem t _ len
  refine ⟨N,fun n hn => ⟨Fast.localProof low p t,
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hN n hn,rfl⟩,?_⟩,hv⟩⟩
  have hd : minpoly ℚ z ∣ ofCoeffList (substCode t p) := by
    apply minpoly.dvd
    rw [subst_spec,hv,root]
  obtain ⟨q,hq⟩ := hd
  exact (Fast.local_complete _ _ _).mpr ⟨q.coeffList.reverse,(check_spec _ _ _).mpr
    (by simpa only [hm,ofCoeffList_reverse_coeffList] using hq)⟩

def blocks (low : Code) (p : Equation) (n : ℕ) :=
  (0 :: rationals (n / 4)).dedup.flatMap fun c =>
    (relation low p n c).toList.flatMap (factors low.length c)

theorem hit_zero {cs : List ProofCode} {c : ProofCode} (hc : c ∈ cs) :
    ev z (val z c.1) (linears cs) = 0 := by
  induction cs with
  | nil => contradiction
  | cons a cs ih =>
    rw [linears,ev_mul]
    rcases List.mem_cons.mp hc with rfl | h
    · simp [ev,val,times_spec,ofCoeffList_cons]
    rw [ih h,mul_zero]

theorem block_zero {bs : List Exclusion} {b : Exclusion} {w : ℂ} (hb : b ∈ bs)
    (he : aeval (w + b.1 * z) (ofCoeffList (monicCode b.2.1)) = 0) :
    ev z w (product bs) = 0 := by
  induction bs with
  | nil => contradiction
  | cons a bs ih =>
    rw [product,ev_mul,shiftBy_spec]
    rcases List.mem_cons.mp hb with rfl | h
    · rw [he,zero_mul]
    rw [ih h,mul_zero]

noncomputable def batch (z : ℂ) (low : Code) (p : Equation) (n : ℕ) :=
  equation z (linears (hits low p n)) * equation z (product (blocks low p n))

theorem eventually_factor (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) (hp : equation z p ≠ 0)
    {f : (GeneratedField z)[X]} (hi : Irreducible f) (hd : f ∣ equation z p) :
    ∃ N, ∀ n ≥ N, f ∣ batch z low p n := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ f (degree_pos_of_irreducible hi).ne'
  have alg : IsAlgebraic (GeneratedField z) w := ⟨f,hi.ne_zero,hw⟩
  have dvd : ∀ g : (GeneratedField z)[X], aeval w g = 0 → f ∣ g := by
    intro g hg
    exact dvd_trans ((minpoly.irreducible alg.isIntegral).dvd_symm hi
      (minpoly.dvd (GeneratedField z) w hw)) (minpoly.dvd (GeneratedField z) w hg)
  have := IntermediateField.adjoin.finiteDimensional hz.isIntegral
  have aw : IsAlgebraic ℚ w := alg.restrictScalars ℚ
  have root := aeval_eq_zero_of_dvd_aeval_eq_zero hd hw
  by_cases mem : w ∈ GeneratedField z
  · obtain ⟨N,hN⟩ := eventually_hit hz hm mem root
    refine ⟨N,fun n hn => dvd_mul_of_dvd_left (dvd _ ?_) _⟩
    obtain ⟨c,hc,e⟩ := hN n hn
    rw [← ev_spec,← e]
    exact hit_zero hc
  · obtain ⟨c,ht,deg⟩ := shift_degree hz aw mem
    rw [← hm,monicCode,(monic_list low).2] at deg
    obtain ⟨N,hN⟩ := relation_exists hz hm hp c
    obtain ⟨M,hM⟩ := rationals_mem c
    refine ⟨max N (4*M),fun n hn => dvd_mul_of_dvd_right (dvd _ ?_) _⟩
    obtain ⟨b,hb⟩ := hN n (by omega)
    obtain ⟨nb,atRoot⟩ := relation_spec hm root hb
    obtain ⟨x,hx,ex,ey⟩ := factors_complete nb (minpoly.irreducible ht.isIntegral)
      (minpoly.monic ht.isIntegral) (minpoly.dvd ℚ _ atRoot) deg c
    rw [← ev_spec]
    apply block_zero (b := x)
    · exact List.mem_flatMap.mpr ⟨c,List.mem_dedup.mpr (List.mem_cons.mpr
        (.inr (hM (n/4) (by omega)))),List.mem_flatMap.mpr
        ⟨b,by simp [hb],hx⟩⟩
    rw [ex,ey,minpoly.aeval]

def copies {α : Type} (xs : List α) : ℕ → List α
  | 0 => []
  | n+1 => xs ++ copies xs n

theorem copies_all {α : Type} {xs : List α} {test : α → Bool}
    (h : ∀ x ∈ xs, test x = true) (k : ℕ) : (copies xs k).all test = true := by
  induction k with
  | zero => rfl
  | succ k ih => simp [copies,ih,List.all_eq_true.mpr h]

noncomputable def multiple (z : ℂ) (low : Code) (p : Equation) (n k : ℕ) :=
  equation z (linears (copies (hits low p n) k)) *
    equation z (product (copies (blocks low p n) k))

theorem multiple_succ (n k : ℕ) :
    multiple z low p n (k+1) = batch z low p n * multiple z low p n k := by
  simp only [multiple,batch,copies,linears_append,product_append]
  exact mul_mul_mul_comm _ _ _ _

/-- Every irreducible occurrence gets a copy, even if several have the same root. -/
theorem eventually_divides (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) (hp : equation z p ≠ 0)
    (f : (GeneratedField z)[X]) (hd : f ∣ equation z p) :
    ∃ N, ∀ n ≥ N, ∀ k ≥ N, f ∣ multiple z low p n k := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hp (zero_dvd_iff.mp hd)).elim
  | unit u hu => exact ⟨0,fun _ _ _ _ => hu.dvd⟩
  | mul a i _ hi ih =>
    obtain ⟨N,hN⟩ := eventually_factor hz hm hp hi (dvd_trans (dvd_mul_right _ _) hd)
    obtain ⟨M,hM⟩ := ih (dvd_trans (dvd_mul_left _ _) hd)
    refine ⟨max N (M+1),fun n hn k hk => ?_⟩
    cases k with
    | zero => omega
    | succ k =>
      rw [multiple_succ]
      exact mul_dvd_mul (hN n (by omega)) (hM n (by omega) k (by omega))

/-- Freeze a batch while increasing the degree bound for its two quotients. -/
def build (low : Code) (p : Equation) (i k : ℕ) :=
  attempt low p k (copies (hits low p i) i) (copies (blocks low p i) i)

theorem build_complete (h : NonzeroInput low p) :
    ∃ i K, ∀ k ≥ K, verifyGeneral low p (build low p i k) = true := by
  obtain ⟨z,hz,hm,hp⟩ := h
  obtain ⟨i,hi⟩ := eventually_divides hz hm hp _ (dvd_refl _)
  refine ⟨i,attempt_complete hz hm _ _ (copies_all ?_ _) (copies_all ?_ _)
    (hi i le_rfl i le_rfl)⟩
  · exact fun _ h => (List.mem_filter.mp h).2
  intro x hx
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hx
  obtain ⟨_,_,hb⟩ := List.mem_flatMap.mp h
  exact factors_ok hb

def arithmetic (low : Code) (p : Equation) (k : ℕ) : Option GeneralProof :=
  (List.range (k+1)).findSome? fun i =>
    let g := build low p i (k + 3*i)
    if verifyGeneral low p g then some g else none

theorem arithmetic_ok {k : ℕ} {g : GeneralProof} (h : arithmetic low p k = some g) :
    verifyGeneral low p g = true := by
  obtain ⟨i,_,he⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at he
  split at he
  · cases he; assumption
  contradiction

theorem arithmetic_complete (h : NonzeroInput low p) :
    ∃ k g, arithmetic low p k = some g := by
  obtain ⟨i,K,hK⟩ := build_complete h
  let k := max i K
  refine ⟨k,?_⟩
  cases e : arithmetic low p k with
  | some g => exact ⟨g,rfl⟩
  | none =>
    have bad := List.findSome?_eq_none_iff.mp e i (List.mem_range.mpr
      (show i < k+1 by unfold k; omega))
    simp [hK (k + 3*i) (by unfold k; omega)] at bad

end AEC.RootCert.Adaptive

#print axioms AEC.RootCert.Adaptive.rationals
#print axioms AEC.RootCert.Adaptive.rationals_mem
#print axioms AEC.RootCert.Adaptive.expressions
#print axioms AEC.RootCert.Adaptive.expressions_mem
#print axioms AEC.RootCert.Adaptive.hits
#print axioms AEC.RootCert.Adaptive.eventually_hit
#print axioms AEC.RootCert.Adaptive.blocks
#print axioms AEC.RootCert.Adaptive.hit_zero
#print axioms AEC.RootCert.Adaptive.block_zero
#print axioms AEC.RootCert.Adaptive.batch
#print axioms AEC.RootCert.Adaptive.eventually_factor
#print axioms AEC.RootCert.Adaptive.copies
#print axioms AEC.RootCert.Adaptive.copies_all
#print axioms AEC.RootCert.Adaptive.multiple
#print axioms AEC.RootCert.Adaptive.multiple_succ
#print axioms AEC.RootCert.Adaptive.eventually_divides
#print axioms AEC.RootCert.Adaptive.build
#print axioms AEC.RootCert.Adaptive.build_complete
#print axioms AEC.RootCert.Adaptive.arithmetic
#print axioms AEC.RootCert.Adaptive.arithmetic_ok
#print axioms AEC.RootCert.Adaptive.arithmetic_complete
