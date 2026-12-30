import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Int.Basic
import CoverageKernel
import RootCertificates
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.IntermediateField.Algebraic

set_option warningAsError true

namespace AEC.RootCert
open Polynomial ComplexCase

theorem monic_list {R : Type} [CommRing R] [Nontrivial R] (l : List R) :
    (ofCoeffList (l ++ [1])).Monic ∧ (ofCoeffList (l ++ [1])).natDegree = l.length := by
  have h : (ofCoeffList (l ++ [1])).natDegree ≤ l.length := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_eq_none
      (show (l ++ [1]).length ≤ i by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
    rfl
  have hc : (ofCoeffList (l ++ [1])).coeff l.length = 1 := by
    rw [coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
    simp
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ h hc,
    natDegree_eq_of_le_of_coeff_ne_zero h (by rw [hc]; exact one_ne_zero)⟩

noncomputable def rationalBlock (b : Block) : ℚ[X] :=
  (ofCoeffList (b.low ++ [1])).map (Int.castRingHom ℚ)

theorem block_irreducible {d : ℕ} {b : Block} (hb : blockOK d b = true) :
    Irreducible (rationalBlock b) ∧ (rationalBlock b).Monic ∧
    ¬ (rationalBlock b).natDegree ∣ d := by
  simp only [blockOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
  obtain ⟨⟨hp,hl,hd,hc⟩,hdiv⟩ := hb
  have prime : Prime (b.prime : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  let P := Ideal.span ({(b.prime : ℤ)} : Set ℤ)
  have hP : P.IsPrime := (Ideal.span_singleton_prime prime.ne_zero).mpr prime
  obtain ⟨mon,deg⟩ := monic_list b.low
  have hi : Irreducible (ofCoeffList (b.low ++ [1])) := by
    refine irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ mon.isPrimitive
    · rw [mon.leadingCoeff]
      exact (Ideal.ne_top_iff_one _).mp hP.ne_top
    · intro i h
      have hi : i < b.low.length := by rw [← deg]; exact coe_lt_degree.mp h
      rw [coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
        List.getElem?_eq_getElem hi]
      exact Ideal.mem_span_singleton.mpr (hdiv _ (List.getElem_mem hi))
    · exact natDegree_pos_iff_degree_pos.mp (by rw [deg]; exact hl)
    · unfold P
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_ofCoeffList,
        List.getD_eq_getElem?_getD, List.getElem?_append_left hl]
      simpa only [List.getD_eq_getElem?_getD] using hc
  refine ⟨(IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp hi,
    mon.map _, ?_⟩
  rw [rationalBlock, natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective), deg]
  exact hd

variable {z w : ℂ} {low : Code}

/-- The marked generator fixes the field. A root of an irreducible rational
polynomial inside that field must have degree dividing the field degree. -/
theorem degree_divides (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z)
    {f : ℚ[X]} (hi : Irreducible f) (mon : f.Monic)
    (hw : w ∈ GeneratedField z) (root : aeval w f = 0) :
    f.natDegree ∣ low.length := by
  have hle : GeneratedField w ≤ GeneratedField z :=
    IntermediateField.adjoin_simple_le_iff.mpr hw
  have dvd := IntermediateField.finrank_dvd_of_le_right hle
  have iw : IsIntegral ℚ w := ⟨f,mon,root⟩
  unfold GeneratedField at dvd
  rw [IntermediateField.adjoin.finrank iw, IntermediateField.adjoin.finrank hz.isIntegral,
    ← minpoly.eq_of_irreducible_of_monic hi root mon, ← hm, monicCode,
    (monic_list low).2] at dvd
  exact dvd

theorem block_nonzero (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) {b : Block}
    (hb : blockOK low.length b = true) (hw : w ∈ GeneratedField z) :
    aeval (w + val z b.shift) (rationalBlock b) ≠ 0 := by
  obtain ⟨hi,mon,hd⟩ := block_irreducible hb
  exact fun h => hd (degree_divides hz hm hi mon
    ((GeneratedField z).add_mem hw (val_mem z b.shift)) h)

end AEC.RootCert

set_option warningAsError true

namespace AEC.RootCert
open Polynomial ComplexCase

noncomputable def ev (z y : ℂ) : Equation → ℂ
  | [] => 0
  | a :: p => val z a + y * ev z y p

variable {z w : ℂ} {low : Code} {p : Equation} {menu : List ProofCode}

theorem ev_spec (z y : ℂ) (p : Equation) :
    ev z y p = aeval y (equation z p) := by
  induction p with
  | nil => simp [ev, equation]
  | cons a p ih =>
    rw [ev, ih]
    unfold equation
    rw [List.map_cons, ofCoeffList_cons, map_add, map_mul, aeval_X, aeval_C]
    rfl

theorem ev_add (z y : ℂ) (p q : Equation) :
    ev z y (eadd p q) = ev z y p + ev z y q := by
  induction p generalizing q with
  | nil => simp [eadd, ev]
  | cons a p ih =>
    cases q with
    | nil => simp [eadd, ev]
    | cons b q =>
      rw [eadd, ev, ih, ev, ev]
      simp only [plus, val, ofCoeffList_zipWithAll_add, map_add]
      ring

theorem ev_scale (z y : ℂ) (a : Code) (p : Equation) :
    ev z y (scale a p) = val z a * ev z y p := by
  induction p with
  | nil => simp [scale, ev]
  | cons b p ih =>
    change ev z y (times a b :: scale a p) = _
    rw [ev, ih, ev]
    simp only [val, times_spec, map_mul]
    ring

theorem ev_mul (z y : ℂ) (p q : Equation) :
    ev z y (emul p q) = ev z y p * ev z y q := by
  induction p with
  | nil => simp [emul, ev]
  | cons a p ih =>
    rw [emul, ev_add, ev_scale, ev, ih, ev]
    simp only [val, ofCoeffList_nil, map_zero]
    ring

theorem ev_zero (z y : ℂ) (p : Equation)
    (h : p.all (fun c => c.all (fun a => decide (a = 0))) = true) : ev z y p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.all_cons, Bool.and_eq_true, zero_spec] at h
    rw [ev, ih h.2, val, h.1, map_zero, mul_zero, add_zero]

theorem same_sound (z y : ℂ) (p q : Equation) (h : same p q = true) :
    ev z y p = ev z y q := by
  have e := ev_zero z y (eadd p (eneg q)) h
  rw [ev_add, eneg, ev_scale] at e
  simpa [val, ofCoeffList_cons, ← sub_eq_add_neg, sub_eq_zero] using e

theorem ev_translate (z y : ℂ) (t : Code) (l : List ℤ) :
    ev z y (translate t l) =
    aeval (y + val z t) ((ofCoeffList l).map (Int.castRingHom ℚ)) := by
  induction l with
  | nil => simp [translate, ev]
  | cons a l ih =>
    rw [translate, ev_add, ev_mul, ih, ofCoeffList_cons, Polynomial.map_add,
      Polynomial.map_mul, map_C, map_X, map_add, map_mul, aeval_X, aeval_C]
    simp [ev, val, ofCoeffList_cons, add_comm]

theorem ev_blocks (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) (hw : w ∈ GeneratedField z)
    (bs : List Block) (ok : bs.all (blockOK low.length) = true) :
    ev z w (blocks bs) ≠ 0 := by
  induction bs with
  | nil => simp [blocks, ev, val, ofCoeffList_cons]
  | cons b bs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    rw [blocks, ev_mul, ev_translate]
    exact mul_ne_zero (block_nonzero hz hm ok.1 hw) (ih ok.2)

theorem ev_linears (z y : ℂ) (cs : List ProofCode) (h : ev z y (linears cs) = 0) :
    ∃ c ∈ cs, val z c.1 = y := by
  induction cs with
  | nil => simp [linears, ev, val, ofCoeffList_cons] at h
  | cons c cs ih =>
    rw [linears, ev_mul, mul_eq_zero] at h
    rcases h with h | h
    · refine ⟨c, List.mem_cons_self, ?_⟩
      simp [ev, val, times_spec, ofCoeffList_cons] at h
      exact (neg_add_eq_zero.mp h)
    · obtain ⟨d,hd,e⟩ := ih h
      exact ⟨d,List.mem_cons_of_mem _ hd,e⟩

theorem cover_field (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) {cert : CoverProof}
    (ok : verifyCover low p menu cert = true)
    (hw : w ∈ GeneratedField z) (root : aeval w (equation z p) = 0) :
    ∃ d ∈ menu, check (monicCode low) p d = true ∧ val z d.1 = w := by
  simp only [verifyCover, Bool.and_eq_true] at ok
  obtain ⟨⟨checked,hb⟩,hs⟩ := ok
  have h := same_sound z w _ _ hs
  rw [ev_mul, ev_add, ev_mul, ev_scale, ev_spec z w p, root,
    val, hm, minpoly.aeval, zero_mul, zero_mul, zero_add] at h
  obtain ⟨c,hc,e⟩ := ev_linears z w menu
    ((mul_eq_zero.mp h).resolve_right (ev_blocks hz hm hw _ hb))
  exact ⟨c,hc,List.all_eq_true.mp checked c hc,e⟩

theorem verified_covers (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) {cert : CoverProof}
    (ok : verifyCover low p menu cert = true) : Covers z (monicCode low) p menu := by
  intro c hc
  exact cover_field hz hm ok (val_mem z c.1) (sound (by rw [hm,minpoly.aeval]) hc)

/-- A verified cover eliminates the nonzero-target side condition on a miss.
    If the specialized equation vanished identically, 0 would be a field root. -/
theorem covered_miss_iff (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) {cert : CoverProof}
    (ok : verifyCover low p menu cert = true) :
    scan (monicCode low) p menu = none ↔ ¬ ∃ y, FixedRoot z p y := by
  constructor
  · intro miss
    have hp : equation z p ≠ 0 := by
      intro zero
      obtain ⟨c,hc,checkc,_⟩ := cover_field hz hm ok (GeneratedField z).zero_mem
        (by rw [zero, map_zero])
      exact List.find?_eq_none.mp miss c hc checkc
    exact (miss_iff hz hm hp (verified_covers hz hm ok)).mp miss
  · intro no
    cases hs : scan (monicCode low) p menu with
    | none => rfl
    | some c => exact (no ⟨_,scan_sound (by rw [hm,minpoly.aeval]) hs⟩).elim

theorem resolve_absent (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) {proof : Option CoverProof}
    (answer : resolve low p menu proof = .absent) : ¬ ∃ y, FixedRoot z p y := by
  unfold resolve at answer
  split at answer
  · contradiction
  · rename_i hmiss
    cases proof with
    | none => contradiction
    | some cert =>
      simp only at answer
      split at answer
      · rename_i ok
        exact (covered_miss_iff hz hm ok).mp hmiss
      · contradiction

theorem resolve_found (hm : aeval z (ofCoeffList (monicCode low)) = 0)
    {proof : Option CoverProof} {c : ProofCode}
    (answer : resolve low p menu proof = .found c) : FixedRoot z p (val z c.1) := by
  unfold resolve at answer
  split at answer
  · rename_i hit
    cases answer
    exact scan_sound hm hit
  · cases proof <;> simp at answer
    split at answer <;> contradiction

theorem resolve_complete {cert : CoverProof} (ok : verifyCover low p menu cert = true) :
    resolve low p menu (some cert) ≠ .unknown := by
  unfold resolve
  cases scan (monicCode low) p menu <;> simp [ok]

theorem resolve_natural (e : ℂ ≃+* ℂ) (z : ℂ) (low : Code) (p : Equation)
    (cs : List ProofCode) (pr : Option CoverProof) :
    let readAt (x : ℂ) := fun v : Verdict => match v with
      | .found c => some (val x c.1)
      | _ => none
    (readAt z (resolve low p cs pr)).map e = readAt (e z) (resolve low p cs pr) := by
  cases resolve low p cs pr <;> simp [val_map]


/-- Instantiate both input minimality and the exclusion proof without a
    factorization oracle, for either conjugate of the square root of two. -/
theorem sqrt_two_exclusion (s : ℂ) (hs : s^2 = 2) :
    ¬ ∃ y : ℂ, y^2 = s ∧ ∀ e : ℂ ≃+* ℂ, e s = s → e y = y := by
  let b : Block := ⟨2,[-2,0],[]⟩
  obtain ⟨hi,mon,_⟩ := block_irreducible (d := 1) (b := b) (by decide +kernel)
  have he : rationalBlock b = ofCoeffList (monicCode [-2,0]) := by
    norm_num [b, rationalBlock, monicCode, map_ofCoeffList]
  have ha : aeval s (rationalBlock b) = 0 := by
    rw [he]
    norm_num [monicCode, ofCoeffList_cons]
    linear_combination hs
  have hz : IsAlgebraic ℚ s := ⟨_,mon.ne_zero,ha⟩
  have hm := he.symm.trans (minpoly.eq_of_irreducible_of_monic hi ha mon)
  have no := resolve_absent hz hm (p := [[0,-1],[],[1]]) (menu := [])
    (proof := some ⟨[⟨2,[-2,0,0,0],[]⟩],[[0,1],[],[1]],[[1]]⟩) (by decide +kernel)
  rintro ⟨y,hy,fixed⟩
  apply no
  refine ⟨y,?_,fixed⟩
  rw [← ev_spec]
  norm_num [ev, val, ofCoeffList_cons]
  linear_combination hy

end AEC.RootCert

#print axioms AEC.RootCert.monic_list
#print axioms AEC.RootCert.rationalBlock
#print axioms AEC.RootCert.block_irreducible
#print axioms AEC.RootCert.degree_divides
#print axioms AEC.RootCert.block_nonzero
#print axioms AEC.RootCert.ev
#print axioms AEC.RootCert.ev_spec
#print axioms AEC.RootCert.ev_add
#print axioms AEC.RootCert.ev_scale
#print axioms AEC.RootCert.ev_mul
#print axioms AEC.RootCert.ev_zero
#print axioms AEC.RootCert.same_sound
#print axioms AEC.RootCert.ev_translate
#print axioms AEC.RootCert.ev_blocks
#print axioms AEC.RootCert.ev_linears
#print axioms AEC.RootCert.cover_field
#print axioms AEC.RootCert.verified_covers
#print axioms AEC.RootCert.covered_miss_iff
#print axioms AEC.RootCert.resolve_absent
#print axioms AEC.RootCert.resolve_found
#print axioms AEC.RootCert.resolve_complete
#print axioms AEC.RootCert.resolve_natural
#print axioms AEC.RootCert.sqrt_two_exclusion
