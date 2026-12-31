import FastProposal

set_option warningAsError true

namespace AEC.RootCert.Fast
open Polynomial ComplexCase

theorem trim_spec (l : Code) : ofCoeffList (trim l) = ofCoeffList l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [trim]
    split
    · rename_i h
      rw [ofCoeffList_cons, ← ih, h.1, h.2]
      simp
    · rw [ofCoeffList_cons, ofCoeffList_cons, ih]

theorem coeff_high (l : Code) {i : ℕ} (hi : l.length ≤ i) :
    (ofCoeffList l).coeff i = 0 := by
  rw [coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rfl

theorem clip (low v : Code) (hv : v.length ≤ low.length + 1) :
    ofCoeffList ((sub v ((monicCode low).map (v.getD low.length 0 * ·))).take low.length) =
      ofCoeffList v - C (v.getD low.length 0) * ofCoeffList (monicCode low) := by
  ext i
  by_cases hi : i < low.length
  · rw [← ofCoeffList_map_mul, ← ofCoeffList_zipWithAll_sub, sub, coeff_ofCoeffList,
      coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hi, List.getD_eq_getElem?_getD]
  rw [coeff_high _ ((List.length_take_le _ _).trans (Nat.le_of_not_gt hi)),
    coeff_sub, coeff_C_mul]
  by_cases he : i = low.length
  · subst i
    rw [coeff_ofCoeffList, monicCode, coeff_ofCoeffList, List.getD_eq_getElem?_getD
      (l := low ++ [1]), List.getElem?_append_right le_rfl]
    simp
  rw [coeff_high v (by omega), coeff_high (monicCode low) (by
    simp only [monicCode,List.length_append,List.length_cons,List.length_nil]; omega)]
  simp

theorem byMonic_spec (low l : Code) :
    (byMonic low l).2.length ≤ low.length ∧
    ofCoeffList l = ofCoeffList (monicCode low) * ofCoeffList (byMonic low l).1 +
      ofCoeffList (byMonic low l).2 := by
  induction l with
  | nil => simp [byMonic]
  | cons a l ih =>
    obtain ⟨hlen,eq⟩ := ih
    rw [byMonic]
    refine ⟨List.length_take_le _ _, ?_⟩
    dsimp only
    rw [clip _ _ (by simp [hlen]), ofCoeffList_cons, ofCoeffList_cons, ofCoeffList_cons, eq]
    ring

/-- For a fixed expression the computed quotient works whenever any quotient does.
    This holds even for reducible monic inputs. -/
theorem local_complete (low : Code) (p : Equation) (r : Code) :
    check (monicCode low) p (localProof low p r) = true ↔
      ∃ q, check (monicCode low) p (r,q) = true := by
  constructor
  · exact fun ok => ⟨_,ok⟩
  rintro ⟨q,hq⟩
  have h := (check_spec _ _ _).mp hq
  obtain ⟨len,eq⟩ := byMonic_spec low (substCode r p)
  let t := byMonic low (substCode r p)
  have hd : ofCoeffList (monicCode low) ∣ ofCoeffList t.2 := by
    refine ⟨ofCoeffList q - ofCoeffList t.1, ?_⟩
    rw [mul_sub, ← show ofCoeffList (substCode r p) = _ from h, eq, add_sub_cancel_left]
  have hz : ofCoeffList t.2 = 0 := by
    by_contra hn
    have le := natDegree_le_of_dvd hd hn
    rw [monicCode, (monic_list low).2] at le
    exact (leadingCoeff_ne_zero.mpr hn) (coeff_natDegree.symm.trans (coeff_high _ (len.trans le)))
  apply (check_spec _ _ _).mpr
  change ofCoeffList (substCode r p) = ofCoeffList (monicCode low) * ofCoeffList (trim t.1)
  rw [trim_spec]
  exact eq.trans (congrArg (_ + ·) hz |>.trans (add_zero _))

variable {budget : Budget} {low : Code} {p : Equation} {e : Evidence}
    {g : GeneralProof} {z : ℂ}

theorem cover_ok (h : cover? budget low p = some g) : verifyGeneral low p g = true :=
  (Option.filter_eq_some_iff.mp h).2

theorem evidence_ok (h : evidence? budget low p = some e) : accepts low p e = true := by
  unfold evidence? at h
  dsimp only at h
  split at h
  · rename_i c hc
    obtain ⟨r,_,hr⟩ := List.exists_of_findSome?_eq_some hc
    cases h
    split at hr
    · cases hr
      assumption
    · contradiction
  · obtain ⟨proof,hp,rfl⟩ := Option.map_eq_some_iff.mp h
    exact cover_ok hp

theorem linear_fast (budget : Budget) (quick : budget.quick = true) (low a : Code) :
    evidence? budget low [a,[1]] = some (.inl (localProof low [a,[1]] (a.map (-·)))) := by
  have ok : check (monicCode low) [a,[1]] (localProof low [a,[1]] (a.map (-·))) = true := by
    apply (local_complete _ _ _).mpr
    refine ⟨[],(check_spec _ _ _).mpr ?_⟩
    simp [substCode,plus,ofCoeffList_zipWithAll_add,times_spec,ofCoeffList_cons,ofCoeffList_map_neg]
  have hs : probes low [a,[1]] = [a.map (-·)] := rfl
  simp [evidence?,quick,hs,ok]

/-- Call the old search only after a miss. Matching keeps the fallback lazy. -/
def generate (budget : Budget) (low : Code) (p : Equation) (h : Valid low) : Evidence :=
  match evidence? budget low p with
  | some answer => answer
  | none => RootCert.generate low p [] h

def generateCover (budget : Budget) (low : Code) (p : Equation) (h : NonzeroInput low p) :
    GeneralProof :=
  match cover? budget low p with
  | some proof => proof
  | none => RootCert.generateCover low p [] h

def select (budget : Budget) (low : Code) (p : Equation) (h : Valid low) : Option ProofCode :=
  result low p (generate budget low p h)

theorem generated_cover_ok (budget : Budget) (low : Code) (p : Equation)
    (h : NonzeroInput low p) : verifyGeneral low p (generateCover budget low p h) = true := by
  unfold generateCover
  split
  · exact cover_ok (by assumption)
  · exact RootCert.generated_cover_ok _ _ _ _

theorem generated_covers (budget : Budget) (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) (h : NonzeroInput low p) :
    Covers z (monicCode low) p (generateCover budget low p h).1 :=
  general_covers hz hm (generated_cover_ok _ _ _ _)

/-- Semantic equivalence with #5 supplied with the computed singleton hint on success. -/
theorem generate_eq (budget : Budget) (low : Code) (p : Equation) (h : Valid low) :
    generate budget low p h =
      RootCert.generate low p (evidence? budget low p).toList h := by
  unfold generate
  cases he : evidence? budget low p with
  | none => rfl
  | some e =>
    have hz : Nat.find (terminates h p [e]) = 0 :=
      (Nat.find_eq_zero _).mpr (show accepts low p e = true from evidence_ok he)
    change e = trial [e] (Nat.find (terminates h p [e]))
    rw [hz]
    rfl

theorem generated_ok (budget : Budget) (low : Code) (p : Equation) (h : Valid low) :
    accepts low p (generate budget low p h) = true := by
  rw [generate_eq]
  exact RootCert.generated_ok _ _ _ _

theorem select_sound (hm : ofCoeffList (monicCode low) = minpoly ℚ z)
    {c : ProofCode} {h : Valid low} (found : select budget low p h = some c) :
    FixedRoot z p (val z c.1) := by
  rw [select, generate_eq] at found
  exact RootCert.select_sound hm (hints := (evidence? budget low p).toList) (h := h) found

theorem select_absent_iff (budget : Budget) (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) (p : Equation) (h : Valid low) :
    select budget low p h = none ↔ ¬ ∃ w, FixedRoot z p w := by
  rw [select, generate_eq]
  exact RootCert.select_absent_iff hz hm p _ h

theorem absence_agrees (budget : Budget) (low : Code) (p : Equation) (h : Valid low)
    (hints : List Evidence) :
    select budget low p h = none ↔ RootCert.select low p hints h = none := by
  obtain ⟨z,hz,hm⟩ := h
  exact (select_absent_iff budget hz hm _ _).trans (RootCert.select_absent_iff hz hm _ _ _).symm

theorem select_natural (σ : ℂ ≃+* ℂ) (z : ℂ) (budget : Budget) (low : Code)
    (p : Equation) (h : Valid low) :
    ((select budget low p h).map (fun c => val z c.1)).map σ =
      (select budget low p h).map (fun c => val (σ z) c.1) := by
  cases select budget low p h <;> simp [val_map]

/-- Replay precisely an initial segment of either unhinted search from #5. -/
def inspectTrials {α : Type} [Encodable α] [Inhabited α] (test : α → Bool) :
    ℕ → ℕ → Option (ℕ × α)
  | 0, _ => none
  | n+1, i =>
    let candidate : α := trial [] i
    if test candidate then some (i,candidate) else inspectTrials test n (i+1)

theorem inspectTrials_spec {α : Type} [Encodable α] [Inhabited α] (test : α → Bool)
    (h : ∃ j, test (trial [] j) = true) (n i : ℕ) (hi : i ≤ Nat.find h) :
    inspectTrials test n i =
      if Nat.find h < i+n then some (Nat.find h, trial [] (Nat.find h)) else none := by
  induction n generalizing i with
  | zero => simp [inspectTrials, Nat.not_lt.mpr hi]
  | succ n ih =>
    by_cases he : i = Nat.find h
    · subst i
      rw [inspectTrials]
      simp [Nat.find_spec h]
    have neg : ¬ test (trial [] i) = true := Nat.find_min h (lt_of_le_of_ne hi he)
    rw [inspectTrials, ite_eq_right neg, ih _ (by omega),
      show i + 1 + n = i + (n + 1) by omega]

def bounded (low : Code) (p : Equation) := inspectTrials (accepts low p)

theorem bounded_spec (low : Code) (p : Equation) (h : Valid low) (n : ℕ) :
    bounded low p n 0 =
      if Nat.find (terminates h p []) < n then
        some (Nat.find (terminates h p []),RootCert.generate low p [] h)
      else none := by
  simpa only [zero_add, bounded, RootCert.generate] using
    inspectTrials_spec (accepts low p) (terminates h p []) n 0 (Nat.zero_le _)

theorem bounded_cover_spec (low : Code) (p : Equation) (h : NonzeroInput low p) (n : ℕ) :
    inspectTrials (verifyGeneral low p) n 0 =
      if Nat.find (cover_terminates h []) < n then
        some (Nat.find (cover_terminates h []),RootCert.generateCover low p [] h)
      else none := by
  simpa only [zero_add, RootCert.generateCover] using
    inspectTrials_spec (verifyGeneral low p) (cover_terminates h []) n 0 (Nat.zero_le _)

theorem capped_iff (low : Code) (p : Equation) (h : Valid low) (n : ℕ) :
    bounded low p n 0 = none ↔ n ≤ Nat.find (terminates h p []) := by
  rw [bounded_spec low p h n]
  split <;> simp_all

end AEC.RootCert.Fast

#print axioms AEC.RootCert.Fast.trim_spec
#print axioms AEC.RootCert.Fast.coeff_high
#print axioms AEC.RootCert.Fast.clip
#print axioms AEC.RootCert.Fast.byMonic_spec
#print axioms AEC.RootCert.Fast.local_complete
#print axioms AEC.RootCert.Fast.cover_ok
#print axioms AEC.RootCert.Fast.evidence_ok
#print axioms AEC.RootCert.Fast.linear_fast
#print axioms AEC.RootCert.Fast.generate
#print axioms AEC.RootCert.Fast.generateCover
#print axioms AEC.RootCert.Fast.select
#print axioms AEC.RootCert.Fast.generated_cover_ok
#print axioms AEC.RootCert.Fast.generated_covers
#print axioms AEC.RootCert.Fast.generate_eq
#print axioms AEC.RootCert.Fast.generated_ok
#print axioms AEC.RootCert.Fast.select_sound
#print axioms AEC.RootCert.Fast.select_absent_iff
#print axioms AEC.RootCert.Fast.absence_agrees
#print axioms AEC.RootCert.Fast.select_natural
#print axioms AEC.RootCert.Fast.inspectTrials
#print axioms AEC.RootCert.Fast.inspectTrials_spec
#print axioms AEC.RootCert.Fast.bounded
#print axioms AEC.RootCert.Fast.bounded_spec
#print axioms AEC.RootCert.Fast.bounded_cover_spec
#print axioms AEC.RootCert.Fast.capped_iff
