import GeneralCover
import Mathlib.Data.Rat.Encodable

set_option warningAsError true

namespace AEC.RootCert
open Polynomial ComplexCase

/-- Only the finite rational data are computational inputs. -/
def Valid (low : Code) : Prop :=
  ∃ z : ℂ, IsAlgebraic ℚ z ∧ ofCoeffList (monicCode low) = minpoly ℚ z

theorem valid_iff (low : Code) : Valid low ↔ ∃ w, kronecker (monicCode low) w = true := by
  constructor
  · rintro ⟨z,hz,hm⟩
    exact kronecker_complete (by rw [hm]; exact minpoly.irreducible hz.isIntegral)
  · rintro ⟨w,ok⟩
    have hi := kronecker_sound ok
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ _ (degree_pos_of_irreducible hi).ne'
    exact ⟨z,⟨_,hi.ne_zero,hz⟩,minpoly.eq_of_irreducible_of_monic hi hz (monic_list low).1⟩

abbrev Evidence := ProofCode ⊕ GeneralProof

def accepts (low : Code) (p : Equation) : Evidence → Bool
  | .inl c => check (monicCode low) p c
  | .inr proof => verifyGeneral low p proof

def result (low : Code) (p : Equation) : Evidence → Option ProofCode
  | .inl c => some c
  | .inr proof => scan (monicCode low) p proof.1

/-- The fallback covers the zero equation too, where a finite cover need not exist. -/
theorem evidence_exists {low : Code} (h : Valid low) (p : Equation) :
    ∃ e, accepts low p e = true := by
  obtain ⟨z,hz,hm⟩ := h
  by_cases hp : equation z p = 0
  · have hd : minpoly ℚ z ∣ ofCoeffList (substCode [] p) := by
      apply minpoly.dvd
      rw [subst_spec, hp, map_zero]
    obtain ⟨q,hq⟩ := hd
    exact ⟨.inl ([],q.coeffList.reverse), (check_spec _ _ _).mpr
      (by simpa only [hm, ofCoeffList_reverse_coeffList] using hq)⟩
  · obtain ⟨proof,ok⟩ := general_complete hz hm hp
    exact ⟨.inr proof,ok⟩

/-- A finite list of hints can accelerate the search without affecting completeness. -/
def trial {α : Type} [Encodable α] [Inhabited α] (hints : List α) (n : ℕ) : α :=
  hints[n]?.getD ((Encodable.decode (n - hints.length)).getD default)

theorem trial_surjective {α : Type} [Encodable α] [Inhabited α] (hints : List α) : Function.Surjective (trial hints) := by
  intro e
  obtain ⟨n,hn⟩ := Encodable.surjective_decode_getD α default e
  exact ⟨n + hints.length, by rw [trial, List.getElem?_eq_none (by omega),
    Nat.add_sub_cancel, Option.getD_none]; exact hn⟩

/-- Full covers can also be generated when the caller needs every field root. -/
def NonzeroInput (low : Code) (p : Equation) : Prop :=
  ∃ z : ℂ, IsAlgebraic ℚ z ∧ ofCoeffList (monicCode low) = minpoly ℚ z ∧ equation z p ≠ 0

theorem cover_terminates {low : Code} {p : Equation} (h : NonzeroInput low p)
    (hints : List GeneralProof) : ∃ n, verifyGeneral low p (trial hints n) = true := by
  obtain ⟨z,hz,hm,hp⟩ := h
  obtain ⟨proof,ok⟩ := general_complete hz hm hp
  obtain ⟨n,rfl⟩ := trial_surjective hints proof
  exact ⟨n,ok⟩

def generateCover (low : Code) (p : Equation) (hints : List GeneralProof)
    (h : NonzeroInput low p) : GeneralProof :=
  trial hints (Nat.find (cover_terminates h hints))

theorem generated_cover_ok (low : Code) (p : Equation) (hints : List GeneralProof)
    (h : NonzeroInput low p) : verifyGeneral low p (generateCover low p hints h) = true :=
  Nat.find_spec (cover_terminates h hints)

theorem terminates {low : Code} (h : Valid low) (p : Equation) (hints : List Evidence) :
    ∃ n, accepts low p (trial hints n) = true := by
  obtain ⟨e,ok⟩ := evidence_exists h p
  obtain ⟨n,rfl⟩ := trial_surjective hints e
  exact ⟨n,ok⟩

def generate (low : Code) (p : Equation) (hints : List Evidence) (h : Valid low) : Evidence :=
  trial hints (Nat.find (terminates h p hints))

theorem generated_ok (low : Code) (p : Equation) (hints : List Evidence) (h : Valid low) :
    accepts low p (generate low p hints h) = true := Nat.find_spec (terminates h p hints)

def select (low : Code) (p : Equation) (hints : List Evidence) (h : Valid low) : Option ProofCode :=
  result low p (generate low p hints h)

variable {z : ℂ} {low : Code} {p : Equation} {hints : List Evidence} {h : Valid low}

theorem select_sound (hm : ofCoeffList (monicCode low) = minpoly ℚ z)
    {c : ProofCode} (found : select low p hints h = some c) : FixedRoot z p (val z c.1) := by
  have ok := generated_ok low p hints h
  unfold select at found
  cases he : generate low p hints h with
  | inl d =>
    rw [he, result, Option.some.injEq] at found
    rw [he, accepts, found] at ok
    exact ⟨sound (by rw [hm,minpoly.aeval]) ok, fun e hz => by rw [val_map,hz]⟩
  | inr proof =>
    rw [he, result] at found
    exact scan_sound (by rw [hm,minpoly.aeval]) found

theorem select_absent_iff (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) (p : Equation)
    (hints : List Evidence) (h : Valid low) :
    select low p hints h = none ↔ ¬ ∃ w, FixedRoot z p w := by
  constructor
  · intro miss
    have ok := generated_ok low p hints h
    unfold select at miss
    cases he : generate low p hints h with
    | inl d => simp [he, result] at miss
    | inr proof =>
      rw [he, accepts] at ok
      rw [he, result] at miss
      have hp : equation z p ≠ 0 := by
        intro zero
        obtain ⟨c,hc,valid,_⟩ := general_field hz hm ok (GeneratedField z).zero_mem
          (by rw [zero, map_zero])
        exact List.find?_eq_none.mp miss c hc valid
      exact (miss_iff hz hm hp (general_covers hz hm ok)).mp miss
  · intro no
    cases hs : select low p hints h with
    | none => rfl
    | some c => exact (no ⟨_, select_sound hm hs⟩).elim

theorem select_natural (e : ℂ ≃+* ℂ) (z : ℂ) (low : Code) (p : Equation)
    (hints : List Evidence) (h : Valid low) :
    ((select low p hints h).map (fun c => val z c.1)).map e =
      (select low p hints h).map (fun c => val (e z) c.1) := by
  cases select low p hints h <;> simp [val_map]

end AEC.RootCert

#print axioms AEC.RootCert.Valid
#print axioms AEC.RootCert.valid_iff
#print axioms AEC.RootCert.Evidence
#print axioms AEC.RootCert.accepts
#print axioms AEC.RootCert.result
#print axioms AEC.RootCert.evidence_exists
#print axioms AEC.RootCert.trial
#print axioms AEC.RootCert.trial_surjective
#print axioms AEC.RootCert.NonzeroInput
#print axioms AEC.RootCert.cover_terminates
#print axioms AEC.RootCert.generateCover
#print axioms AEC.RootCert.generated_cover_ok
#print axioms AEC.RootCert.terminates
#print axioms AEC.RootCert.generate
#print axioms AEC.RootCert.generated_ok
#print axioms AEC.RootCert.select
#print axioms AEC.RootCert.select_sound
#print axioms AEC.RootCert.select_absent_iff
#print axioms AEC.RootCert.select_natural
