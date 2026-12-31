import AdaptiveCover

set_option warningAsError true

namespace AEC.RootCert.Adaptive
open Polynomial ComplexCase

variable {z : ℂ} {low : Code} {p : Equation}

/-- Start at the #6 limits, then admit the input's full dimension and widen
    the shift, sampling and interpolation budgets on every miss. -/
def budget (low : Code) (p : Equation) : ℕ → Fast.Budget
  | 0 => {}
  | k+1 =>
    { dimension := max 12 (low.length * (p.length - 1))
      shifts := ([0,1,-1,2,-2] ++ rationals (k+1)).dedup
      radius := 10 + k
      height := 8192 * 2^k
      branches := 8192 * 2^k }

def coverRound (low : Code) (p : Equation) (k : ℕ) : Option GeneralProof :=
  Fast.cover? (budget low p k) low p <|> arithmetic low p k

def round (low : Code) (p : Equation) (k : ℕ) : Option Evidence :=
  Fast.evidence? (budget low p k) low p <|>
    (match hits low p k with
     | c :: _ => some (.inl c)
     | [] => (arithmetic low p k).map Sum.inr)

theorem coverRound_ok {k : ℕ} {g : GeneralProof} (h : coverRound low p k = some g) :
    verifyGeneral low p g = true := by
  unfold coverRound at h
  cases e : Fast.cover? (budget low p k) low p with
  | none => rw [e] at h; exact arithmetic_ok h
  | some a => rw [e] at h; cases h; exact Fast.cover_ok e

theorem round_ok {k : ℕ} {a : Evidence} (h : round low p k = some a) :
    accepts low p a = true := by
  unfold round at h
  cases e : Fast.evidence? (budget low p k) low p with
  | some b => rw [e] at h; cases h; exact Fast.evidence_ok e
  | none =>
    simp only [e] at h
    cases hs : hits low p k with
    | cons c cs =>
      rw [hs] at h
      cases h
      have hc : c ∈ hits low p k := by rw [hs]; exact List.mem_cons_self
      exact (List.mem_filter.mp hc).2
    | nil =>
      rw [hs] at h
      obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp h
      exact arithmetic_ok hg

theorem cover_terminates (h : NonzeroInput low p) :
    ∃ k, (coverRound low p k).isSome = true := by
  obtain ⟨k,g,he⟩ := arithmetic_complete h
  refine ⟨k,?_⟩
  unfold coverRound
  rw [he]
  cases Fast.cover? (budget low p k) low p <;> rfl

theorem terminates (h : Valid low) (p : Equation) :
    ∃ k, (round low p k).isSome = true := by
  obtain ⟨z,hz,hm⟩ := h
  by_cases hp : equation z p = 0
  · obtain ⟨k,hk⟩ := eventually_hit hz hm (GeneratedField z).zero_mem
      (p := p) (by rw [hp,map_zero])
    obtain ⟨c,hc,_⟩ := hk k le_rfl
    refine ⟨k,?_⟩
    unfold round
    cases hs : hits low p k with
    | nil => simp [hs] at hc
    | cons => cases Fast.evidence? (budget low p k) low p <;> rfl
  obtain ⟨k,g,he⟩ := arithmetic_complete (show NonzeroInput low p from ⟨z,hz,hm,hp⟩)
  refine ⟨k,?_⟩
  unfold round
  rw [he]
  cases Fast.evidence? (budget low p k) low p <;> cases hits low p k <;> rfl

/-- Return the first successful result directly. The least-index measure
    is proof-only, so the winning round is never recomputed. -/
def first {α : Type} (f : ℕ → Option α) (h : ∃ k, (f k).isSome = true)
    (k : ℕ) (le : k ≤ Nat.find h) : {a : α // ∃ i, f i = some a} :=
  match e : f k with
  | some a => ⟨a,k,e⟩
  | none =>
    have lt : k < Nat.find h := lt_of_le_of_ne le (by
      intro he
      have ok := Nat.find_spec h
      rw [← he,e] at ok
      contradiction)
    first f h (k+1) lt
termination_by Nat.find h - k

def generateCover (low : Code) (p : Equation) (h : NonzeroInput low p) : GeneralProof :=
  (first (coverRound low p) (cover_terminates h) 0 (Nat.zero_le _)).1

def generate (low : Code) (p : Equation) (h : Valid low) : Evidence :=
  (first (round low p) (terminates h p) 0 (Nat.zero_le _)).1

theorem generated_cover_ok (low : Code) (p : Equation) (h : NonzeroInput low p) :
    verifyGeneral low p (generateCover low p h) = true := by
  obtain ⟨_,he⟩ := (first (coverRound low p) (cover_terminates h) 0 (Nat.zero_le _)).2
  exact coverRound_ok he

theorem generated_covers (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) (h : NonzeroInput low p) :
    Covers z (monicCode low) p (generateCover low p h).1 :=
  general_covers hz hm (generated_cover_ok _ _ _)

theorem generated_ok (low : Code) (p : Equation) (h : Valid low) :
    accepts low p (generate low p h) = true := by
  obtain ⟨_,he⟩ := (first (round low p) (terminates h p) 0 (Nat.zero_le _)).2
  exact round_ok he

def select (low : Code) (p : Equation) (h : Valid low) : Option ProofCode :=
  result low p (generate low p h)

variable {h : Valid low}

theorem select_sound (hm : ofCoeffList (monicCode low) = minpoly ℚ z)
    {c : ProofCode} (found : select low p h = some c) : FixedRoot z p (val z c.1) := by
  have ok := generated_ok low p h
  unfold select at found
  cases he : generate low p h with
  | inl d =>
    rw [he, result, Option.some.injEq] at found
    rw [he, accepts, found] at ok
    exact ⟨sound (by rw [hm,minpoly.aeval]) ok, fun e hz => by rw [val_map,hz]⟩
  | inr proof =>
    rw [he, result] at found
    exact scan_sound (by rw [hm,minpoly.aeval]) found

theorem select_absent_iff (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) (p : Equation)
    (h : Valid low) :
    select low p h = none ↔ ¬ ∃ w, FixedRoot z p w := by
  constructor
  · intro miss
    have ok := generated_ok low p h
    unfold select at miss
    cases he : generate low p h with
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
    cases hs : select low p h with
    | none => rfl
    | some c => exact (no ⟨_, select_sound hm hs⟩).elim

theorem select_natural (e : ℂ ≃+* ℂ) (z : ℂ) (low : Code) (p : Equation)
    (h : Valid low) :
    ((select low p h).map (fun c => val z c.1)).map e =
      (select low p h).map (fun c => val (e z) c.1) := by
  cases select low p h <;> simp [val_map]

end AEC.RootCert.Adaptive

#print axioms AEC.RootCert.Adaptive.budget
#print axioms AEC.RootCert.Adaptive.coverRound
#print axioms AEC.RootCert.Adaptive.round
#print axioms AEC.RootCert.Adaptive.coverRound_ok
#print axioms AEC.RootCert.Adaptive.round_ok
#print axioms AEC.RootCert.Adaptive.cover_terminates
#print axioms AEC.RootCert.Adaptive.terminates
#print axioms AEC.RootCert.Adaptive.first
#print axioms AEC.RootCert.Adaptive.generateCover
#print axioms AEC.RootCert.Adaptive.generate
#print axioms AEC.RootCert.Adaptive.generated_cover_ok
#print axioms AEC.RootCert.Adaptive.generated_covers
#print axioms AEC.RootCert.Adaptive.generated_ok
#print axioms AEC.RootCert.Adaptive.select
#print axioms AEC.RootCert.Adaptive.select_sound
#print axioms AEC.RootCert.Adaptive.select_absent_iff
#print axioms AEC.RootCert.Adaptive.select_natural
