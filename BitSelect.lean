import BitSound
import Direct

set_option warningAsError true
namespace AEC.RootCert.Bit
open Polynomial ComplexCase

def bounded (low : Code) (p : Equation) := (run false low p).1

/-- A sufficient condition on the original input, with no search-stage premise. -/
def Supported (low : Code) (p : Equation) : Prop :=
  ∃ s, p = target s ∧ (Regular low s ∨
    (s.t+1 ∣ s.k ∧ ∃ q : ℚ, q^(s.t+1) = s.a) ∨
    ¬ ∃ q : ℚ, q^(s.t+1) = normValue low s)

theorem decided {low p} (h : Supported low p) : bounded low p ≠ .unknown := by
  obtain ⟨s,rfl,h⟩ := h
  rw [bounded,run_val,parse_target]
  change (generate false low s).1 ≠ .unknown
  rcases h with reg|pos|neg
  · exact regular_decides _ _ _ reg
  cases he : (propose false s).1 with
  | none => exact ((propose_none _ _).mp he pos).elim
  | some w => rw [(found_iff _ _ _ _).mpr he]; simp
  cases he : (propose false s).1 with
  | none => rw [(absent_iff _ _ _).mpr ⟨he, neg⟩]; simp
  | some w => rw [(found_iff _ _ _ _).mpr he]; simp

def answer : Verdict → Option ProofCode
  | .found w => some (decode w)
  | _ => none

/-- Only an inconclusive result invokes the complete general algorithm. -/
def select (low : Code) (p : Equation) (h : Valid low) : Option ProofCode :=
  match bounded low p with
  | .unknown => Radix.select low p h
  | r => answer r

variable {low : Code} {p : Equation} {z : ℂ}

theorem no_fallback (h : Valid low) (hp : Supported low p) :
    select low p h = answer (bounded low p) := by
  have := decided hp
  unfold select
  cases he : bounded low p <;> simp_all

theorem fallback (h : Valid low) (miss : bounded low p = .unknown) :
    select low p h = Radix.select low p h := by simp [select,miss]

theorem bounded_sound (hm : ofCoeffList (monicCode low) = minpoly ℚ z)
    {w} (found : bounded low p = .found w) : FixedRoot z p (val z (decode w).1) :=
  ⟨sound (by rw [hm,minpoly.aeval]) (run_check (b := false) found),
    fun e he => by rw [val_map,he]⟩

theorem select_sound (hm : ofCoeffList (monicCode low) = minpoly ℚ z)
    {h : Valid low} {c : ProofCode} (hit : select low p h = some c) :
    FixedRoot z p (val z c.1) := by
  unfold select at hit
  cases he : bounded low p with
  | found w =>
    rw [he] at hit
    change some (decode w) = some c at hit
    cases hit
    exact bounded_sound hm he
  | absent => rw [he] at hit; contradiction
  | unknown => rw [he] at hit; exact Radix.select_sound hm hit

theorem select_absent_iff (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) (p) (h : Valid low) :
    select low p h = none ↔ ¬ ∃ w, FixedRoot z p w := by
  constructor
  · intro miss
    cases he : bounded low p with
    | found w => simp [select,he,answer] at miss
    | absent => exact run_absent hz hm (b := false) he
    | unknown =>
      rw [fallback h he] at miss
      exact (Radix.select_absent_iff hz hm p h).mp miss
  intro no
  cases he : select low p h with
  | none => rfl
  | some _ => exact (no ⟨_,select_sound hm he⟩).elim

theorem select_natural (e : ℂ ≃+* ℂ) (z : ℂ) (low p) (h : Valid low) :
    ((select low p h).map (fun c => val z c.1)).map e =
      (select low p h).map (fun c => val (e z) c.1) := by
  cases select low p h <;> simp [val_map]

/-- On the supported family, the metered run returns a decisive certificate
    with the same meaning as the total selector, within the original bit bound. -/
theorem certified_bound (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) (hp : Supported low p) :
    let r := run true low p
    r.2 ≤ budget (inputBits low p) ∧ r.1 ≠ .unknown ∧
    (r.1 = .absent ↔ ¬ ∃ w, FixedRoot z p w) ∧
    ∀ v, r.1 = .found v → check (monicCode low) p (decode v) = true ∧
      FixedRoot z p (val z (decode v).1) := by
  dsimp only
  refine ⟨input_polynomial _ _, ?_⟩
  rw [← run_erased]
  have valid : Valid low := ⟨z,hz,hm⟩
  refine ⟨decided hp, ⟨run_absent hz hm,fun no => ?_⟩,
    fun v h => ⟨run_check h, bounded_sound hm h⟩⟩
  have e := (select_absent_iff hz hm p valid).mpr no
  rw [no_fallback valid hp] at e
  have h := decided hp
  change bounded low p = .absent
  cases he : bounded low p <;> simp_all [answer]

end AEC.RootCert.Bit

#print axioms AEC.RootCert.Bit.bounded
#print axioms AEC.RootCert.Bit.Supported
#print axioms AEC.RootCert.Bit.decided
#print axioms AEC.RootCert.Bit.answer
#print axioms AEC.RootCert.Bit.select
#print axioms AEC.RootCert.Bit.no_fallback
#print axioms AEC.RootCert.Bit.fallback
#print axioms AEC.RootCert.Bit.bounded_sound
#print axioms AEC.RootCert.Bit.select_sound
#print axioms AEC.RootCert.Bit.select_absent_iff
#print axioms AEC.RootCert.Bit.select_natural
#print axioms AEC.RootCert.Bit.certified_bound
