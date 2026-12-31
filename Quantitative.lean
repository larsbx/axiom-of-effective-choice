import AEC
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Log

/-! External marks for a single input with symmetry group G.
Only the set of output values must be finite and nonempty. -/

set_option warningAsError true

namespace AEC.Quantitative
open MulAction
universe u v w

variable (G : Type u) [Group G] (X : Type v) [MulAction G X]

/-- A budget of n possible mark values. Every mark must decode, and changing
coordinates must commute with decoding. The supplier is external. -/
def Feasible (n : ℕ) : Prop :=
  ∃ (M : Type v) (_ : MulAction G M) (f : M → X),
    Nonempty M ∧ Finite M ∧ Nat.card M ≤ n ∧ ∀ (g : G) m, f (g • m) = g • f m

/-- Fixed-width storage. Unused words need no decoder or group action. -/
def EncodableAt (b : ℕ) : Prop :=
  ∃ (M : Type v) (_ : MulAction G M) (f : M → X),
    Nonempty M ∧ Nonempty (M ↪ Fin (2^b)) ∧ ∀ (g : G) m, f (g • m) = g • f m

theorem encodable_iff (b : ℕ) : EncodableAt G X b ↔ Feasible G X (2^b) := by
  constructor
  · rintro ⟨M, a, f, ne, ⟨e⟩, hf⟩
    exact ⟨M, a, f, ne, Finite.of_injective e e.injective,
      (Nat.card_le_card_of_injective e e.injective).trans_eq (Nat.card_fin _), hf⟩
  · rintro ⟨M, a, f, ne, fin, h, hf⟩
    let := Fintype.ofFinite M
    rw [Nat.card_eq_fintype_card] at h
    exact ⟨M, a, f, ne, Function.Embedding.nonempty_of_card_le (by simpa using h), hf⟩

variable [Nonempty X]

theorem orbit_size_exists : ∃ n, ∃ x : X, Nat.card (orbit G x) = n := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨_, x, rfl⟩

/-- Minimum orbit size, interpreted below for finite output spaces. -/
noncomputable def marks [Finite X] : ℕ := by
  classical
  exact Nat.find (orbit_size_exists G X)

variable [Finite X]

theorem marks_attained : ∃ x : X, Nat.card (orbit G x) = marks G X := by
  classical
  exact Nat.find_spec (orbit_size_exists G X)

theorem marks_le (x : X) : marks G X ≤ Nat.card (orbit G x) := by
  classical
  exact Nat.find_min' (orbit_size_exists G X) ⟨x, rfl⟩

theorem least_index : IsLeast (Set.range fun x : X => (stabilizer G x).index) (marks G X) := by
  simp only [index_stabilizer, ← Nat.card_coe_set_eq]
  exact ⟨marks_attained G X, by rintro _ ⟨x, rfl⟩; exact marks_le G X x⟩

/-- Even with different universes for marks and answers, one mark forces
the whole orbit of its image to occur among the outputs. -/
theorem decoder_lower_bound {M : Type w} [MulAction G M] [Nonempty M] [Finite M]
    (f : M → X) (hf : ∀ (g : G) m, f (g • m) = g • f m) :
    marks G X ≤ Nat.card M := by
  obtain ⟨m⟩ := ‹Nonempty M›
  apply (marks_le G X (f m)).trans
  have sub : orbit G (f m) ⊆ Set.range f := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g • m, hf g m⟩
  exact (Nat.card_le_card_of_injective _ (Set.inclusion_injective sub)).trans
    (Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective)


/-- Sharp threshold, attained by the smallest orbit with its inherited action. -/
theorem minimum_marks (n : ℕ) : Feasible G X n ↔ marks G X ≤ n := by
  constructor
  · rintro ⟨M, a, f, ne, fin, h, hf⟩
    exact (decoder_lower_bound G X f hf).trans h
  · intro h
    obtain ⟨x, hx⟩ := marks_attained G X
    exact ⟨orbit G x, inferInstance, Subtype.val, ⟨⟨x, mem_orbit_self x⟩⟩,
      inferInstance, hx.le.trans h, fun _ _ => rfl⟩

noncomputable def bits := Nat.clog 2 (marks G X)

theorem minimum_bits (b : ℕ) : EncodableAt G X b ↔ bits G X ≤ b := by
  rw [encodable_iff, minimum_marks, bits, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]

theorem zero_bits_iff : bits G X = 0 ↔ ∃ x : X, ∀ g : G, g • x = x := by
  rw [← Nat.le_zero, ← minimum_bits, encodable_iff, pow_zero]
  constructor
  · rintro ⟨M, a, f, ne, fin, h, hf⟩
    have one : Nat.card M = 1 := le_antisymm h Nat.card_pos
    obtain ⟨m, hm⟩ := Nat.card_eq_one_iff_exists.mp one
    exact ⟨f m, fun g => (hf g m).symm.trans (congrArg f (hm _))⟩
  · rintro ⟨x, hx⟩
    rw [minimum_marks]
    apply (marks_le G X x).trans
    apply le_of_eq
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨x, mem_orbit_self x⟩, ?_⟩
    rintro ⟨_, g, rfl⟩
    exact Subtype.ext (hx g)

theorem transitive_marks [IsPretransitive G X] : marks G X = Nat.card X := by
  obtain ⟨x, hx⟩ := marks_attained G X
  rw [← hx, orbit_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ]

theorem projection_le {Y : Type w} [MulAction G Y] [Nonempty Y] [Finite Y]
    (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    marks G Y ≤ marks G X ∧ bits G Y ≤ bits G X := by
  obtain ⟨x, hx⟩ := marks_attained G X
  let : Nonempty (orbit G x) := ⟨⟨x, mem_orbit_self x⟩⟩
  have h := (decoder_lower_bound G Y (fun m : orbit G x => f m) (fun g m => hf g m)).trans_eq hx
  exact ⟨h, Nat.clog_mono_right 2 h⟩

open Symmetry

/-- Forgetting the evidence leaves only witnesses with accepted evidence. -/
abbrev Realized (P : Problem) (b : P.Input) :=
  {x : P.Witness b // Nonempty (Certificate P b x)}

def forget {P : Problem} {b : P.Input} (x : Fiber P b) : Realized P b :=
  ⟨x.1, ⟨x.2⟩⟩

section
variable {P : Problem} {b : P.Input}
  [MulAction G (Fiber P b)] [MulAction G (Realized P b)]
  [Finite (Fiber P b)] [Nonempty (Fiber P b)]
  [Finite (Realized P b)] [Nonempty (Realized P b)]

theorem witness_le_certificate
    (proj : ∀ (g : G) (x : Fiber P b), forget (g • x) = g • forget x) :
    bits G (Realized P b) ≤ bits G (Fiber P b) :=
  (projection_le G _ forget proj).2

/-- With unique evidence, an equivariant projection can be inverted. -/
theorem unique_evidence_eq
    (proj : ∀ (g : G) (x : Fiber P b), forget (g • x) = g • forget x)
    (uniq : ∀ a, Subsingleton (Certificate P b a)) :
    bits G (Realized P b) = bits G (Fiber P b) := by
  have inj : Function.Injective (forget (P := P) (b := b)) := by
    rintro ⟨x, c⟩ ⟨y, d⟩ h
    have e : x = y := congrArg Subtype.val h
    subst y
    rw [(uniq x).elim c d]
  let lift : Realized P b → Fiber P b := fun x => ⟨x.1, Classical.choice x.2⟩
  have rt (x : Realized P b) : forget (lift x) = x := rfl
  apply le_antisymm (witness_le_certificate G proj)
  apply (projection_le G _ lift ?_).2
  intro g x
  apply inj
  rw [proj, rt, rt]

end
end AEC.Quantitative

#print axioms AEC.Quantitative.Feasible
#print axioms AEC.Quantitative.EncodableAt
#print axioms AEC.Quantitative.encodable_iff
#print axioms AEC.Quantitative.orbit_size_exists
#print axioms AEC.Quantitative.marks
#print axioms AEC.Quantitative.marks_attained
#print axioms AEC.Quantitative.marks_le
#print axioms AEC.Quantitative.least_index
#print axioms AEC.Quantitative.decoder_lower_bound
#print axioms AEC.Quantitative.minimum_marks
#print axioms AEC.Quantitative.bits
#print axioms AEC.Quantitative.minimum_bits
#print axioms AEC.Quantitative.zero_bits_iff
#print axioms AEC.Quantitative.transitive_marks
#print axioms AEC.Quantitative.projection_le
#print axioms AEC.Quantitative.Realized
#print axioms AEC.Quantitative.forget
#print axioms AEC.Quantitative.witness_le_certificate
#print axioms AEC.Quantitative.unique_evidence_eq
