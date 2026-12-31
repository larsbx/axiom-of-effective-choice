import Quantitative

/-! Selection from a policy of authorized external mark spaces. -/
set_option warningAsError true

namespace AEC.Authorized
open MulAction Quantitative
universe u v w

variable (G : Type u) [Group G] (X : Type v) [MulAction G X]

/-- Every mark must leave at least one answer fixed by its residual symmetries. -/
def Compatible (M : Type w) [MulAction G M] : Prop :=
  ∀ m : M, ∃ x : X, stabilizer G m ≤ stabilizer G x

/-- Transport of a compatible answer is independent of the transporter. -/
theorem transport {M : Type w} [MulAction G M] {m : M} {x : X}
    (h : stabilizer G m ≤ stabilizer G x) {a b : G} (e : a • m = b • m) :
    a • x = b • x := by
  have t : b⁻¹ * a ∈ stabilizer G m := by
    rw [mem_stabilizer_iff, mul_smul, e, inv_smul_smul]
  have s := mem_stabilizer_iff.mp (h t)
  rwa [mul_smul, inv_smul_eq_iff] at s

/-- Choose once per orbit, then transport. The action need not be transitive. -/
theorem decoder_iff (M : Type w) [MulAction G M] :
    (∃ f : M → X, ∀ (g : G) m, f (g • m) = g • f m) ↔ Compatible G X M := by
  constructor
  · rintro ⟨f, hf⟩ m
    refine ⟨f m, fun g h => ?_⟩
    rw [mem_stabilizer_iff, ← hf, mem_stabilizer_iff.mp h]
  · intro h
    let q := Quotient.mk (orbitRel G M)
    let r (m : M) := (q m).out
    have reach (m : M) : ∃ g : G, g • r m = m := by
      have hr : orbitRel G M m (r m) := Quotient.exact (q m).out_eq.symm
      exact hr
    choose t ht using reach
    choose x hx using h
    refine ⟨fun m => t m • x (r m), fun g m => ?_⟩
    have eq : r (g • m) = r m := by
      have e : q (g • m) = q m := Quotient.sound (show orbitRel G M (g • m) m from ⟨g, rfl⟩)
      exact congrArg Quotient.out e
    dsimp only
    rw [eq, ← mul_smul]
    apply transport G X (hx (r m))
    rw [mul_smul, ht, ← eq, ht]

/-- In a transitive scheme it suffices to test one mark. -/
theorem transitive_iff {M : Type w} [MulAction G M] [IsPretransitive G M] (m : M) :
    Compatible G X M ↔ ∃ x : X, stabilizer G m ≤ stabilizer G x := by
  refine ⟨fun h => h m, ?_⟩
  rintro ⟨x, hx⟩
  choose t ht using exists_smul_eq G m
  apply (decoder_iff G X M).mp
  refine ⟨fun y => t y • x, fun g y => ?_⟩
  dsimp only
  rw [← mul_smul]
  apply transport G X hx
  rw [mul_smul, ht, ht]

/-- A policy authorizes whole alphabets with their prescribed actions. -/
structure Scheme where
  Mark : Type w
  action : MulAction G Mark
  finite : Finite Mark
  inhabited : Nonempty Mark

attribute [instance] Scheme.action Scheme.finite Scheme.inhabited

variable {G} (P : Set (Scheme.{u,w} G))

def Within (n : ℕ) : Prop :=
  ∃ S ∈ P, Nat.card S.Mark ≤ n ∧
    ∃ f : S.Mark → X, ∀ (g : G) m, f (g • m) = g • f m

def Fits (b : ℕ) : Prop :=
  ∃ S ∈ P, Nonempty (S.Mark ↪ Fin (2^b)) ∧
    ∃ f : S.Mark → X, ∀ (g : G) m, f (g • m) = g • f m

theorem fits_iff (b : ℕ) : Fits X P b ↔ Within X P (2^b) := by
  constructor
  · rintro ⟨S, hs, ⟨e⟩, d⟩
    exact ⟨S, hs, (Nat.card_le_card_of_injective e e.injective).trans_eq (Nat.card_fin _), d⟩
  · rintro ⟨S, hs, h, d⟩
    let := Fintype.ofFinite S.Mark
    rw [Nat.card_eq_fintype_card] at h
    exact ⟨S, hs, Function.Embedding.nonempty_of_card_le (by simpa using h), d⟩

/-- Candidate alphabet sizes can be specified without quantifying over decoders. -/
def Sizes : Set ℕ :=
  {n | ∃ S ∈ P, Compatible G X S.Mark ∧ Nat.card S.Mark = n}

theorem within_iff (n : ℕ) : Within X P n ↔ ∃ k ∈ Sizes X P, k ≤ n := by
  constructor
  · rintro ⟨S, hs, h, d⟩
    exact ⟨_, ⟨S, hs, (decoder_iff G X _).mp d, rfl⟩, h⟩
  · rintro ⟨_, ⟨S, hs, c, rfl⟩, h⟩
    exact ⟨S, hs, h, (decoder_iff G X _).mpr c⟩

/-- An infeasible policy has no numeric minimum, even at unlimited width. -/
theorem impossible_iff :
    (∀ b, ¬ Fits X P b) ↔ ∀ S ∈ P, ∃ m : S.Mark, ∀ x : X, ¬ stabilizer G m ≤ stabilizer G x := by
  constructor
  · intro h S hs
    by_contra! bad
    apply h (Nat.clog 2 (Nat.card S.Mark))
    rw [fits_iff, within_iff]
    exact ⟨_, ⟨S, hs, bad, rfl⟩, (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl⟩
  · intro h b hb
    rw [fits_iff, within_iff] at hb
    obtain ⟨_, ⟨S, hs, c, _⟩, _⟩ := hb
    obtain ⟨m, hm⟩ := h S hs
    obtain ⟨x, hx⟩ := c m
    exact hm x hx

theorem least_exists (h : (Sizes X P).Nonempty) : ∃ k, IsLeast (Sizes X P) k := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hk => Nat.find_min' h hk⟩

theorem minimum_values {k : ℕ} (h : IsLeast (Sizes X P) k) (n : ℕ) :
    Within X P n ↔ k ≤ n := by
  rw [within_iff]
  exact ⟨by rintro ⟨j, hj, he⟩; exact (h.2 hj).trans he, fun he => ⟨k, h.1, he⟩⟩

theorem minimum_bits {k : ℕ} (h : IsLeast (Sizes X P) k) (b : ℕ) :
    Fits X P b ↔ Nat.clog 2 k ≤ b := by
  rw [fits_iff, minimum_values X P h, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]

theorem unrestricted_bound [Nonempty X] [Finite X] {k : ℕ} (hk : k ∈ Sizes X P) :
    marks G X ≤ k ∧ bits G X ≤ Nat.clog 2 k := by
  obtain ⟨S, _, c, rfl⟩ := hk
  obtain ⟨f, hf⟩ := (decoder_iff G X _).mpr c
  have h := decoder_lower_bound G X f hf
  exact ⟨h, Nat.clog_mono_right 2 h⟩

theorem relaxation {Q : Set (Scheme.{u,w} G)} (h : P ⊆ Q) :
    Sizes X P ⊆ Sizes X Q := by
  rintro _ ⟨S, hs, c, e⟩
  exact ⟨S, h hs, c, e⟩

/-- Dropping the policy recovers the budget predicate of #10 exactly. -/
theorem all_schemes (b : ℕ) :
    Fits X (Set.univ : Set (Scheme.{u,v} G)) b ↔ EncodableAt G X b := by
  rw [fits_iff, encodable_iff]
  constructor
  · rintro ⟨S, _, h, f, hf⟩
    exact ⟨S.Mark, S.action, f, S.inhabited, S.finite, h, hf⟩
  · rintro ⟨M, a, f, ne, fin, h, hf⟩
    exact ⟨⟨M, a, fin, ne⟩, Set.mem_univ _, h, f, hf⟩

/-- Projecting a certified pair onto its realized witness preserves the policy. -/
theorem project {Y : Type*} [MulAction G Y] (f : X → Y)
    (hf : ∀ (g : G) x, f (g • x) = g • f x) {b : ℕ} (h : Fits X P b) :
    Fits Y P b := by
  obtain ⟨S, hs, e, d, hd⟩ := h
  exact ⟨S, hs, e, f ∘ d, fun g m => by simp only [Function.comp_apply, hd, hf]⟩

section Cosets
variable [Finite G]

/-- Authorizing H means the supplier may distinguish left cosets of H. -/
def cosets (H : Subgroup G) : Scheme.{u,u} G :=
  ⟨G ⧸ H, inferInstance, inferInstance, inferInstance⟩

theorem cosets_iff (H : Subgroup G) :
    Compatible G X (cosets H).Mark ↔ ∃ x : X, H ≤ stabilizer G x := by
  change Compatible G X (G ⧸ H) ↔ _
  rw [transitive_iff G X ((1 : G) : G ⧸ H), stabilizer_quotient]

/-- Exact index spectrum of any menu of permitted residual subgroups. -/
theorem index_spectrum (A : Set (Subgroup G)) (k : ℕ) :
    k ∈ Sizes X (cosets '' A) ↔
      ∃ H ∈ A, (∃ x : X, H ≤ stabilizer G x) ∧ H.index = k := by
  constructor
  · rintro ⟨_, ⟨H, h, rfl⟩, c, e⟩
    exact ⟨H, h, (cosets_iff X H).mp c, e⟩
  · rintro ⟨H, h, c, e⟩
    exact ⟨cosets H, ⟨H, h, rfl⟩, (cosets_iff X H).mpr c, e⟩

theorem coset_budget (A : Set (Subgroup G)) (b : ℕ) :
    Fits X (cosets '' A) b ↔
      ∃ H ∈ A, (∃ x : X, H ≤ stabilizer G x) ∧ H.index ≤ 2^b := by
  rw [fits_iff, within_iff]
  constructor
  · rintro ⟨k, hk, hb⟩
    obtain ⟨H, ha, c, e⟩ := (index_spectrum X A k).mp hk
    exact ⟨H, ha, c, e.le.trans hb⟩
  · rintro ⟨H, ha, c, hb⟩
    exact ⟨_, (index_spectrum X A _).mpr ⟨H, ha, c, rfl⟩, hb⟩

end Cosets
end AEC.Authorized

#print axioms AEC.Authorized.Compatible
#print axioms AEC.Authorized.transport
#print axioms AEC.Authorized.decoder_iff
#print axioms AEC.Authorized.transitive_iff
#print axioms AEC.Authorized.Scheme
#print axioms AEC.Authorized.Within
#print axioms AEC.Authorized.Fits
#print axioms AEC.Authorized.fits_iff
#print axioms AEC.Authorized.Sizes
#print axioms AEC.Authorized.within_iff
#print axioms AEC.Authorized.impossible_iff
#print axioms AEC.Authorized.least_exists
#print axioms AEC.Authorized.minimum_values
#print axioms AEC.Authorized.minimum_bits
#print axioms AEC.Authorized.unrestricted_bound
#print axioms AEC.Authorized.relaxation
#print axioms AEC.Authorized.all_schemes
#print axioms AEC.Authorized.project
#print axioms AEC.Authorized.cosets
#print axioms AEC.Authorized.cosets_iff
#print axioms AEC.Authorized.index_spectrum
#print axioms AEC.Authorized.coset_budget
