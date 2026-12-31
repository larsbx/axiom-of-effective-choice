import CardinalInformation

/-! Disjoint grades of external information. Authorization is an independent axis. -/
set_option warningAsError true
namespace AEC.Information
open Cardinal MulAction
universe u v
variable (G : Type v) [Group G] (X : Type u) [MulAction G X]

inductive Band where
  | empty
  | internal
  | finite
  | countablyInfinite
  | uncountable
  deriving DecidableEq

def SomeFinite : Prop := ∃ b : ℕ, Fits G X (↑(2^b : ℕ))

def HasBand : Band → Prop
  | .empty => IsEmpty X
  | .internal => Internal G X
  | .finite => ¬ Internal G X ∧ SomeFinite G X
  | .countablyInfinite => ¬ SomeFinite G X ∧ Fits G X ℵ₀
  | .uncountable => Nonempty X ∧ ¬ Fits G X ℵ₀

theorem fits_mono {a b} (h : Fits G X a) (le : a ≤ b) : Fits G X b := by
  obtain ⟨M, act, ne, bound, d⟩ := h
  exact ⟨M, act, ne, bound.trans le, d⟩

theorem internal_finite (h : Internal G X) : SomeFinite G X :=
  ⟨0, by simpa using (internal_iff G X).mp h⟩

theorem finite_countable (h : SomeFinite G X) : Fits G X ℵ₀ := by
  obtain ⟨_, h⟩ := h
  exact fits_mono G X h natCast_lt_aleph0.le

theorem inhabited {κ} (h : Fits G X κ) : Nonempty X := by
  obtain ⟨x, _⟩ := (fits_iff G X _).mp h
  exact ⟨x⟩

theorem classify : ∃! d, HasBand G X d := by
  have hi := internal_finite G X
  have hf := finite_countable G X
  have hc := inhabited G X (κ := ℵ₀)
  have he : IsEmpty X ↔ ¬ Nonempty X := not_nonempty_iff.symm
  have unique : ∀ d e, HasBand G X d → HasBand G X e → d = e := by
    intro d e
    cases d <;> cases e <;> simp only [HasBand, he] <;> grind
  have existsBand : ∃ d, HasBand G X d := by
    by_cases i : Internal G X
    · exact ⟨.internal, i⟩
    by_cases f : SomeFinite G X
    · exact ⟨.finite, i, f⟩
    by_cases c : Fits G X ℵ₀
    · exact ⟨.countablyInfinite, f, c⟩
    by_cases n : Nonempty X
    · exact ⟨.uncountable, n, c⟩
    exact ⟨.empty, he.mpr n⟩
  obtain ⟨d, hd⟩ := existsBand
  exact ⟨d, hd, fun e h => unique e d h hd⟩

theorem finite_cut [Nonempty X] : SomeFinite G X ↔ minimum G X < ℵ₀ := by
  constructor
  · rintro ⟨b,h⟩
    exact ((threshold G X _).mp h).trans_lt natCast_lt_aleph0
  · intro h
    obtain ⟨n, hn⟩ := lt_aleph0.mp h
    refine ⟨Nat.clog 2 n, ?_⟩
    rw [threshold, hn]
    exact Nat.cast_le.mpr ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl)

theorem countable_cut [Nonempty X] :
    HasBand G X .countablyInfinite ↔ minimum G X = ℵ₀ := by
  rw [HasBand, finite_cut, threshold, not_lt, and_comm, le_antisymm_iff]

/-- Any alphabet, including infinite ones, with its specified action. -/
structure Supply where
  Mark : Type u
  action : MulAction G Mark
  inhabited : Nonempty Mark

attribute [instance] Supply.action Supply.inhabited

variable {G} (P : Set (Supply.{u,v} G))

def Permitted (κ : Cardinal.{u}) : Prop :=
  ∃ s ∈ P, #s.Mark ≤ κ ∧ Decodes G X s.Mark

theorem policy_iff :
    (∀ κ, ¬ Permitted X P κ) ↔
      ∀ s ∈ P, ∃ m : s.Mark, ∀ x : X, ¬ stabilizer G m ≤ stabilizer G x := by
  constructor
  · intro h s hs
    by_contra! e
    exact h (#s.Mark) ⟨s, hs, le_rfl, (Authorized.decoder_iff G X s.Mark).mpr e⟩
  · rintro h κ ⟨s, hs, _, f, hf⟩
    obtain ⟨m, hm⟩ := h s hs
    obtain ⟨x, hx⟩ := (Authorized.decoder_iff G X s.Mark).mp ⟨f, hf⟩ m
    exact hm x hx

theorem unrestricted (κ : Cardinal.{u}) :
    Permitted X (Set.univ : Set (Supply.{u,v} G)) κ ↔ Fits G X κ := by
  constructor
  · rintro ⟨s, _, b, d⟩
    exact ⟨s.Mark, s.action, s.inhabited, b, d⟩
  · rintro ⟨M, a, n, b, d⟩
    exact ⟨⟨M, a, n⟩, Set.mem_univ _, b, d⟩

end AEC.Information

#print axioms AEC.Information.Band
#print axioms AEC.Information.SomeFinite
#print axioms AEC.Information.HasBand
#print axioms AEC.Information.fits_mono
#print axioms AEC.Information.internal_finite
#print axioms AEC.Information.finite_countable
#print axioms AEC.Information.inhabited
#print axioms AEC.Information.classify
#print axioms AEC.Information.finite_cut
#print axioms AEC.Information.countable_cut
#print axioms AEC.Information.Supply
#print axioms AEC.Information.Permitted
#print axioms AEC.Information.policy_iff
#print axioms AEC.Information.unrestricted
