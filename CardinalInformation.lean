import Authorized
import Mathlib.SetTheory.Cardinal.Continuum

/-! Cardinal budgets for one input. The alphabet is external, nonempty and total. -/
set_option warningAsError true
namespace AEC.Information
open Cardinal MulAction
universe u v
variable (G : Type v) [Group G] (X : Type u) [MulAction G X]

def Decodes (M : Type u) [MulAction G M] : Prop :=
  ∃ f : M → X, ∀ (g : G) m, f (g • m) = g • f m

def Fits (κ : Cardinal.{u}) : Prop :=
  ∃ (M : Type u) (_ : MulAction G M), Nonempty M ∧ #M ≤ κ ∧ Decodes G X M

theorem fits_iff (κ : Cardinal.{u}) :
    Fits G X κ ↔ ∃ x : X, #(orbit G x) ≤ κ := by
  constructor
  · rintro ⟨M, a, ⟨m⟩, hm, f, hf⟩
    have h : orbit G (f m) ⊆ Set.range f := by
      rintro _ ⟨g, rfl⟩
      exact ⟨g • m, hf g m⟩
    exact ⟨f m, (mk_le_mk_of_subset h).trans (mk_range_le.trans hm)⟩
  · rintro ⟨x, hx⟩
    exact ⟨orbit G x, inferInstance, ⟨⟨x, mem_orbit_self x⟩⟩, hx, Subtype.val,
      fun _ _ => rfl⟩

/-- Even an arbitrary external alphabet fails exactly for an empty output. -/
theorem absolute_iff : (∀ κ, ¬ Fits G X κ) ↔ IsEmpty X := by
  constructor
  · exact fun h => ⟨fun x => h (#X) ⟨X, inferInstance, ⟨x⟩, le_rfl, id, fun _ _ => rfl⟩⟩
  · intro h κ hκ
    obtain ⟨x, _⟩ := (fits_iff G X κ).mp hκ
    exact h.false x

theorem one_iff : Fits G X 1 ↔ ∃ x : X, ∀ g : G, g • x = x := by
  rw [fits_iff]
  apply exists_congr
  intro x
  rw [mk_le_one_iff_set_subsingleton]
  exact ⟨fun h g => h ⟨g, rfl⟩ (mem_orbit_self x), by
    rintro h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact (h a).trans (h b).symm⟩

/-- Internal production from the unchanged input must land in a fixed mark. -/
def Internal : Prop :=
  ∃ (M : Type u) (_ : MulAction G M) (m : M), (∀ g : G, g • m = m) ∧ Decodes G X M

theorem internal_iff : Internal G X ↔ Fits G X 1 := by
  rw [one_iff]
  constructor
  · rintro ⟨M, a, m, hm, f, hf⟩
    exact ⟨f m, fun g => (hf g m).symm.trans (congrArg f (hm g))⟩
  · rintro ⟨x, hx⟩
    exact ⟨X, inferInstance, x, hx, id, fun _ _ => rfl⟩

theorem project {Y : Type u} [MulAction G Y] (f : X → Y)
    (hf : ∀ (g : G) x, f (g • x) = g • f x) {κ} (h : Fits G X κ) : Fits G Y κ := by
  obtain ⟨M, a, n, b, d, hd⟩ := h
  exact ⟨M, a, n, b, f ∘ d, fun g m => by simp only [Function.comp_apply, hd, hf]⟩

theorem finite_iff (b : ℕ) :
    Fits G X (↑(2^b : ℕ)) ↔
      Authorized.Fits X (Set.univ : Set (Authorized.Scheme.{v,u} G)) b := by
  rw [Authorized.all_schemes, Quantitative.encodable_iff]
  constructor
  · rintro ⟨M, a, ne, h, f, hf⟩
    have : Finite M := lt_aleph0_iff_finite.mp (h.trans_lt natCast_lt_aleph0)
    rw [← Nat.cast_card] at h
    exact ⟨M, a, f, ne, inferInstance, Nat.cast_le.mp h, hf⟩
  · rintro ⟨M, a, f, ne, fin, h, hf⟩
    exact ⟨M, a, ne, by rw [← Nat.cast_card]; exact Nat.cast_le.mpr h, f, hf⟩

theorem no_finite_iff :
    (∀ b : ℕ, ¬ Fits G X (↑(2^b : ℕ))) ↔ ∀ x : X, Infinite (orbit G x) := by
  constructor
  · intro h x
    refine ⟨fun fin => ?_⟩
    apply h (Nat.clog 2 (Nat.card (orbit G x)))
    rw [fits_iff]
    exact ⟨x, by rw [← Nat.cast_card]; exact Nat.cast_le.mpr ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl)⟩
  · intro h b hf
    obtain ⟨x, hx⟩ := (fits_iff G X _).mp hf
    exact (h x).not_finite (lt_aleph0_iff_finite.mp (hx.trans_lt natCast_lt_aleph0))

theorem no_countable_iff : ¬ Fits G X ℵ₀ ↔ ∀ x : X, ¬ Countable (orbit G x) := by
  simp only [fits_iff, mk_le_aleph0_iff, not_exists]


noncomputable def minimum [Nonempty X] : Cardinal.{u} :=
  sInf (Set.range fun x : X => #(orbit G x))

variable [Nonempty X]

theorem attained : ∃ x : X, #(orbit G x) = minimum G X :=
  csInf_mem (Set.range_nonempty _)

theorem threshold (κ : Cardinal.{u}) : Fits G X κ ↔ minimum G X ≤ κ := by
  rw [fits_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact (csInf_le (OrderBot.bddBelow _) (Set.mem_range_self x)).trans hx
  · intro h
    obtain ⟨x, hx⟩ := attained G X
    exact ⟨x, hx.le.trans h⟩

theorem transitive [IsPretransitive G X] : minimum G X = #X := by
  obtain ⟨x, hx⟩ := attained G X
  rwa [orbit_eq_univ, mk_univ, eq_comm] at hx

theorem unmarked : minimum (Equiv.Perm X) X = #X := by
  classical
  let : IsPretransitive (Equiv.Perm X) X :=
    ⟨fun x y => ⟨Equiv.swap x y, Equiv.swap_apply_left x y⟩⟩
  exact transitive _ _

theorem pair : minimum (Equiv.Perm Bool) Bool = 2 := by simp [unmarked]

theorem no_universal_budget (κ : Cardinal.{u}) :
    ∃ A : Type u, Nonempty A ∧ ¬ Fits (Equiv.Perm A) A κ := by
  refine ⟨Set κ.out, inferInstance, ?_⟩
  rw [threshold, unmarked, mk_set, mk_out]
  exact (cantor κ).not_ge

end AEC.Information

#print axioms AEC.Information.Decodes
#print axioms AEC.Information.Fits
#print axioms AEC.Information.fits_iff
#print axioms AEC.Information.absolute_iff
#print axioms AEC.Information.one_iff
#print axioms AEC.Information.Internal
#print axioms AEC.Information.internal_iff
#print axioms AEC.Information.project
#print axioms AEC.Information.finite_iff
#print axioms AEC.Information.no_finite_iff
#print axioms AEC.Information.no_countable_iff
#print axioms AEC.Information.minimum
#print axioms AEC.Information.attained
#print axioms AEC.Information.threshold
#print axioms AEC.Information.transitive
#print axioms AEC.Information.unmarked
#print axioms AEC.Information.pair
#print axioms AEC.Information.no_universal_budget
