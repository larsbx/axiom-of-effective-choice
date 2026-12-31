import CardinalInformation
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Permuting the underlying set of a free ultrafilter. -/
set_option warningAsError true
namespace AEC.FreeChoice
open Filter MulAction Information
variable (A : Type) [Countable A] [Infinite A]

def Free := {u : Ultrafilter A // (u : Filter A) ≤ cofinite}

instance freeExists : Nonempty (Free A) := ⟨⟨hyperfilter A, hyperfilter_le_cofinite⟩⟩

instance freeAction : MulAction (Equiv.Perm A) (Free A) where
  smul g u := ⟨u.val.map g, by
    rw [Ultrafilter.coe_map]
    exact g.injective.tendsto_cofinite.mono_left u.property⟩
  one_smul u := Subtype.ext (Ultrafilter.map_id u.val)
  mul_smul g h u := Subtype.ext (Ultrafilter.map_map u.val h g).symm

/-- A partition into n infinite blocks forces n distinct images. -/
theorem blocks (u : Free A) (n : ℕ) [NeZero n] :
    Nonempty (Fin n ↪ orbit (Equiv.Perm A) u) := by
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := A) (β := Fin n × ℕ)
  let b (x : A) := (e x).1
  obtain ⟨i, hi⟩ : ∃ i, ∀ᶠ x in (u.val : Filter A), b x = i :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun x => ⟨b x, rfl⟩)
  let g (j : Fin n) := e.trans ((Equiv.prodCongr (Equiv.swap i j) (Equiv.refl ℕ)).trans e.symm)
  let f (j : Fin n) : orbit (Equiv.Perm A) u := ⟨g j • u, g j, rfl⟩
  have hit (j : Fin n) : ∀ᶠ x in ((f j).val.val : Filter A), b x = j := by
    change ∀ᶠ x in ((u.val.map (g j)) : Filter A), b x = j
    rw [Ultrafilter.coe_map, eventually_map]
    apply hi.mono
    intro x hx
    change (e x).1 = i at hx
    simp [b, g, hx]
  refine ⟨⟨f, ?_⟩⟩
  intro j k hjk
  have hj := hit j
  rw [hjk] at hj
  obtain ⟨x, hx, hy⟩ := (hj.and (hit k)).exists
  exact hx.symm.trans hy

theorem infinite_orbits (u : Free A) : Infinite (orbit (Equiv.Perm A) u) := by
  constructor
  intro h
  obtain ⟨e⟩ := blocks A u (Nat.card (orbit (Equiv.Perm A) u) + 1)
  have bad := Nat.card_le_card_of_injective e e.injective
  rw [Nat.card_fin] at bad
  exact Nat.not_succ_le_self _ bad

theorem impossible (b : ℕ) :
    ¬ Fits (Equiv.Perm A) (Free A) (↑(2^b : ℕ)) :=
  (no_finite_iff _ _).mpr (infinite_orbits A) b

open Cardinal
abbrev Strings := Σ n : ℕ, Fin n → Bool

def mask (s : ℕ → Bool) (x : Strings) : Strings :=
  ⟨x.1, fun i => x.2 i ^^ s i.val⟩

theorem mask_twice (s : ℕ → Bool) : Function.Involutive (mask s) := by
  rintro ⟨n, x⟩
  simp [mask]

def bitAt (k : ℕ) (x : Strings) := if h : k < x.1 then x.2 ⟨k,h⟩ else false

omit [Countable A] [Infinite A] in
theorem long (e : A ≃ Strings) (u : Free A) (k : ℕ) :
    ∀ᶠ x in (u.val : Filter A), k < (e x).1 := by
  apply Eventually.filter_mono u.property
  rw [eventually_cofinite]
  have h := (Set.finite_Iic k).biUnion (fun n _ =>
    Set.finite_range (fun y : Fin n → Bool => (⟨n,y⟩ : Strings)))
  apply (h.preimage e.injective.injOn).subset
  intro x hx
  exact Set.mem_iUnion.mpr ⟨(e x).1, Set.mem_iUnion.mpr ⟨le_of_not_gt hx, (e x).2, rfl⟩⟩

/-- Two masks differing at k disagree on that bit on a cofinite set. -/
theorem continuum_orbit (u : Free A) : #(orbit (Equiv.Perm A) u) = 𝔠 := by
  apply le_antisymm
  · have hi : Function.Injective (fun g : Equiv.Perm A => (g : A → A)) :=
      fun _ _ e => Equiv.Perm.ext (congrFun e)
    apply (mk_range_le (f := fun g : Equiv.Perm A => g • u)).trans
    apply (mk_le_of_injective hi).trans
    simp [aleph0_power_aleph0]
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := A) (β := Strings)
  let g (s : ℕ → Bool) := e.symm.permCongr (Function.Involutive.toPerm _ (mask_twice s))
  let f (s : ℕ → Bool) : orbit (Equiv.Perm A) u := ⟨g s • u, g s, rfl⟩
  have hi : Function.Injective f := by
    intro s t h
    funext k
    obtain ⟨b, hb⟩ : ∃ b, ∀ᶠ x in ((f s).val.val : Filter A), bitAt k (e x) = b :=
      Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun x => ⟨_, rfl⟩)
    have hb' := hb
    rw [h] at hb'
    have pull (r : ℕ → Bool) (hr : ∀ᶠ x in ((f r).val.val : Filter A), bitAt k (e x) = b) :
        ∀ᶠ x in (u.val : Filter A), bitAt k (mask r (e x)) = b := by
      change ∀ᶠ x in ((u.val.map (g r)) : Filter A), bitAt k (e x) = b at hr
      rw [Ultrafilter.coe_map, eventually_map] at hr
      simpa [g, Equiv.permCongr_apply] using hr
    obtain ⟨x, ⟨hs, ht⟩, hx⟩ := (((pull s hb).and (pull t hb')).and (long A e u k)).exists
    have bits := hs.trans ht.symm
    simpa [bitAt, mask, hx] using bits
  simpa [mk_arrow, two_power_aleph0] using mk_le_of_injective hi

theorem exact_cost : minimum (Equiv.Perm A) (Free A) = 𝔠 := by
  obtain ⟨u, hu⟩ := attained (Equiv.Perm A) (Free A)
  exact hu.symm.trans (continuum_orbit A u)

end AEC.FreeChoice

#print axioms AEC.FreeChoice.Free
#print axioms AEC.FreeChoice.freeExists
#print axioms AEC.FreeChoice.freeAction
#print axioms AEC.FreeChoice.blocks
#print axioms AEC.FreeChoice.infinite_orbits
#print axioms AEC.FreeChoice.impossible
#print axioms AEC.FreeChoice.Strings
#print axioms AEC.FreeChoice.mask
#print axioms AEC.FreeChoice.mask_twice
#print axioms AEC.FreeChoice.bitAt
#print axioms AEC.FreeChoice.long
#print axioms AEC.FreeChoice.continuum_orbit
#print axioms AEC.FreeChoice.exact_cost
