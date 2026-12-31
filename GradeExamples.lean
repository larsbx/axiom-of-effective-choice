import Impossibility
import FreeUltrafilter
import WildExtension

/-! All five grades, a policy obstruction and a certificate gap. -/
set_option warningAsError true
namespace AEC.Illustrations
open Cardinal Information Extension

theorem no_section : HasBand (Shears modTwo) (Splitting modTwo) .empty := nonsplit

theorem fixed : HasBand (Equiv.Perm Unit) Unit .internal :=
  (internal_iff _ _).mpr ((one_iff _ _).mpr ⟨(), fun _ => Subsingleton.elim _ _⟩)

theorem two : HasBand (Equiv.Perm Bool) Bool .finite := by
  rw [HasBand, internal_iff, threshold, finite_cut, pair]
  exact ⟨(one_lt_two : (1 : Cardinal.{0}) < 2).not_ge, by simp⟩

theorem integer : HasBand (Shears plane) (Splitting plane) .countablyInfinite :=
  (countable_cut _ _).mpr plane_cost

theorem ultrafilter : HasBand (Equiv.Perm ℕ) (FreeChoice.Free ℕ) .uncountable := by
  rw [HasBand, threshold, FreeChoice.exact_cost]
  exact ⟨inferInstance, aleph0_lt_continuum.not_ge⟩

theorem winding : HasBand Wild.Perm Wild.Lift .uncountable :=
  ⟨inferInstance, Wild.countable_impossible⟩

/-- Public labels may be arbitrarily numerous and yet fixed under every swap. -/
def publicLabels : Set (Supply.{0,0} (Equiv.Perm Bool)) :=
  {s | ∀ g : Equiv.Perm Bool, ∀ m : s.Mark, g • m = m}

theorem public_policy_inhabited : publicLabels.Nonempty := by
  exact ⟨⟨Unit, {smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl}, inferInstance⟩, fun _ _ => Subsingleton.elim _ _⟩

theorem blocked (κ : Cardinal.{0}) : ¬ Permitted Bool publicLabels κ := by
  rintro ⟨s, hs, _, d⟩
  obtain ⟨m⟩ := s.inhabited
  exact two.1 ⟨s.Mark, s.action, m, fun g => hs g m, d⟩

/-- One witness carrying an interchangeable lift as evidence. -/
def Certified := Unit × Wild.Lift
instance certifiedExists : Nonempty Certified := inferInstanceAs (Nonempty (Unit × Wild.Lift))
instance certifiedAction : MulAction Wild.Perm Certified where
  smul g p := (p.1, g • p.2)
  one_smul p := Prod.ext rfl (one_smul _ p.2)
  mul_smul g h p := Prod.ext rfl (mul_smul g h p.2)

theorem evidence_bound : minimum Wild.Perm Certified = 𝔠 := by
  apply le_antisymm
  · apply (threshold _ _ _).mp
    exact project (Y := Certified) Wild.Perm Wild.Lift (fun x => (((), x) : Certified)) (fun _ _ => rfl)
      ((threshold _ _ _).mpr Wild.exact_cost.le)
  · exact Wild.transfer (fun p : Certified => p.2) (fun _ _ => rfl)
      ((threshold _ _ _).mpr le_rfl)

/-- The projection to the same unique witness is invariant under the same group. -/
theorem witness_only :
    let _ : MulAction Wild.Perm Unit :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    Internal Wild.Perm Unit ∧
    ∀ (g : Wild.Perm) (p : Certified), (g • p).1 = g • p.1 := by
  intro
  exact ⟨(internal_iff _ _).mpr ((one_iff _ _).mpr ⟨(), fun _ => rfl⟩), fun _ _ => rfl⟩

end AEC.Illustrations

#print axioms AEC.Illustrations.no_section
#print axioms AEC.Illustrations.fixed
#print axioms AEC.Illustrations.two
#print axioms AEC.Illustrations.integer
#print axioms AEC.Illustrations.ultrafilter
#print axioms AEC.Illustrations.winding
#print axioms AEC.Illustrations.publicLabels
#print axioms AEC.Illustrations.public_policy_inhabited
#print axioms AEC.Illustrations.blocked
#print axioms AEC.Illustrations.Certified
#print axioms AEC.Illustrations.certifiedExists
#print axioms AEC.Illustrations.certifiedAction
#print axioms AEC.Illustrations.evidence_bound
#print axioms AEC.Illustrations.witness_only
