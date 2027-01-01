import AmbientPermutations
import PlanarCost

/-! Restrict the existing planar actions to the subgroup of permutations
admitting an extension. No action of arbitrary reparametrizations is assumed. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Planar.Ambient
open Wild Extension Information Cardinal MulAction

theorem fixed {X : Type} [MulAction Perm X] (g : extendible) (x : X) :
    g • x = x := by
  rw [Subgroup.smul_def, (extendible_iff g.val).mp g.property, one_smul]

theorem orbit_one {X : Type} [MulAction Perm X] (x : X) :
    #(orbit ↥extendible x) = 1 := by
  have e : orbit ↥extendible x = {x} := by
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      exact fixed g x
    · rintro (rfl : y = x)
      exact mem_orbit_self _
  rw [e,mk_singleton]

theorem fits_one (X : Type) [MulAction Perm X] [Nonempty X] (κ : Cardinal.{0}) :
    Fits ↥extendible X κ ↔ 1 ≤ κ := by
  rw [fits_iff]
  simp [orbit_one]

local instance fiberExists : Nonempty OnesFiber := ⟨⟨_,(onto_winding ones).choose_spec⟩⟩
local instance sectionsExist : Nonempty (Splitting winding) := Planar.split

theorem lifts (κ : Cardinal.{0}) : Fits ↥extendible OnesFiber κ ↔ 1 ≤ κ :=
  fits_one OnesFiber κ

theorem sections (κ : Cardinal.{0}) : Fits ↥extendible (Splitting winding) κ ↔ 1 ≤ κ :=
  fits_one (Splitting winding) κ

theorem minimum_costs :
    minimum ↥extendible OnesFiber = 1 ∧ minimum ↥extendible (Splitting winding) = 1 := by
  obtain ⟨x,hx⟩ := attained ↥extendible OnesFiber
  obtain ⟨s,hs⟩ := attained ↥extendible (Splitting winding)
  exact ⟨hx.symm.trans (orbit_one x),hs.symm.trans (orbit_one s)⟩

theorem internal_selections :
    Internal ↥extendible OnesFiber ∧ Internal ↥extendible (Splitting winding) := by
  rw [internal_iff,internal_iff,lifts,sections]
  exact ⟨le_rfl,le_rfl⟩

theorem zero_bits :
    Authorized.Fits OnesFiber (Set.univ : Set (Authorized.Scheme.{0,0} ↥extendible)) 0 ∧
    Authorized.Fits (Splitting winding) (Set.univ : Set (Authorized.Scheme.{0,0} ↥extendible)) 0 := by
  rw [← Information.finite_iff,← Information.finite_iff,lifts,sections]
  simp

/-- Exactly the budgets at which the change of symmetry changes feasibility. -/
theorem budget_gap (κ : Cardinal.{0}) :
    ((Fits ↥extendible OnesFiber κ ∧ ¬ Fits Perm OnesFiber κ) ↔ 1 ≤ κ ∧ κ < 𝔠) ∧
    ((Fits ↥extendible (Splitting winding) κ ∧ ¬ Fits Perm (Splitting winding) κ) ↔
      1 ≤ κ ∧ κ < 𝔠) := by
  rw [lifts,sections,Planar.lifts,Planar.sections,not_le]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- Zero bits still leaves at least a continuum of possible invariant outputs. -/
theorem many_fixed :
    𝔠 ≤ #(fixedPoints ↥extendible OnesFiber) ∧
    𝔠 ≤ #(fixedPoints ↥extendible (Splitting winding)) := by
  obtain ⟨x⟩ := fiberExists
  obtain ⟨s⟩ := sectionsExist
  constructor
  · rw [← lift_orbit_size x]
    exact mk_le_mk_of_subset (fun y _ => mem_fixedPoints.mpr fun g => fixed g y)
  · rw [← section_orbit_size s]
    exact mk_le_mk_of_subset (fun t _ => mem_fixedPoints.mpr fun g => fixed g t)

end AEC.Earring.Planar.Ambient

#print axioms AEC.Earring.Planar.Ambient.fixed
#print axioms AEC.Earring.Planar.Ambient.orbit_one
#print axioms AEC.Earring.Planar.Ambient.fits_one
#print axioms AEC.Earring.Planar.Ambient.fiberExists
#print axioms AEC.Earring.Planar.Ambient.sectionsExist
#print axioms AEC.Earring.Planar.Ambient.lifts
#print axioms AEC.Earring.Planar.Ambient.sections
#print axioms AEC.Earring.Planar.Ambient.minimum_costs
#print axioms AEC.Earring.Planar.Ambient.internal_selections
#print axioms AEC.Earring.Planar.Ambient.zero_bits
#print axioms AEC.Earring.Planar.Ambient.budget_gap
#print axioms AEC.Earring.Planar.Ambient.many_fixed
