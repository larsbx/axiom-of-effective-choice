import GeometricComparison
import Impossibility

/-! Exact information thresholds on the geometric earring. No assumption
of injectivity for the comparison is required. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring
open Wild Traversal Information Extension Cardinal MulAction

theorem sections_iff (κ : Cardinal.{0}) : Fits Perm (Splitting winds) κ ↔ 𝔠 ≤ κ :=
  threshold_sections Bouquet.free coverage κ

theorem lifts_iff (κ : Cardinal.{0}) : Fits Perm Fiber κ ↔ 𝔠 ≤ κ := by
  constructor
  · exact transfer (toLift Bouquet.free coverage)
      (fun g x => Subtype.ext (congrArg Additive.toMul (readCycle_natural g x.val)))
  · intro h
    exact project Perm _ evalOnes (fun _ _ => rfl) ((sections_iff κ).mpr h)

theorem full_orbit {X : Type} [MulAction Perm X]
    (cost : ∀ κ : Cardinal.{0}, Fits Perm X κ ↔ 𝔠 ≤ κ) (x : X) :
    #(orbit Perm x) = 𝔠 :=
  le_antisymm (mk_range_le.trans perm_bound)
    ((cost _).mp ((fits_iff Perm X _).mpr ⟨x,le_rfl⟩))

theorem lift_orbit (x : Fiber) : #(orbit Perm x) = 𝔠 := full_orbit lifts_iff x

theorem section_orbit (s : Splitting winds) : #(orbit Perm s) = 𝔠 := full_orbit sections_iff s

theorem geometric_grades :
    HasBand Perm Fiber .uncountable ∧ HasBand Perm (Splitting winds) .uncountable :=
  ⟨⟨inferInstance,fun h => aleph0_lt_continuum.not_ge ((lifts_iff _).mp h)⟩,
   ⟨geometric_section,fun h => aleph0_lt_continuum.not_ge ((sections_iff _).mp h)⟩⟩

theorem no_invariant :
    ¬ Internal Perm Fiber ∧ ¬ Internal Perm (Splitting winds) :=
  ⟨fun h => geometric_grades.1.2 (finite_countable _ _ (internal_finite _ _ h)),
   fun h => geometric_grades.2.2 (finite_countable _ _ (internal_finite _ _ h))⟩

/-- Each orbit of lifts embeds in the zero-winding subgroup by translation. -/
theorem kernel_lower : 𝔠 ≤ #winds.ker := by
  obtain ⟨x⟩ := fiber_exists
  let f (y : orbit Perm x) : winds.ker := ⟨y.val.val - x.val,by
    rw [AddMonoidHom.mem_ker,map_sub,y.val.property,x.property,sub_self]⟩
  have hf : Function.Injective f := by
    intro y z e
    exact Subtype.ext (Subtype.ext (sub_left_inj.mp (congrArg Subtype.val e)))
  rw [← lift_orbit x]
  exact mk_le_of_injective hf

end AEC.Earring

#print axioms AEC.Earring.sections_iff
#print axioms AEC.Earring.lifts_iff
#print axioms AEC.Earring.full_orbit
#print axioms AEC.Earring.lift_orbit
#print axioms AEC.Earring.section_orbit
#print axioms AEC.Earring.geometric_grades
#print axioms AEC.Earring.no_invariant
#print axioms AEC.Earring.kernel_lower
