import AmbientDisks
import PlanarActions

/-! Classify both setwise permutations of the round circles and extensions
of the particular reparametrizations from the intrinsic action. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Planar.Ambient
open Wild Set

/-- Setwise realization allows arbitrary changes of parameter. -/
def Realizes (F : ℂ ≃ₜ ℂ) (g : Perm) : Prop :=
  ∀ i z, OnCircle i z ↔ OnCircle (g i) (F z)

/-- Agreement with the whole intrinsic map, point by point. -/
def Extends (F : ℂ ≃ₜ ℂ) (g : Perm) : Prop :=
  ∀ z : Plane, F z.val = (renameMap g z).val

def Extendible (g : Perm) : Prop := ∃ F : ℂ ≃ₜ ℂ, Extends F g

variable {F : ℂ ≃ₜ ℂ} {g : Perm}

theorem image_iff : Realizes F g ↔
    ∀ i, F '' {z | OnCircle i z} = {z | OnCircle (g i) z} := by
  constructor
  · intro h i
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (h i x).mp hx
    · intro hz
      exact ⟨F.symm z,(h i _).mpr (by rw [F.apply_symm_apply]; exact hz),F.apply_symm_apply z⟩
  · intro h i z
    change z ∈ {x | OnCircle i x} ↔ F z ∈ {y | OnCircle (g i) y}
    rw [← h]
    refine ⟨fun hz => ⟨z,hz,rfl⟩,?_⟩
    rintro ⟨x,hx,e⟩
    exact F.injective e ▸ hx

theorem realizes_of_extends (h : Extends F g) : Realizes F g := by
  have e (i : ℕ) (t : Circle) : F (param i t) = param (g i) t := by
    have ht := h (rim i t)
    rw [rename_rim] at ht
    exact ht
  intro i z
  constructor
  · intro hz
    obtain ⟨t,rfl⟩ := param_onto hz
    rw [e]
    exact param_mem _ _
  · intro hz
    obtain ⟨t,ht⟩ := param_onto hz
    rw [← F.injective ((e i t).trans ht)]
    exact param_mem _ _

theorem order_iff (h : Realizes F g) (i j : ℕ) : g i ≤ g j ↔ i ≤ j := by
  rw [← nested,← disk_image F (h i),← disk_image F (h j),image_subset_image_iff F.injective,nested]

theorem rigid (h : Realizes F g) : g = 1 := by
  have m : Monotone g := fun i j => (order_iff h i j).mpr
  have n : Monotone g.symm := by
    intro i j hij
    rw [← order_iff h,g.apply_symm_apply,g.apply_symm_apply]
    exact hij
  apply Equiv.ext
  intro i
  have e : g i ≤ g.symm (g i) := (n.strictMono_of_injective g.symm.injective).le_apply
  rw [g.symm_apply_apply] at e
  exact le_antisymm e (m.strictMono_of_injective g.injective).le_apply

theorem setwise_iff (g : Perm) : (∃ F : ℂ ≃ₜ ℂ, Realizes F g) ↔ g = 1 := by
  constructor
  · rintro ⟨F,h⟩
    exact rigid h
  · rintro rfl
    exact ⟨Homeomorph.refl _,fun _ _ => Iff.rfl⟩

theorem extendible_iff (g : Perm) : Extendible g ↔ g = 1 := by
  constructor
  · rintro ⟨F,h⟩
    exact rigid (realizes_of_extends h)
  · rintro rfl
    exact ⟨Homeomorph.refl _,fun z => congrArg Subtype.val (one_smul Perm z).symm⟩

theorem swap_obstruction {i j : ℕ} (h : i ≠ j) :
    ¬ Extendible (Equiv.swap i j) := by
  intro he
  have e := DFunLike.congr_fun ((extendible_iff _).mp he) i
  rw [Equiv.swap_apply_left] at e
  exact h e.symm

/-- The subgroup is defined by ambient realizability, before using rigidity. -/
def extendible : Subgroup Perm where
  carrier := {g | Extendible g}
  one_mem' := (extendible_iff _).mpr rfl
  mul_mem' := fun {g h} hg hh => (extendible_iff _).mpr (by
    rw [(extendible_iff g).mp hg,(extendible_iff h).mp hh,one_mul])
  inv_mem' := fun {g} hg => (extendible_iff _).mpr (by
    rw [(extendible_iff g).mp hg,inv_one])

theorem subgroup_eq_bot : extendible = ⊥ := by
  ext g
  exact extendible_iff g

/-- A setwise realizer of the identity can still change points. -/
theorem reflection : ∃ F : ℂ ≃ₜ ℂ, Realizes F 1 ∧ ¬ Extends F 1 := by
  let R := Complex.conjCLE.toHomeomorph
  refine ⟨R,?_,?_⟩
  · intro i z
    change ‖z - (radius i : ℂ)‖ = radius i ↔
      ‖starRingEnd ℂ z - (radius i : ℂ)‖ = radius i
    rw [← Complex.norm_conj (z - _),map_sub,Complex.conj_ofReal]
  · intro h
    have ha : OnCircle 0 (1 + Complex.I) := by
      simp [cartesian,radius]
    let z : Plane := ⟨_,0,ha⟩
    have e : R z.val = z.val := (h z).trans (congrArg Subtype.val (one_smul Perm z))
    have he := congrArg Complex.im e
    change (starRingEnd ℂ (1 + Complex.I)).im = (1 + Complex.I).im at he
    norm_num at he

end AEC.Earring.Planar.Ambient

#print axioms AEC.Earring.Planar.Ambient.Realizes
#print axioms AEC.Earring.Planar.Ambient.Extends
#print axioms AEC.Earring.Planar.Ambient.Extendible
#print axioms AEC.Earring.Planar.Ambient.image_iff
#print axioms AEC.Earring.Planar.Ambient.realizes_of_extends
#print axioms AEC.Earring.Planar.Ambient.order_iff
#print axioms AEC.Earring.Planar.Ambient.rigid
#print axioms AEC.Earring.Planar.Ambient.setwise_iff
#print axioms AEC.Earring.Planar.Ambient.extendible_iff
#print axioms AEC.Earring.Planar.Ambient.swap_obstruction
#print axioms AEC.Earring.Planar.Ambient.extendible
#print axioms AEC.Earring.Planar.Ambient.subgroup_eq_bot
#print axioms AEC.Earring.Planar.Ambient.reflection
