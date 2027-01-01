import PlanarEarring
import GeometricWinding

/-! Coordinate retractions and the action of every circle permutation on
the planar space, including at the common tangent point. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Planar
open Wild

def forward : C(Space,Plane) := ⟨homeo,homeo.continuous⟩
def backward : C(Plane,Space) := ⟨homeo.symm,homeo.symm.continuous⟩

theorem backward_rim (i : ℕ) (t : Circle) : backward (rim i t) = axis i t :=
  homeo.symm_apply_eq.mpr (homeo_axis i t).symm

theorem backward_base : backward base = origin :=
  homeo.symm_apply_eq.mpr homeo_origin.symm

theorem rim_cont (i : ℕ) : Continuous (rim i) :=
  (homeo.continuous.comp (axis_cont i)).congr (fun t => homeo_axis i t)

def collapse (i : ℕ) : C(Plane,Circle) := (coord i).comp backward

theorem collapse_rim (i j : ℕ) (t : Circle) :
    collapse i (rim j t) = if i = j then t else 0 := by
  rw [collapse,ContinuousMap.comp_apply,backward_rim]
  rfl

theorem collapse_self (i : ℕ) (t : Circle) : collapse i (rim i t) = t := by
  rw [collapse_rim,ite_eq_left rfl]

def retractCircle (i : ℕ) : C(Plane,Plane) :=
  ⟨fun z => rim i (collapse i z),(rim_cont i).comp (collapse i).continuous⟩

theorem retract_formula (i : ℕ) (z : Plane) :
    (OnCircle i z.val → retractCircle i z = z) ∧
    (¬ OnCircle i z.val → retractCircle i z = base) := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := param_onto h
    have e : rim i t = z := Subtype.ext ht
    rw [← e]
    exact congrArg (rim i) (collapse_self i t)
  · intro h
    obtain ⟨j,t,rfl⟩ := rim_cover z
    have hij : i ≠ j := by rintro rfl; exact h (param_mem _ _)
    change rim i (collapse i (rim j t)) = base
    rw [collapse_rim,ite_eq_right hij,rim_zero]

def renameHomeo (g : Perm) : Plane ≃ₜ Plane :=
  (homeo.symm.trans (permHomeo g)).trans homeo

def renameMap (g : Perm) : C(Plane,Plane) := ⟨renameHomeo g,(renameHomeo g).continuous⟩

theorem conjugate (g : Perm) (x : Space) :
    renameMap g (forward x) = forward (permute g x) := by
  change homeo (permute g (homeo.symm (homeo x))) = _
  rw [homeo.symm_apply_apply]
  rfl

theorem rename_rim (g : Perm) (i : ℕ) (t : Circle) :
    renameMap g (rim i t) = rim (g i) t := by
  have e : permute g (axis i t) = axis (g i) t := by
    apply Subtype.ext
    funext j
    change (if g.symm j = i then t else 0) = if j = g i then t else 0
    simp only [g.symm_apply_eq]
  rw [← homeo_axis]
  change renameMap g (forward (axis i t)) = _
  rw [conjugate,e]
  exact homeo_axis _ _

theorem rename_base (g : Perm) : renameMap g base = base := by
  rw [← rim_zero 0,rename_rim,rim_zero,rim_zero]

/-- The ambient formula scales a circle about the common point. -/
theorem dilation (g : Perm) (i : ℕ) (z : Plane) (h : OnCircle i z.val) :
    (renameMap g z).val = (radius (g i) : ℂ) / (radius i : ℂ) * z.val := by
  obtain ⟨t,ht⟩ := param_onto h
  have e : rim i t = z := Subtype.ext ht
  rw [← e,rename_rim]
  change param (g i) t = (radius (g i) : ℂ) / (radius i : ℂ) * param i t
  have h0 : (radius i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (positive i).ne'
  rw [param,param,mul_sub,← mul_assoc,div_mul_cancel₀ _ h0]

instance onPoints : MulAction Perm Plane where
  smul g z := renameMap g z
  one_smul z := by
    obtain ⟨i,t,rfl⟩ := rim_cover z
    exact rename_rim 1 i t
  mul_smul g h z := by
    obtain ⟨i,t,rfl⟩ := rim_cover z
    change renameMap (g*h) (rim i t) = renameMap g (renameMap h (rim i t))
    rw [rename_rim,rename_rim,rename_rim]
    rfl

theorem collapse_permute (g : Perm) (z : Plane) (i : ℕ) :
    collapse i (g • z) = collapse (g.symm i) z := by
  obtain ⟨j,t,rfl⟩ := rim_cover z
  change collapse i (renameMap g (rim j t)) = _
  simp only [rename_rim,collapse_rim,g.symm_apply_eq]

end AEC.Earring.Planar

#print axioms AEC.Earring.Planar.forward
#print axioms AEC.Earring.Planar.backward
#print axioms AEC.Earring.Planar.backward_rim
#print axioms AEC.Earring.Planar.backward_base
#print axioms AEC.Earring.Planar.rim_cont
#print axioms AEC.Earring.Planar.collapse
#print axioms AEC.Earring.Planar.collapse_rim
#print axioms AEC.Earring.Planar.collapse_self
#print axioms AEC.Earring.Planar.retractCircle
#print axioms AEC.Earring.Planar.retract_formula
#print axioms AEC.Earring.Planar.renameHomeo
#print axioms AEC.Earring.Planar.renameMap
#print axioms AEC.Earring.Planar.conjugate
#print axioms AEC.Earring.Planar.rename_rim
#print axioms AEC.Earring.Planar.rename_base
#print axioms AEC.Earring.Planar.dilation
#print axioms AEC.Earring.Planar.onPoints
#print axioms AEC.Earring.Planar.collapse_permute
