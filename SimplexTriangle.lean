import SingularOne
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import Mathlib.Tactic.FinCases

/-! Identify the three parametrized faces of the standard simplex with the
two slopes and the base of the triangle used in the path presentation. -/
set_option warningAsError true
noncomputable section
namespace AEC.Singular.Simplex
open Convexity unitInterval
abbrev Delta (n : ℕ) := StdSimplex ℝ (Fin (n+1))

theorem total (w : Delta 2) : w.weights 0 + w.weights 1 + w.weights 2 = 1 := by
  rw [← Fin.sum_univ_three (fun i => w.weights i), StdSimplex.total_of_fintype]

def flat : C(Delta 2, Triangle) where
  toFun w := by
    have h := total w
    have a := w.nonneg 0
    have b := w.nonneg 1
    have c := w.nonneg 2
    change 0 ≤ w.weights 0 at a
    change 0 ≤ w.weights 1 at b
    change 0 ≤ w.weights 2 at c
    refine ⟨(⟨w.weights 2 + w.weights 1 / 2, by constructor <;> linarith⟩, w.weights 1 / 2),
      by dsimp; linarith, ?_⟩
    apply le_min <;> dsimp <;> linarith
  continuous_toFun := by dsimp only; fun_prop

theorem flat_injective : Function.Injective flat := by
  intro u v h
  have e : u.weights 2 + u.weights 1 / 2 = v.weights 2 + v.weights 1 / 2 :=
    congrArg (fun x : Triangle => x.val.1.val) h
  have d : u.weights 1 / 2 = v.weights 1 / 2 := congrArg (fun x : Triangle => x.val.2) h
  apply StdSimplex.ext
  apply Finsupp.ext
  intro i
  fin_cases i <;> dsimp <;> linarith [total u, total v]

def bary : C(Triangle, Delta 2) where
  toFun z := {
    weights := Finsupp.equivFunOnFinite.symm
      ![1 - (z.val.1 : ℝ) - z.val.2, 2 * z.val.2, (z.val.1 : ℝ) - z.val.2]
    nonneg := by
      have h := le_min_iff.mp z.property.2
      intro i
      fin_cases i <;> simp <;> linarith [z.property.1,h.1,h.2]
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
      simp
      ring }
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

theorem flat_bary (z : Triangle) : flat (bary z) = z := by
  apply Subtype.ext
  refine Prod.ext (Subtype.ext ?_) ?_ <;> simp [flat,bary]

def side (i : Fin 3) (t : I) : Delta 2 :=
  StdSimplex.map i.succAbove (StdSimplex.homeomorphI.symm t)

theorem side_weights (i : Fin 3) (t : I) (k : Fin 3) :
    (side i t).weights k = (if i.succAbove 0 = k then 1 - (t : ℝ) else 0) +
      (if i.succAbove 1 = k then (t : ℝ) else 0) := by
  unfold side
  change (StdSimplex.map i.succAbove (StdSimplex.duple (s := 1 - (t : ℝ)) (t := (t : ℝ))
    0 1 (by exact sub_nonneg.mpr t.property.2) t.property.1 (by simp))).weights k = _
  rw [StdSimplex.map_duple]
  simp [Finsupp.single_apply]; split <;> simp

def first (t : I) : I := ⟨(t : ℝ)/2, by constructor <;> linarith [t.property.1,t.property.2]⟩
def last (t : I) : I := ⟨((t : ℝ)+1)/2, by constructor <;> linarith [t.property.1,t.property.2]⟩

theorem slope₁ (t : I) : flat (side 2 t) = sweep (0,first t) := by
  apply Subtype.ext
  refine Prod.ext (Subtype.ext ?_) ?_ <;>
    norm_num [flat,side_weights,sweep,roof,first,Fin.succAbove]
  linarith [t.property.2]

theorem slope₂ (t : I) : flat (side 0 t) = sweep (0,last t) := by
  apply Subtype.ext
  refine Prod.ext (Subtype.ext ?_) ?_ <;>
    norm_num [flat,side_weights,sweep,roof,last,Fin.succAbove]
  · ring
  · rw [min_eq_right (by linarith [t.property.1])]
    ring

theorem base (t : I) : flat (side 1 t) = sweep (1,t) := by
  apply Subtype.ext
  refine Prod.ext (Subtype.ext ?_) ?_ <;> norm_num [flat,side_weights,sweep,Fin.succAbove]

variable {X : Type} [TopologicalSpace X] {x y z : X}
theorem fills_faces (p : Path x y) (q : Path y z) (r : Path x z) :
    Fills p q r ↔ ∃ f : C(Delta 2,X), (∀ t, f (side 2 t) = p t) ∧
      (∀ t, f (side 0 t) = q t) ∧ ∀ t, f (side 1 t) = r t := by
  constructor
  · rintro ⟨f,h,k⟩
    refine ⟨f.comp flat,fun t => ?_,fun t => ?_,fun t => ?_⟩
    · rw [ContinuousMap.comp_apply,slope₁,h,← Path.extend_apply,
        Path.extend_trans_of_le_half _ _ (by unfold first; dsimp; linarith [t.property.2])]
      rw [show 2 * (first t : ℝ) = t by simp [first]; ring,Path.extend_apply]
    · rw [ContinuousMap.comp_apply,slope₂,h,← Path.extend_apply,
        Path.extend_trans_of_half_le _ _ (by unfold last; dsimp; linarith [t.property.1])]
      rw [show 2 * (last t : ℝ) - 1 = t by simp [last]; ring,Path.extend_apply]
    · rw [ContinuousMap.comp_apply,base,k]
  · rintro ⟨f,h,k,l⟩
    refine ⟨f.comp bary,fun t => ?_,fun t => ?_⟩
    · rw [ContinuousMap.comp_apply,Path.trans_apply]
      split
      · rw [← h]
        apply congrArg f
        apply flat_injective
        rw [flat_bary,slope₁]
        exact congrArg (fun u => sweep (0,u)) (Subtype.ext (by simp [first]))
      · rw [← k]
        apply congrArg f
        apply flat_injective
        rw [flat_bary,slope₂]
        exact congrArg (fun u => sweep (0,u)) (Subtype.ext (by simp [last]))
    · rw [ContinuousMap.comp_apply,← l]
      exact congrArg f (flat_injective ((flat_bary _).trans (base t).symm))

end AEC.Singular.Simplex

#print axioms AEC.Singular.Simplex.Delta
#print axioms AEC.Singular.Simplex.total
#print axioms AEC.Singular.Simplex.flat
#print axioms AEC.Singular.Simplex.flat_injective
#print axioms AEC.Singular.Simplex.bary
#print axioms AEC.Singular.Simplex.flat_bary
#print axioms AEC.Singular.Simplex.side
#print axioms AEC.Singular.Simplex.side_weights
#print axioms AEC.Singular.Simplex.first
#print axioms AEC.Singular.Simplex.last
#print axioms AEC.Singular.Simplex.slope₁
#print axioms AEC.Singular.Simplex.slope₂
#print axioms AEC.Singular.Simplex.base
#print axioms AEC.Singular.Simplex.fills_faces
