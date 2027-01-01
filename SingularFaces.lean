import SimplexTriangle
import IntegralChains

/-! The singular simplicial set in degrees zero, one and two. -/
set_option warningAsError true
noncomputable section
namespace AEC.Singular.Simplex
open Convexity CategoryTheory unitInterval
open scoped Simplicial

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
variable {x y z : X}

def param : simplex X n ≃ C(Delta n,X) := TopCat.toSSetObjEquiv (TopCat.of X) _

def vertex (x : X) : simplex X 0 := param.symm (ContinuousMap.const _ x)
def point (s : simplex X 0) : X := param s (.single 0)

def arrow (p : Path x y) : simplex X 1 :=
  param.symm (p.toContinuousMap.comp ⟨_,StdSimplex.homeomorphI.continuous⟩)

theorem arrow_eval (p : Path x y) (t : I) :
    param (arrow p) (StdSimplex.homeomorphI.symm t) = p t := by
  rw [arrow,Equiv.apply_symm_apply]
  exact congrArg p (StdSimplex.homeomorphI.apply_symm_apply t)

theorem arrow_ext {s : simplex X 1} (p : Path x y)
    (h : ∀ t, param s (StdSimplex.homeomorphI.symm t) = p t) : s = arrow p := by
  apply param.injective
  apply ContinuousMap.ext
  intro u
  obtain ⟨t,rfl⟩ := StdSimplex.homeomorphI.symm.surjective u
  exact (h t).trans (arrow_eval p t).symm

theorem arrow_onto (s : simplex X 1) : ∃ (x y : X) (p : Path x y), s = arrow p := by
  let c := (param s).comp ⟨_,StdSimplex.homeomorphI.symm.continuous⟩
  exact ⟨c 0,c 1,⟨c,rfl,rfl⟩,arrow_ext _ (fun _ => rfl)⟩

theorem face_eval (s : simplex X (n+1)) (i : Fin (n+2)) (u : Delta n) :
    param ((sing X).δ i s) u = param s (StdSimplex.map i.succAbove u) := rfl

theorem arrow_faces (p : Path x y) :
    (sing X).δ 0 (arrow p) = vertex y ∧ (sing X).δ 1 (arrow p) = vertex x := by
  let : Subsingleton (Delta 0) := inferInstanceAs (Subsingleton (StdSimplex ℝ (Fin 1)))
  constructor <;> apply param.injective <;> apply ContinuousMap.ext <;> intro u <;>
    rw [Subsingleton.elim u (.single 0),face_eval,StdSimplex.map_single,vertex,
      Equiv.apply_symm_apply]
  · change param (arrow p) (.single 1) = y
    rw [← StdSimplex.homeomorphI_symm_one,arrow_eval,p.target]
  · change param (arrow p) (.single 0) = x
    rw [← StdSimplex.homeomorphI_symm_zero,arrow_eval,p.source]

theorem arrow_map (f : C(X,Y)) (p : Path x y) :
    (TopCat.toSSet.map (TopCat.ofHom f)).app _ (arrow p) = arrow (p.map f.continuous) := by
  apply arrow_ext
  intro t
  exact congrArg f (arrow_eval p t)

theorem triangle_iff (p : Path x y) (q : Path y z) (r : Path x z) :
    Fills p q r ↔ ∃ s : simplex X 2, (sing X).δ 2 s = arrow p ∧
      (sing X).δ 0 s = arrow q ∧ (sing X).δ 1 s = arrow r := by
  rw [fills_faces]
  constructor
  · rintro ⟨f,h,k,l⟩
    refine ⟨param.symm f,arrow_ext p ?_,arrow_ext q ?_,arrow_ext r ?_⟩ <;>
      intro t <;> rw [face_eval,Equiv.apply_symm_apply]
    · exact h t
    · exact k t
    · exact l t
  · rintro ⟨s,h,k,l⟩
    refine ⟨param s,fun t => ?_,fun t => ?_,fun t => ?_⟩ <;>
      unfold side <;> rw [← face_eval] <;> simp only [h,k,l,arrow_eval]

def along (s : simplex X 2) (i : Fin 3) :
    Path (param s (.single (i.succAbove 0))) (param s (.single (i.succAbove 1))) where
  toFun t := param s (side i t)
  continuous_toFun := by unfold side; fun_prop
  source' := by simp [side]
  target' := by simp [side]

theorem face_along (s : simplex X 2) (i : Fin 3) :
    (sing X).δ i s = arrow (along s i) := arrow_ext _ (fun _ => rfl)

theorem filled (s : simplex X 2) : Fills (along s 2) (along s 0) (along s 1) :=
  (triangle_iff _ _ _).mpr ⟨s,face_along s 2,face_along s 0,face_along s 1⟩

end AEC.Singular.Simplex

#print axioms AEC.Singular.Simplex.param
#print axioms AEC.Singular.Simplex.vertex
#print axioms AEC.Singular.Simplex.point
#print axioms AEC.Singular.Simplex.arrow
#print axioms AEC.Singular.Simplex.arrow_eval
#print axioms AEC.Singular.Simplex.arrow_ext
#print axioms AEC.Singular.Simplex.arrow_onto
#print axioms AEC.Singular.Simplex.face_eval
#print axioms AEC.Singular.Simplex.arrow_faces
#print axioms AEC.Singular.Simplex.arrow_map
#print axioms AEC.Singular.Simplex.triangle_iff
#print axioms AEC.Singular.Simplex.along
#print axioms AEC.Singular.Simplex.face_along
#print axioms AEC.Singular.Simplex.filled
