import Mathlib.Topology.Homotopy.Path
import Mathlib.Tactic.Linarith

/-! Parametrize a closed triangle by sweeping its broken edge onto its base. -/
set_option warningAsError true
noncomputable section
namespace AEC.Singular
open unitInterval
def roof (t : I) := min (t : ℝ) (1-t)
abbrev Triangle := {z : I × ℝ // 0 ≤ z.2 ∧ z.2 ≤ roof z.1}

theorem roof_nonneg (t : I) : 0 ≤ roof t :=
  le_min t.property.1 (sub_nonneg.mpr t.property.2)

def sweep : C(I × I, Triangle) where
  toFun z := ⟨(z.2,(1 - (z.1 : ℝ)) * roof z.2),
    mul_nonneg (sub_nonneg.mpr z.1.property.2) (roof_nonneg _),
    mul_le_of_le_one_left (roof_nonneg _) (sub_le_self _ z.1.property.1)⟩
  continuous_toFun := by unfold roof; fun_prop

theorem sweep_onto : Function.Surjective sweep := by
  rintro ⟨⟨t,h⟩,h0,hle⟩
  change 0 ≤ h at h0
  change h ≤ roof t at hle
  by_cases e : roof t = 0
  · refine ⟨(1,t),Subtype.ext (Prod.ext rfl ?_)⟩
    change (1 - (1 : I).val)*roof t = h
    rw [e,mul_zero]
    exact le_antisymm h0 (hle.trans_eq e)
  have pos := (roof_nonneg t).lt_of_ne (Ne.symm e)
  have hlo := div_nonneg h0 pos.le
  have hu := (div_le_one pos).mpr hle
  refine ⟨(⟨1-h/roof t,by constructor <;> linarith⟩,t),Subtype.ext (Prod.ext rfl ?_)⟩
  change (1-(1-h/roof t))*roof t = h
  rw [sub_sub_cancel,div_mul_cancel₀ _ e]

theorem sweep_quotient : Topology.IsQuotientMap sweep :=
  sweep.continuous.isClosedMap.isQuotientMap sweep.continuous sweep_onto

variable {X : Type} [TopologicalSpace X] {x y z : X}

/-- The two sloping edges are parametrized together, each at double speed.
The horizontal edge has the opposite boundary sign. -/
def Fills (p : Path x y) (q : Path y z) (r : Path x z) : Prop :=
  ∃ f : C(Triangle,X), (∀ t, f (sweep (0,t)) = (p.trans q) t) ∧
    ∀ t, f (sweep (1,t)) = r t

theorem sweep_fiber {p q : Path x y} (F : p.Homotopy q) :
    Function.FactorsThrough (fun z => F z) sweep := by
  rintro ⟨s,t⟩ ⟨a,b⟩ e
  have ht : t = b := congrArg (fun w : Triangle => w.val.1) e
  subst b
  have he : (1-(s : ℝ))*roof t = (1-(a : ℝ))*roof t :=
    congrArg (fun w : Triangle => w.val.2) e
  by_cases h : roof t = 0
  · unfold roof at h
    rcases min_choice (t : ℝ) (1-t) with h' | h'
    · have hz : t = 0 := Subtype.ext (h'.symm.trans h)
      subst t; simp
    · have hz : t = 1 := Subtype.ext (sub_eq_zero.mp (h'.symm.trans h)).symm
      subst t; simp
  · have hs : s = a := Subtype.ext (by linarith [mul_right_cancel₀ h he])
    subst a; rfl

theorem fills_iff (p : Path x y) (q : Path y z) (r : Path x z) :
    Fills p q r ↔ (p.trans q).Homotopic r := by
  constructor
  · rintro ⟨f,h0,h1⟩
    refine ⟨{ toContinuousMap := f.comp sweep
              map_zero_left := h0
              map_one_left := h1
              prop' := ?_ }⟩
    intro s t ht
    change f (sweep (s,t)) = (p.trans q) t
    rw [← h0]
    congr 1
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change (1 - (s : ℝ)) * roof t = (1 - (0 : I).val) * roof t
    rcases ht with rfl | ht
    · simp [roof]
    · obtain rfl : t = 1 := ht
      simp [roof]
  · rintro ⟨F⟩
    let g : C(I × I, X) := ⟨F,F.continuous⟩
    let f := sweep_quotient.lift g (sweep_fiber F)
    have e (s t : I) : f (sweep (s,t)) = F (s,t) :=
      DFunLike.congr_fun (sweep_quotient.lift_comp g (sweep_fiber F)) (s,t)
    exact ⟨f,fun t => (e 0 t).trans (F.map_zero_left t),fun t => (e 1 t).trans (F.map_one_left t)⟩
end AEC.Singular

#print axioms AEC.Singular.roof
#print axioms AEC.Singular.Triangle
#print axioms AEC.Singular.roof_nonneg
#print axioms AEC.Singular.sweep
#print axioms AEC.Singular.sweep_onto
#print axioms AEC.Singular.sweep_quotient
#print axioms AEC.Singular.Fills
#print axioms AEC.Singular.sweep_fiber
#print axioms AEC.Singular.fills_iff
