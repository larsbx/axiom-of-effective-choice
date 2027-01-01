import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! The Hawaiian earring as a subspace of the complex plane. The definition
uses metric circles, independently of the parametrization or path model. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Planar
open Filter Topology

def radius (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

theorem positive (i : ℕ) : 0 < radius i := by unfold radius; positivity

theorem distinct : Function.Injective radius := by
  intro i j h
  simp [radius] at h
  exact h

def OnCircle (i : ℕ) (z : ℂ) : Prop := ‖z - (radius i : ℂ)‖ = radius i

abbrev Plane := {z : ℂ // ∃ i : ℕ, OnCircle i z}

theorem cartesian (i : ℕ) (z : ℂ) :
    OnCircle i z ↔ (z.re - radius i)^2 + z.im^2 = (radius i)^2 := by
  unfold OnCircle
  rw [← sq_eq_sq₀ (norm_nonneg _) (positive i).le,Complex.sq_norm,Complex.normSq_apply]
  simp [pow_two]

theorem tangent {i j : ℕ} {z : ℂ} (hi : OnCircle i z) (hj : OnCircle j z)
    (hne : i ≠ j) : z = 0 := by
  rw [cartesian] at hi hj
  have h : (radius i - radius j) * z.re = 0 := by linarith
  have hr := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (distinct.ne hne))
  rw [hr,zero_sub,neg_sq] at hi
  have him : z.im = 0 := sq_eq_zero_iff.mp (by linarith)
  exact Complex.ext hr him

/-- Start at the leftmost point and travel counterclockwise. -/
def param (i : ℕ) (t : AddCircle (1 : ℝ)) : ℂ :=
  (radius i : ℂ) - (radius i : ℂ) * (t.toCircle : ℂ)

theorem param_zero (i : ℕ) : param i 0 = 0 := by simp [param]

theorem param_mem (i : ℕ) (t : AddCircle (1 : ℝ)) : OnCircle i (param i t) := by
  unfold OnCircle param
  rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (positive i),Circle.norm_coe,mul_one]

theorem param_injective (i : ℕ) : Function.Injective (param i) := by
  intro t u h
  have h0 : (radius i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (positive i).ne'
  apply AddCircle.injective_toCircle one_ne_zero
  apply Circle.ext
  apply mul_left_cancel₀ h0
  simpa only [param,sub_right_inj] using h

theorem param_onto {i : ℕ} {z : ℂ} (hz : OnCircle i z) :
    ∃ t : AddCircle (1 : ℝ), param i t = z := by
  let r : ℂ := radius i
  have h0 : r ≠ 0 := Complex.ofReal_ne_zero.mpr (positive i).ne'
  have h : ‖(r - z) / r‖ = 1 := by
    rw [norm_div,norm_sub_rev,show ‖z - r‖ = radius i from hz,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (positive i),div_self (positive i).ne']
  let v : Circle := ⟨(r-z)/r,mem_sphere_zero_iff_norm.mpr h⟩
  obtain ⟨t,ht⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective v
  rw [AddCircle.homeomorphCircle_apply] at ht
  refine ⟨t,?_⟩
  unfold param
  rw [ht]
  change r - r * ((r-z) / r) = z
  rw [mul_div_cancel₀ _ h0,sub_sub_cancel]

theorem shrinking : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def scale : C(OnePoint ℕ, ℝ) :=
  OnePoint.continuousMapMk ⟨radius,continuous_of_discreteTopology⟩ 0 (by
    rw [coclosedCompact_eq_cocompact,cocompact_eq_atTop]
    exact shrinking)

end AEC.Earring.Planar

#print axioms AEC.Earring.Planar.radius
#print axioms AEC.Earring.Planar.positive
#print axioms AEC.Earring.Planar.distinct
#print axioms AEC.Earring.Planar.OnCircle
#print axioms AEC.Earring.Planar.Plane
#print axioms AEC.Earring.Planar.cartesian
#print axioms AEC.Earring.Planar.tangent
#print axioms AEC.Earring.Planar.param
#print axioms AEC.Earring.Planar.param_zero
#print axioms AEC.Earring.Planar.param_mem
#print axioms AEC.Earring.Planar.param_injective
#print axioms AEC.Earring.Planar.param_onto
#print axioms AEC.Earring.Planar.shrinking
#print axioms AEC.Earring.Planar.scale
