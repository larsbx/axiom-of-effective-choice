import EarringComparison
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-! Coordinate winding on actual continuous paths, independent of any word reading. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring
open Singular Wild
local instance period : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
abbrev Loop := Path origin origin

def coord (i : ℕ) : C(Space,Circle) :=
  ⟨fun x => x.val i, (continuous_apply i).comp continuous_subtype_val⟩

def circleClass (i : ℕ) (p : PiOne) : FundamentalGroup Circle 0 :=
  .of (Path.Homotopic.Quotient.map p (coord i))

def integer (i : ℕ) : PiOne →* Multiplicative ℤ where
  toFun p := AddCircle.windingNumberIso (0 : Circle) (circleClass i p)
  map_one' := map_one _
  map_mul' p q := by
    have h : circleClass i (p*q) = circleClass i q * circleClass i p := by
      obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective (x₀ := origin) (x₁ := origin) p
      obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective (x₀ := origin) (x₁ := origin) q
      exact congrArg (fun z : Path (0 : Circle) 0 => (CategoryTheory.End.of
        (Path.Homotopic.Quotient.mk z) : FundamentalGroup Circle 0))
        (Path.map_trans p q (coord i).continuous)
    rw [h,map_mul,mul_comm]

def winds : Integral →+ Base where
  toFun x i := (Group.Abelianization.lift (integer i) (hurewicz.symm x).toMul).toAdd
  map_zero' := by
    funext i
    rw [map_zero]
    exact congrArg Multiplicative.toAdd (map_one (Group.Abelianization.lift (integer i)))
  map_add' x y := by
    funext i
    rw [map_add]
    exact congrArg Multiplicative.toAdd
      (map_mul (Group.Abelianization.lift (integer i)) (hurewicz.symm x).toMul (hurewicz.symm y).toMul)

def trace (p : Loop) := cycle origin p

theorem wind_trace (p : Loop) (i : ℕ) :
    winds (trace p) i = AddCircle.windingNumber (x := (0 : Circle))
      (.of (.mk (p.map (coord i).continuous))) := by
  rw [trace,← hurewicz_loop]
  change (Group.Abelianization.lift (integer i) (hurewicz.symm (hurewicz _)).toMul).toAdd = _
  rw [hurewicz.symm_apply_apply]
  rfl

theorem wind_lift (p : Loop) (i : ℕ) (f : C(unitInterval,ℝ))
    (e : ∀ t, (f t : Circle) = (p t).val i) :
    (winds (trace p) i : ℝ) = f 1 - f 0 := by
  rw [wind_trace]
  exact (AddCircle.windingNumber_eq_div (p.map (coord i).continuous) f (by funext t; exact e t)).trans (div_one _)

theorem wind_zero (p : Loop) (i : ℕ) (h : ∀ t, (p t).val i = 0) :
    winds (trace p) i = 0 := by
  have e := wind_lift p i (ContinuousMap.const _ 0) (fun t => by simp [h])
  simpa using e

theorem trace_mul (p q : Loop) : trace (p.trans q) = trace p + trace q :=
  Subtype.ext (concatenate p q)

theorem trace_zero : trace (Path.refl origin) = 0 := Subtype.ext (constant _)
theorem trace_neg (p : Loop) : trace p.symm = -trace p := Subtype.ext (reverse_segment _)

def turn (i : ℕ) : Loop :=
  ((AddCircle.zsmulLoop 1 0 1).map (axis_cont i)).cast
    (Subtype.ext (by funext j; simp [origin,axis]))
    (Subtype.ext (by funext j; simp [origin,axis]))

theorem turn_other (i j : ℕ) (h : j ≠ i) (t : unitInterval) :
    (turn i t).val j = 0 := ite_eq_right h

theorem turn_self (i : ℕ) : winds (trace (turn i)) i = 1 := by
  have e := wind_lift (turn i) i ⟨fun t => t.val,continuous_subtype_val⟩ (by
    intro t
    change ((t.val : ℝ) : Circle) =
      (if i = i then AddCircle.zsmulLoop 1 0 1 t else 0)
    simp only [AddCircle.zsmulLoop_apply, ↓reduceIte]
    simp)
  simpa using e

theorem trace_surjective : Function.Surjective trace := by
  intro c
  obtain ⟨a,rfl⟩ := hurewicz.surjective c
  obtain ⟨p,rfl⟩ := represented origin a
  exact ⟨p,rfl⟩

theorem natural_winds (g : Perm) (c : Integral) (i : ℕ) :
    winds (g • c) i = winds c (g.symm i) := by
  obtain ⟨p,rfl⟩ := trace_surjective c
  rw [trace,act_cycle]
  exact (wind_trace (p.map (permute g).continuous) i).trans (wind_trace p (g.symm i)).symm

end AEC.Earring

#print axioms AEC.Earring.period
#print axioms AEC.Earring.Loop
#print axioms AEC.Earring.coord
#print axioms AEC.Earring.circleClass
#print axioms AEC.Earring.integer
#print axioms AEC.Earring.winds
#print axioms AEC.Earring.trace
#print axioms AEC.Earring.wind_trace
#print axioms AEC.Earring.wind_lift
#print axioms AEC.Earring.wind_zero
#print axioms AEC.Earring.trace_mul
#print axioms AEC.Earring.trace_zero
#print axioms AEC.Earring.trace_neg
#print axioms AEC.Earring.turn
#print axioms AEC.Earring.turn_other
#print axioms AEC.Earring.turn_self
#print axioms AEC.Earring.trace_surjective
#print axioms AEC.Earring.natural_winds
