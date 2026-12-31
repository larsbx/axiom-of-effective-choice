import Ramps
import VisitOrder

/-! Straighten marked visits simultaneously. The unmarked remainder
in each circle misses the halfway point, so its centered angle is continuous. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Diagram
open Wild Traversal Bouquet Excursions unitInterval Set
open scoped Classical
attribute [local instance] Bouquet.onePos
variable {p : Loop}

theorem circle_sum (F : Finset (Visit p)) (f : Visit p → ℝ) :
    (↑(∑ e ∈ F, f e) : Circle) = ∑ e ∈ F, (↑(f e) : Circle) :=
  map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))) f F

def raw (p : Loop) (i : ℕ) (t : I) := ∑ e ∈ visits p i, clipped e t
def linear (p : Loop) (i : ℕ) (t : I) := ∑ e ∈ visits p i, delta e * ramp e t

theorem raw_cont (p : Loop) (i : ℕ) : Continuous (raw p i) :=
  continuous_finsetSum _ fun e _ => clipped_cont e

theorem linear_cont (p : Loop) (i : ℕ) : Continuous (linear p i) :=
  continuous_finsetSum _ fun e _ => continuous_const.mul (ramp_cont e)

theorem visit_index {i : ℕ} {e : Visit p} (he : e ∈ visits p i) : e.i = i :=
  (finite_visits p i).choose_spec.1 e he

theorem residual (p : Loop) (i : ℕ) (t : I) :
    (p t).val i - (↑(raw p i t) : Circle) ≠ half := by
  rw [raw,circle_sum]
  by_cases h : ∃ e ∈ visits p i, t ∈ Ioo e.a e.b
  · obtain ⟨e,he,ht⟩ := h
    rw [Finset.sum_eq_single_of_mem e he,clipped_on e ht,visit_index he,sub_self]
    · exact half_ne.symm
    · exact fun f _ hfe => clipped_zero f fun k => hfe (same k ht)
  push Not at h
  rw [Finset.sum_eq_zero (fun e he => clipped_zero e (h e he)),sub_zero]
  intro k
  obtain ⟨f,hf,ht⟩ := (finite_visits p i).choose_spec.2 t k
  exact h f hf ht

def correction (p : Loop) (i : ℕ) (t : I) : ℝ :=
  raw p i t - linear p i t + angle ((p t).val i - (↑(raw p i t) : Circle))

theorem correction_cont (p : Loop) (i : ℕ) : Continuous (correction p i) := by
  apply (raw_cont p i |>.sub (linear_cont p i)).add
  have h := ((coord i).continuous.comp p.continuous).sub
    ((AddCircle.continuous_mk' 1).comp (raw_cont p i))
  exact continuous_iff_continuousAt.mpr fun t =>
    ContinuousAt.comp (f := fun u : I => (p u).val i - (↑(raw p i u) : Circle))
      (angle_cont (residual p i t)) h.continuousAt

theorem correction_zero (p : Loop) (i : ℕ) (t : I) (h : (p t).val i = 0) :
    correction p i t = 0 := by
  have off (e : Visit p) (he : e ∈ visits p i) : t ∉ Ioo e.a e.b :=
    fun k => e.active t k (by rw [visit_index he,h])
  have eq : raw p i t = linear p i t :=
    Finset.sum_congr rfl (fun e he => clipped_off e (off e he))
  have z : (↑(raw p i t) : Circle) = 0 := by
    rw [raw,circle_sum]
    exact Finset.sum_eq_zero fun e he => clipped_zero e (off e he)
  rw [correction,z,eq,h,sub_self,sub_self,angle_zero,zero_add]

def deform (p : Loop) (u t : I) : Space :=
  ⟨fun i => (p t).val i - (↑(u.val * correction p i t) : Circle), by
    obtain ⟨k,hk⟩ := (p t).property
    refine ⟨k,fun j hj => ?_⟩
    change (p t).val j - (↑(u.val * correction p j t) : Circle) = 0
    rw [correction_zero p j t (hk j hj),hk j hj,mul_zero,AddCircle.coe_zero,sub_zero]⟩

theorem deform_cont (p : Loop) : Continuous (fun z : I × I => deform p z.1 z.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact ((coord i).continuous.comp (p.continuous.comp continuous_snd)).sub
    ((AddCircle.continuous_mk' 1).comp ((continuous_subtype_val.comp continuous_fst).mul
      ((correction_cont p i).comp continuous_snd)))

theorem deform_fixed (p : Loop) (u t : I) (h : p t = origin) : deform p u t = origin := by
  apply Subtype.ext; funext i
  have hi : (p t).val i = 0 := by rw [h]; rfl
  change (p t).val i - (↑(u.val * correction p i t) : Circle) = 0
  rw [correction_zero p i t hi,hi,mul_zero,AddCircle.coe_zero,sub_zero]

def straight (p : Loop) : Loop where
  toFun t := deform p 1 t
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact ((coord i).continuous.comp p.continuous).sub
      ((AddCircle.continuous_mk' 1).comp (continuous_const.mul (correction_cont p i)))
  source' := deform_fixed p 1 0 p.source
  target' := deform_fixed p 1 1 p.target

theorem same_class (p : Loop) : based p = based (straight p) := by
  apply (Path.Homotopic.Quotient.eq (p := p) (q := straight p)).mpr
  refine ⟨{ toContinuousMap := ⟨_,deform_cont p⟩
            map_zero_left := ?_
            map_one_left := fun _ => rfl
            prop' := ?_ }⟩
  · intro t
    apply Subtype.ext; funext i
    change (p t).val i - (↑((0 : I).val * correction p i t) : Circle) = (p t).val i
    rw [show (0 : I).val = 0 from rfl,zero_mul,AddCircle.coe_zero,sub_zero]
  · intro u t ht
    change deform p u t = p t
    rcases ht with rfl|ht
    · exact (deform_fixed p u 0 p.source).trans p.source.symm
    rw [show t = 1 from ht]
    exact (deform_fixed p u 1 p.target).trans p.target.symm

theorem straight_coord (p : Loop) (t : I) (i : ℕ) :
    (straight p t).val i = ∑ e ∈ visits p i, pulse e t := by
  change (p t).val i - (↑((1 : I).val * correction p i t) : Circle) = _
  rw [show (1 : I).val = 1 from rfl,one_mul,correction,AddCircle.coe_add,AddCircle.coe_sub,
    angle,AddCircle.coe_equivIco,linear,
    circle_sum (visits p i) (fun e => delta e * ramp e t)]
  unfold pulse
  abel

end AEC.Earring.Diagram

#print axioms AEC.Earring.Diagram.circle_sum
#print axioms AEC.Earring.Diagram.raw
#print axioms AEC.Earring.Diagram.linear
#print axioms AEC.Earring.Diagram.raw_cont
#print axioms AEC.Earring.Diagram.linear_cont
#print axioms AEC.Earring.Diagram.visit_index
#print axioms AEC.Earring.Diagram.residual
#print axioms AEC.Earring.Diagram.correction
#print axioms AEC.Earring.Diagram.correction_cont
#print axioms AEC.Earring.Diagram.correction_zero
#print axioms AEC.Earring.Diagram.deform
#print axioms AEC.Earring.Diagram.deform_cont
#print axioms AEC.Earring.Diagram.deform_fixed
#print axioms AEC.Earring.Diagram.straight
#print axioms AEC.Earring.Diagram.same_class
#print axioms AEC.Earring.Diagram.straight_coord
