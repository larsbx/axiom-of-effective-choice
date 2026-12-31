import ExcursionWords

/-! Contract a loop avoiding every half-turn by scaling the unique
centered real representatives. Scaling fixes the common origin. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Excursions
open Wild Traversal Bouquet unitInterval
attribute [local instance] Bouquet.onePos

def angle (x : Circle) : ℝ := (AddCircle.equivIco 1 (-(1/2 : ℝ)) x).val

theorem angle_zero : angle 0 = 0 := by
  unfold angle
  rw [← AddCircle.coe_zero (1 : ℝ)]
  exact AddCircle.equivIco_coe_of_mem (by constructor <;> norm_num)

theorem angle_cont {x : Circle} (h : x ≠ half) : ContinuousAt angle x := by
  have e : (↑(-(1/2 : ℝ)) : Circle) = half := by
    have k := AddCircle.coe_add 1 (-(1/2 : ℝ)) 1
    rw [AddCircle.coe_period,add_zero,show -(1/2 : ℝ)+1 = 1/2 by norm_num] at k
    exact k.symm
  exact continuousAt_subtype_val.comp
    (AddCircle.continuousAt_equivIco 1 (-(1/2 : ℝ)) (by rw [e]; exact h))

def shrink (x : Space) (u : I) : Space :=
  ⟨fun i => (((1-u.val)*angle (x.val i) : ℝ) : Circle), by
    obtain ⟨i,hi⟩ := x.property
    refine ⟨i,fun j hj => ?_⟩
    simp [hi j hj,angle_zero]⟩

theorem shrink_zero (u : I) : shrink origin u = origin := by
  apply Subtype.ext; funext i
  simp [shrink,origin,angle_zero]

theorem contract (p : Loop) (h : ∀ t i, (p t).val i ≠ half) : based p = 1 := by
  have hc : Continuous (fun z : I × I => shrink (p z.2) z.1) := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have k : Continuous (fun z : I × I => angle ((p z.2).val i)) :=
      continuous_iff_continuousAt.mpr fun z =>
        ContinuousAt.comp (f := fun w : I × I => (p w.2).val i) (angle_cont (h z.2 i)) (((coord i).continuous.comp
          (p.continuous.comp continuous_snd)).continuousAt)
    exact (AddCircle.continuous_mk' 1).comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul k)
  apply (Path.Homotopic.Quotient.eq (p := p) (q := Path.refl origin)).mpr
  refine ⟨{ toContinuousMap := ⟨_,hc⟩
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    apply Subtype.ext; funext i
    change (((1-(0 : I).val)*angle ((p t).val i) : ℝ) : Circle) = (p t).val i
    rw [show (0 : I).val = 0 from rfl,sub_zero,one_mul]; exact AddCircle.coe_equivIco
  · intro t
    apply Subtype.ext; funext i
    change (((1-(1 : I).val)*angle ((p t).val i) : ℝ) : Circle) = 0
    simp
  · intro u t ht
    change shrink (p t) u = p t
    rcases ht with rfl|ht
    · rw [Path.source,shrink_zero]
    · rw [show t = 1 from ht,Path.target,shrink_zero]

theorem quiet (p : Loop) (s : Alphabet) (h : ∀ t, p t ∈ U s) :
    retract s (based p) = 1 := by
  apply contract ((p.map (truncate s).continuous).cast (truncate_zero s).symm (truncate_zero s).symm)
  intro t i
  change (if i ∈ s then (p t).val i else 0) ≠ half
  split
  · exact h t i ‹_›
  · exact half_ne.symm

end AEC.Earring.Excursions

#print axioms AEC.Earring.Excursions.angle
#print axioms AEC.Earring.Excursions.angle_zero
#print axioms AEC.Earring.Excursions.angle_cont
#print axioms AEC.Earring.Excursions.shrink
#print axioms AEC.Earring.Excursions.shrink_zero
#print axioms AEC.Earring.Excursions.contract
#print axioms AEC.Earring.Excursions.quiet
