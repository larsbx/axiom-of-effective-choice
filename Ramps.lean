import VisitTurns

/-! Replace each marked visit by a linear turn in its own time interval. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Diagram
open Wild Traversal Bouquet Excursions unitInterval Set
variable {p : Loop}

def ramp (e : Visit p) (t : I) : ℝ :=
  max 0 (min 1 ((t.val - e.a.val) / (e.b.val - e.a.val)))

theorem ramp_cont (e : Visit p) : Continuous (ramp e) := by unfold ramp; fun_prop

theorem width (e : Visit p) : 0 < e.b.val - e.a.val := sub_pos.mpr e.lt

theorem before_ramp (e : Visit p) {t : I} (h : t ≤ e.a) : ramp e t = 0 :=
  max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (width e).le))

theorem after_ramp (e : Visit p) {t : I} (h : e.b ≤ t) : ramp e t = 1 := by
  have k : 1 ≤ (t.val - e.a.val) / (e.b.val - e.a.val) :=
    (one_le_div (width e)).mpr (sub_le_sub_right (show e.b.val ≤ t.val from h) _)
  rw [ramp,min_eq_left k,max_eq_right zero_le_one]

theorem on_ramp (e : Visit p) {t : I} (l : e.a ≤ t) (r : t ≤ e.b) :
    ramp e t = (t.val - e.a.val) / (e.b.val - e.a.val) := by
  rw [ramp,min_eq_right ((div_le_one (width e)).mpr (sub_le_sub_right (show t.val ≤ e.b.val from r) _)),
    max_eq_right (div_nonneg (sub_nonneg.mpr (show e.a.val ≤ t.val from l)) (width e).le)]

def pulse (e : Visit p) (t : I) : Circle := ↑(delta e * ramp e t)

theorem pulse_cont (e : Visit p) : Continuous (pulse e) :=
  (AddCircle.continuous_mk' 1).comp (continuous_const.mul (ramp_cont e))

theorem pulse_active (e : Visit p) {t : I} (h : pulse e t ≠ 0) :
    t ∈ Ioo e.a e.b ∧ live e := by
  refine ⟨⟨lt_of_not_ge ?_,lt_of_not_ge ?_⟩,?_⟩
  · intro k; exact h (by rw [pulse,before_ramp e k,mul_zero]; rfl)
  · intro k; exact h (by rw [pulse,after_ramp e k,mul_one,integral])
  · intro k; exact h (by rw [pulse,k,zero_mul]; rfl)

def clipped (e : Visit p) (t : I) : ℝ :=
  height p e.i (max e.a (min t e.b)) - height p e.i e.a

theorem clipped_cont (e : Visit p) : Continuous (clipped e) := by unfold clipped; fun_prop

theorem clipped_on (e : Visit p) {t : I} (h : t ∈ Ioo e.a e.b) :
    (↑(clipped e t) : Circle) = (p t).val e.i := by
  rw [clipped,min_eq_left h.2.le,max_eq_right h.1.le,AddCircle.coe_sub,height_spec,
    height_spec,e.start]
  exact sub_zero _

theorem clipped_off (e : Visit p) {t : I} (h : t ∉ Ioo e.a e.b) :
    clipped e t = delta e * ramp e t := by
  by_cases l : e.a < t
  · have k := le_of_not_gt (show ¬ t < e.b from fun r => h ⟨l,r⟩)
    rw [clipped,min_eq_right k,max_eq_right e.lt.le,after_ramp e k,mul_one]; rfl
  have k := le_of_not_gt l
  rw [clipped,max_eq_left ((min_le_left _ _).trans k),sub_self,before_ramp e k,mul_zero]

theorem clipped_zero (e : Visit p) {t : I} (h : t ∉ Ioo e.a e.b) :
    (↑(clipped e t) : Circle) = 0 := by
  rw [clipped_off e h]
  exact of_not_not fun hn => h (pulse_active e hn).1

end AEC.Earring.Diagram

#print axioms AEC.Earring.Diagram.ramp
#print axioms AEC.Earring.Diagram.ramp_cont
#print axioms AEC.Earring.Diagram.width
#print axioms AEC.Earring.Diagram.before_ramp
#print axioms AEC.Earring.Diagram.after_ramp
#print axioms AEC.Earring.Diagram.on_ramp
#print axioms AEC.Earring.Diagram.pulse
#print axioms AEC.Earring.Diagram.pulse_cont
#print axioms AEC.Earring.Diagram.pulse_active
#print axioms AEC.Earring.Diagram.clipped
#print axioms AEC.Earring.Diagram.clipped_cont
#print axioms AEC.Earring.Diagram.clipped_on
#print axioms AEC.Earring.Diagram.clipped_off
#print axioms AEC.Earring.Diagram.clipped_zero
