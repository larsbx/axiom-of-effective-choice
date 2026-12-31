import ParabolicBand

/-! A band is silent outside its outer arc and underneath its inner arc. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Diagram
open Wild Traversal Excursions Fillings unitInterval
variable {p : Loop} {e f : Visit p}

theorem before_span (h : precedes e f) {t : I} (l : t ≤ e.a) : span e f t = 0 := by
  rw [span,before_ramp e l,before_ramp f (l.trans (e.lt.le.trans h)),sub_self]

theorem after_span (h : precedes e f) {t : I} (r : f.b ≤ t) : span e f t = 0 := by
  rw [span,after_ramp f r,after_ramp e (le_trans h (f.lt.le.trans r)),sub_self]

theorem band_base (h : precedes e f) (t : I) : band e f (0,t) = span e f t := by
  change min (span e f t) (max 0 ((roof e.a f.b t - (0 : ℝ)) / gap e f)) = _
  apply min_eq_left
  rw [sub_zero]
  rcases le_total t e.a with l|l
  · rw [before_span h l]; exact le_max_left _ _
  rcases le_total f.b t with r|r
  · rw [after_span h r]; exact le_max_left _ _
  exact le_trans ((le_div_iff₀ (gap_pos e f)).mpr (floor_bound h l r)) (le_max_right _ _)

theorem band_outside (h : precedes e f) (z : Square) (k : ¬ under e.a f.b z) :
    band e f z = 0 := by
  unfold band
  rcases le_or_gt z.2 e.a with l|l
  · rw [before_span h l,min_eq_left (le_max_left _ _)]
  rcases le_or_gt f.b z.2 with r|r
  · rw [after_span h r,min_eq_left (le_max_left _ _)]
  have m := le_of_not_gt (show ¬ z.1.val < roof e.a f.b z.2 from fun u => k ⟨l,r,u⟩)
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr m) (gap_pos e f).le),
    min_eq_right (span_bounds h z.2).1]

theorem band_inside (z : Square) (k : under e.b f.a z) : band e f z = 1 := by
  have le : 1 ≤ (roof e.a f.b z.2 - z.1.val) / gap e f := by
    apply (one_le_div (gap_pos e f)).mpr
    exact le_sub_iff_add_le.mpr ((add_le_add_right k.2.2.le _).trans (inner_gap e f z.2 k.1.le k.2.1.le))
  rw [band,span,after_ramp e k.1.le,before_ramp f k.2.1.le,sub_zero,
    min_eq_left (le.trans (le_max_right _ _))]

def paint (e f : Visit p) (z : Square) : Circle := ↑(delta e * band e f z)

theorem paint_cont (e f : Visit p) : Continuous (paint e f) :=
  (AddCircle.continuous_mk' 1).comp (continuous_const.mul (band_cont e f))

theorem paint_support (h : precedes e f) (z : Square) (k : paint e f z ≠ 0) :
    under e.a f.b z ∧ ¬ under e.b f.a z := by
  constructor
  · by_contra o
    apply k; rw [paint,band_outside h _ o,mul_zero]; rfl
  · intro a
    apply k; rw [paint,band_inside _ a,mul_one,integral]

theorem paint_base (h : precedes e f) (inv : delta f = -delta e) (t : I) :
    paint e f (0,t) = pulse e t + pulse f t := by
  rw [paint,band_base h,span,pulse,pulse,inv,neg_mul,mul_sub,sub_eq_add_neg,
    AddCircle.coe_add]

end AEC.Earring.Diagram

#print axioms AEC.Earring.Diagram.before_span
#print axioms AEC.Earring.Diagram.after_span
#print axioms AEC.Earring.Diagram.band_base
#print axioms AEC.Earring.Diagram.band_outside
#print axioms AEC.Earring.Diagram.band_inside
#print axioms AEC.Earring.Diagram.paint
#print axioms AEC.Earring.Diagram.paint_cont
#print axioms AEC.Earring.Diagram.paint_support
#print axioms AEC.Earring.Diagram.paint_base
