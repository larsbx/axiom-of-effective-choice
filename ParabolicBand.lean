import Ramps
import VisitOrder

/-! A cancelling pair occupies the region between two parabolic arcs.
The inner arc leaves room for the letters between the two visits. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Diagram
open Wild Traversal Excursions Fillings unitInterval
variable {p : Loop}

def roof (a b t : I) := (t.val - a.val) * (b.val - t.val)
def under (a b : I) (z : Square) := a < z.2 ∧ z.2 < b ∧ z.1.val < roof a b z.2

theorem roof_mono {a b c d t : I} (l : a ≤ b) (h : b ≤ t) (k : t ≤ c) (r : c ≤ d) :
    roof b c t ≤ roof a d t := by
  exact mul_le_mul (sub_le_sub_left (show a.val ≤ b.val from l) _) (sub_le_sub_right (show c.val ≤ d.val from r) _)
    (sub_nonneg.mpr k) (sub_nonneg.mpr (l.trans h))

theorem under_mono {a b c d : I} {z : Square} (l : a ≤ b) (r : c ≤ d) (h : under b c z) :
    under a d z :=
  ⟨l.trans_lt h.1,h.2.1.trans_le r,h.2.2.trans_le (roof_mono l h.1.le h.2.1.le r)⟩

theorem under_edges {a b : I} {z : Square} (h : under a b z) :
    z.1 ≠ 1 ∧ z.2 ≠ 0 ∧ z.2 ≠ 1 := by
  obtain ⟨l,r,k⟩ := h
  have u : roof a b z.2 ≤ 1 := by
    have f : z.2.val - a.val ≤ 1 := (sub_le_self _ a.property.1).trans z.2.property.2
    have g : b.val - z.2.val ≤ 1 := (sub_le_self _ z.2.property.1).trans b.property.2
    exact (mul_le_mul f g (sub_nonneg.mpr r.le) zero_le_one).trans_eq (one_mul _)
  exact ⟨ne_of_lt (show z.1 < 1 from k.trans_le u),
    ne_of_gt ((unitInterval.nonneg a).trans_lt l),ne_of_lt (r.trans_le (unitInterval.le_one b))⟩

def gap (e f : Visit p) := (e.b.val - e.a.val) * (f.b.val - f.a.val)
theorem gap_pos (e f : Visit p) : 0 < gap e f := mul_pos (width e) (width f)

def span (e f : Visit p) (t : I) := ramp e t - ramp f t

theorem span_bounds {e f : Visit p} (h : precedes e f) (t : I) :
    0 ≤ span e f t ∧ span e f t ≤ 1 := by
  have bound (v : Visit p) : 0 ≤ ramp v t ∧ ramp v t ≤ 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  unfold span
  rcases le_total t e.b with ht|ht
  · rw [before_ramp f (ht.trans h),sub_zero]; exact bound e
  rw [after_ramp e ht]
  exact ⟨sub_nonneg.mpr (bound f).2,sub_le_self _ (bound f).1⟩

theorem inner_gap (e f : Visit p) (t : I) (l : e.b ≤ t) (r : t ≤ f.a) :
    gap e f + roof e.b f.a t ≤ roof e.a f.b t := by
  have hl : (0:ℝ) ≤ t.val - e.b.val := sub_nonneg.mpr l
  have hr : (0:ℝ) ≤ f.a.val - t.val := sub_nonneg.mpr r
  unfold gap roof
  nlinarith only [mul_nonneg hl (width f).le,mul_nonneg (width e).le hr]

theorem floor_bound {e f : Visit p} (h : precedes e f) {t : I} (l : e.a ≤ t) (r : t ≤ f.b) :
    span e f t * gap e f ≤ roof e.a f.b t := by
  unfold span
  rcases le_total t e.b with a|a
  · rw [on_ramp e l a,before_ramp f (a.trans h),sub_zero,gap,← mul_assoc,
      div_mul_cancel₀ _ (width e).ne']
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (show t.val ≤ f.a.val from a.trans h) _) (sub_nonneg.mpr l)
  rw [after_ramp e a]
  rcases le_total t f.a with b|b
  · rw [before_ramp f b,sub_zero,one_mul]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)))
      (inner_gap e f t a b)
  rw [on_ramp f b r,one_sub_div (width f).ne']
  unfold gap roof
  have eq : (f.b.val - f.a.val) - (t.val - f.a.val) = f.b.val - t.val := by ring
  rw [eq,mul_comm (e.b.val - e.a.val),← mul_assoc,div_mul_cancel₀ _ (width f).ne',mul_comm]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right (show e.b.val ≤ t.val from a) _) (sub_nonneg.mpr r)

def band (e f : Visit p) (z : Square) : ℝ :=
  min (span e f z.2) (max 0 ((roof e.a f.b z.2 - z.1.val) / gap e f))

theorem band_cont (e f : Visit p) : Continuous (band e f) := by
  unfold band span roof
  have he := ramp_cont e
  have hf := ramp_cont f
  fun_prop

end AEC.Earring.Diagram

#print axioms AEC.Earring.Diagram.roof
#print axioms AEC.Earring.Diagram.under
#print axioms AEC.Earring.Diagram.roof_mono
#print axioms AEC.Earring.Diagram.under_mono
#print axioms AEC.Earring.Diagram.under_edges
#print axioms AEC.Earring.Diagram.gap
#print axioms AEC.Earring.Diagram.gap_pos
#print axioms AEC.Earring.Diagram.span
#print axioms AEC.Earring.Diagram.span_bounds
#print axioms AEC.Earring.Diagram.inner_gap
#print axioms AEC.Earring.Diagram.floor_bound
#print axioms AEC.Earring.Diagram.band
#print axioms AEC.Earring.Diagram.band_cont
