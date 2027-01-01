import PlanarCircles

/-! A homeomorphism of the whole plane carrying one round circle onto
another also carries the corresponding closed disks onto one another.
The proof uses only compactness and openness. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Planar.Ambient
open Metric Set

def disk (i : ℕ) : Set ℂ := closedBall (radius i : ℂ) (radius i)

theorem radius_order : StrictAnti radius := by
  intro i j h
  exact one_div_lt_one_div_of_lt (by positivity : 0 < (i : ℝ) + 1)
    (add_lt_add_left (Nat.cast_lt.mpr h) 1)

theorem real_dist (a b : ℝ) : dist (a : ℂ) (b : ℂ) = |a - b| := by
  rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

/-- The positive real endpoint witnesses failure of the reverse inclusion. -/
theorem nested {i j : ℕ} : disk j ⊆ disk i ↔ i ≤ j := by
  constructor
  · intro h
    have ht : ((2 * radius j : ℝ) : ℂ) ∈ disk j := by
      rw [disk,mem_closedBall,real_dist,show 2 * radius j - radius j = radius j by ring,
        abs_of_pos (positive j)]
    have e := h ht
    rw [disk,mem_closedBall,real_dist] at e
    apply radius_order.le_iff_ge.mp
    linarith [(abs_le.mp e).2]
  · intro h
    apply closedBall_subset_closedBall'
    rw [real_dist,abs_of_nonpos (sub_nonpos.mpr (radius_order.antitone h))]
    linarith

theorem rim_dist {i : ℕ} {z : ℂ} :
    OnCircle i z ↔ dist z (radius i : ℂ) = radius i := by
  rw [dist_eq_norm]
  rfl

/-- No interior point can maximize distance after applying an open map.
An open neighborhood of a maximizer would lie in a closed ball whose
boundary contains its image. -/
theorem disk_maps {i j : ℕ} (F : ℂ ≃ₜ ℂ)
    (h : ∀ z, OnCircle i z → OnCircle j (F z)) :
    MapsTo F (disk i) (disk j) := by
  let d (z : ℂ) := dist (F z) (radius j : ℂ)
  have hc : IsCompact (disk i) := isCompact_closedBall _ _
  have ne : (disk i).Nonempty := ⟨_,mem_closedBall_self (positive i).le⟩
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn ne (f := d) (by unfold d; fun_prop)
  have edge : OnCircle i x := by
    rw [rim_dist]
    apply (mem_closedBall.mp hx).eq_or_lt.resolve_right
    intro hi
    let U := ball (radius i : ℂ) (radius i)
    have sub : F '' U ⊆ closedBall (radius j : ℂ) (d x) := by
      rintro _ ⟨y,hy,rfl⟩
      exact mem_closedBall.mpr (hm (ball_subset_closedBall hy))
    have hint := interior_maximal sub (F.isOpenMap U isOpen_ball)
      (show F x ∈ F '' U from ⟨x,mem_ball.mpr hi,rfl⟩)
    rw [interior_closedBall',mem_ball] at hint
    exact (lt_irrefl (d x)) hint
  intro z hz
  exact mem_closedBall.mpr ((hm hz).trans_eq (rim_dist.mp (h x edge)))

theorem disk_image {i j : ℕ} (F : ℂ ≃ₜ ℂ)
    (h : ∀ z, OnCircle i z ↔ OnCircle j (F z)) :
    F '' disk i = disk j := by
  refine Subset.antisymm (disk_maps F (fun z => (h z).mp)).image_subset ?_
  have back : MapsTo F.symm (disk j) (disk i) := by
    apply disk_maps
    intro z hz
    exact (h _).mpr (by rw [F.apply_symm_apply]; exact hz)
  exact fun z hz => ⟨F.symm z,back hz,F.apply_symm_apply z⟩

end AEC.Earring.Planar.Ambient

#print axioms AEC.Earring.Planar.Ambient.disk
#print axioms AEC.Earring.Planar.Ambient.radius_order
#print axioms AEC.Earring.Planar.Ambient.real_dist
#print axioms AEC.Earring.Planar.Ambient.nested
#print axioms AEC.Earring.Planar.Ambient.rim_dist
#print axioms AEC.Earring.Planar.Ambient.disk_maps
#print axioms AEC.Earring.Planar.Ambient.disk_image
