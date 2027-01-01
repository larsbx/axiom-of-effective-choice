import AmbientPermutations

/-! An ambient map preserving the union must permute the circles.
No permutation or fixed basepoint is required in the hypothesis. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Planar.Ambient
open Wild Set

def unionSet : Set ℂ := {z | ∃ i, OnCircle i z}

theorem punctured (t : Circle) : IsPreconnected ({t}ᶜ : Set Circle) := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective t
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) a
  change IsPreconnected e.target
  rw [← e.image_source_eq_target]
  exact IsPreconnected.image isPreconnected_Ioo e e.continuousOn

/-- An embedded circle misses the origin or meets it in just one parameter.
In either case the remaining parameter set is preconnected. -/
theorem off_base (f : C(Circle,Plane)) (hf : Function.Injective f) :
    IsPreconnected {t | f t ≠ base} := by
  by_cases h : ∃ t, f t = base
  · obtain ⟨t,ht⟩ := h
    rw [← ht]
    simpa only [hf.ne_iff] using
      (show IsPreconnected {u | u ≠ t} from punctured t)
  · have e : {t | f t ≠ base} = univ := eq_univ_of_forall (not_exists.mp h)
    rw [e]
    exact isPreconnected_univ

theorem single_circle (f : C(Circle,Plane)) (hf : Function.Injective f) :
    ∃ i, ∀ t, OnCircle i (f t).val := by
  by_cases h : ∃ t, f t ≠ base
  · obtain ⟨a,ha⟩ := h
    obtain ⟨i,hi⟩ := (f a).property
    let r := (retractCircle i).comp f
    let U := {t | r t ≠ base}
    let V := {t | r t ≠ f t}
    have hu : IsOpen U := isOpen_ne_fun r.continuous continuous_const
    have hv : IsOpen V := isOpen_ne_fun r.continuous f.continuous
    have hd : Disjoint U V := by
      apply disjoint_left.mpr
      intro t u v
      by_cases e : OnCircle i (f t).val
      · exact v ((retract_formula i _).1 e)
      · exact u ((retract_formula i _).2 e)
    have hc : {t | f t ≠ base} ⊆ U ∪ V := by
      intro t ht
      by_cases e : r t = f t
      · exact Or.inl (show r t ≠ base by rw [e]; exact ht)
      · exact Or.inr e
    have ha' : r a ≠ base := by
      rw [show r a = f a from (retract_formula i _).1 hi]
      exact ha
    have hs := (off_base f hf).subset_left_of_subset_union hu hv hd hc ⟨a,ha,ha'⟩
    refine ⟨i,fun t => ?_⟩
    by_cases e : f t = base
    · rw [e,base_zero,← param_zero i]
      exact param_mem i 0
    · by_contra he
      exact hs e ((retract_formula i _).2 he)
  · refine ⟨0,fun t => ?_⟩
    rw [not_not.mp (not_exists.mp h t)]
    exact param_mem 0 0

theorem circle_inclusion (F : ℂ ≃ₜ ℂ) (h : MapsTo F unionSet unionSet) (i : ℕ) :
    ∃ j, ∀ z, OnCircle i z → OnCircle j (F z) := by
  let f : C(Circle,Plane) :=
    ⟨fun t => ⟨F (param i t),h (show param i t ∈ unionSet from ⟨i,param_mem _ _⟩)⟩,
      Continuous.subtype_mk (F.continuous.comp (continuous_subtype_val.comp (rim_cont i))) _⟩
  have hf : Function.Injective f := by
    intro s t e
    exact param_injective i (F.injective (congrArg Subtype.val e))
  obtain ⟨j,hj⟩ := single_circle f hf
  refine ⟨j,fun z hz => ?_⟩
  obtain ⟨t,rfl⟩ := param_onto hz
  exact hj t

theorem labels_unique {i j : ℕ} (h : ∀ z, OnCircle i z → OnCircle j z) : i = j := by
  have ht : OnCircle i ((2 * radius i : ℝ) : ℂ) := by
    rw [rim_dist,real_dist,show 2 * radius i - radius i = radius i by ring,
      abs_of_pos (positive i)]
  by_contra hne
  exact (Complex.ofReal_ne_zero.mpr (mul_pos zero_lt_two (positive i)).ne')
    (tangent ht (h _ ht) hne)

theorem permutes (F : ℂ ≃ₜ ℂ) (h : F '' unionSet = unionSet) :
    ∃ g : Perm, Realizes F g := by
  have h₁ : MapsTo F unionSet unionSet := fun z hz => h ▸ mem_image_of_mem F hz
  have h₂ : MapsTo F.symm unionSet unionSet := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := (show z ∈ F '' unionSet by rwa [h])
    rwa [F.symm_apply_apply]
  choose g hg using circle_inclusion F h₁
  choose k hk using circle_inclusion F.symm h₂
  have l (i : ℕ) : k (g i) = i := by
    symm
    apply labels_unique
    intro z hz
    simpa only [F.symm_apply_apply] using hk _ _ (hg i z hz)
  have r (i : ℕ) : g (k i) = i := by
    symm
    apply labels_unique
    intro z hz
    simpa only [F.apply_symm_apply] using hg _ _ (hk i z hz)
  refine ⟨⟨g,k,l,r⟩,fun i z => ⟨hg i z,fun hz => ?_⟩⟩
  simpa only [l,F.symm_apply_apply] using hk (g i) (F z) hz

theorem fixes_circles (F : ℂ ≃ₜ ℂ) (h : F '' unionSet = unionSet) :
    ∀ i, F '' {z | OnCircle i z} = {z | OnCircle i z} := by
  obtain ⟨g,hg⟩ := permutes F h
  rw [rigid hg] at hg
  exact fun i => (image_iff.mp hg) i

theorem fixes_origin (F : ℂ ≃ₜ ℂ) (h : F '' unionSet = unionSet) : F 0 = 0 := by
  have e : Realizes F 1 := image_iff.mpr (fixes_circles F h)
  have hz (i : ℕ) : OnCircle i (F 0) := by
    apply (e i 0).mp
    rw [← param_zero i]
    exact param_mem _ _
  exact tangent (hz 0) (hz 1) (by decide)

end AEC.Earring.Planar.Ambient

#print axioms AEC.Earring.Planar.Ambient.unionSet
#print axioms AEC.Earring.Planar.Ambient.punctured
#print axioms AEC.Earring.Planar.Ambient.off_base
#print axioms AEC.Earring.Planar.Ambient.single_circle
#print axioms AEC.Earring.Planar.Ambient.circle_inclusion
#print axioms AEC.Earring.Planar.Ambient.labels_unique
#print axioms AEC.Earring.Planar.Ambient.permutes
#print axioms AEC.Earring.Planar.Ambient.fixes_circles
#print axioms AEC.Earring.Planar.Ambient.fixes_origin
