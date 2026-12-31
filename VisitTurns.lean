import UniformFillings

/-! A maximal visit changes the lifted coordinate by at most one period. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Diagram
open Wild Traversal Bouquet Excursions unitInterval Set
attribute [local instance] Bouquet.onePos

def height (p : Loop) (i : ℕ) : C(I,ℝ) :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath
    ⟨fun t => (p t).val i,(coord i).continuous.comp p.continuous⟩ 0
    (by change (p 0).val i = _; rw [Path.source]; rfl)

theorem height_spec (p : Loop) (i : ℕ) (t : I) :
    (↑(height p i t) : Circle) = (p t).val i :=
  congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_lifts
    ⟨fun u => (p u).val i,(coord i).continuous.comp p.continuous⟩ 0
    (by change (p 0).val i = _; rw [Path.source]; rfl)) t

variable {p : Loop}
def delta (e : Visit p) : ℝ := height p e.i e.b - height p e.i e.a

theorem integral (e : Visit p) : (↑(delta e) : Circle) = 0 := by
  rw [delta,AddCircle.coe_sub,height_spec,height_spec,e.start,e.stop,sub_self]

theorem step_size (e : Visit p) : delta e = 0 ∨ delta e = 1 ∨ delta e = -1 := by
  let f := fun t => height p e.i t - height p e.i e.a
  have cont : Continuous f := (height p e.i).continuous.sub continuous_const
  have start : f e.a = 0 := sub_self _
  have stop : f e.b = delta e := rfl
  have skip (t : I) (ht : t ∈ Icc e.a e.b) (h : (↑(f t) : Circle) = 0) :
      f t = 0 ∨ f t = delta e := by
    rcases ht.1.eq_or_lt with a|a
    · rw [← a]; exact Or.inl start
    rcases ht.2.eq_or_lt with b|b
    · rw [b]; exact Or.inr stop
    unfold f at h
    rw [AddCircle.coe_sub,height_spec,height_spec,e.start] at h
    exact (e.active t ⟨a,b⟩ (sub_eq_zero.mp h)).elim
  have up : delta e ≤ 1 := by
    by_contra! h
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc e.lt.le cont.continuousOn
      (show (1:ℝ) ∈ Icc (f e.a) (f e.b) by rw [start,stop]; exact ⟨zero_le_one,h.le⟩)
    rcases skip t ht (by rw [he]; exact AddCircle.coe_period _) with k|k <;> linarith
  have low : -1 ≤ delta e := by
    by_contra! h
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' e.lt.le cont.continuousOn
      (show (-1:ℝ) ∈ Icc (f e.b) (f e.a) by rw [start,stop]; exact ⟨h.le,by norm_num⟩)
    rcases skip t ht (by rw [he,AddCircle.coe_neg,AddCircle.coe_period,neg_zero]) with k|k <;> linarith
  obtain ⟨n,he⟩ := (AddCircle.coe_eq_zero_iff 1).mp (integral e)
  rw [zsmul_eq_mul,mul_one] at he
  rw [← he] at up low ⊢
  norm_cast at up low ⊢
  omega

def live (e : Visit p) := delta e ≠ 0
def key (e : Visit p) := (e.i,decide (delta e = 1))

theorem signed (e : Visit p) (h : live e) :
    delta e = if (key e).2 then 1 else -1 := by
  rcases step_size e with z|a|b
  · exact (h z).elim
  · simp [key,a]
  · norm_num [key,b]

theorem change_of_lift (e : Visit p) :
    ((integer e.i (based e.loop)).toAdd : ℝ) = delta e := by
  let f : C(I,ℝ) := ⟨fun t => height p e.i (Icc.convexComb e.a e.b t),
    (height p e.i).continuous.comp (Icc.continuous_convexComb _ _)⟩
  have k := wind_lift e.loop e.i f (fun t => height_spec _ _ _)
  rw [wind_trace] at k
  simp only [f,ContinuousMap.coe_mk,Icc.convexComb_zero,Icc.convexComb_one] at k
  exact k

theorem letter_class (e : Visit p) (h : live e) :
    based e.loop = interpret (FreeGroup.mk [key e]) := by
  have val : integer e.i (based e.loop) = integer e.i (interpret (FreeGroup.mk [key e])) := by
    apply Multiplicative.toAdd.injective
    apply Int.cast_injective (α := ℝ)
    rw [change_of_lift,signed e h,exponent]
    change _ = ((exponentSum e.i (FreeGroup.mk [(e.i,(key e).2)])).toAdd : ℝ)
    cases (key e).2 <;> simp [FreeGroup.mk_eq_inv_of,FreeGroup.mk_eq_of,exponentSum,Wild.delta]
  rw [← e.fixed (Finset.mem_singleton_self e.i),circle_detects e.i val,restrict_list]
  simp [key,keep]

theorem zero_class (e : Visit p) (h : ¬ live e) : based e.loop = 1 := by
  have val : integer e.i (based e.loop) = integer e.i 1 := by
    apply Multiplicative.toAdd.injective
    apply Int.cast_injective (α := ℝ)
    rw [change_of_lift,show delta e = 0 from of_not_not h,map_one]; simp
  rw [← e.fixed (Finset.mem_singleton_self e.i),circle_detects e.i val,map_one]

end AEC.Earring.Diagram

#print axioms AEC.Earring.Diagram.height
#print axioms AEC.Earring.Diagram.height_spec
#print axioms AEC.Earring.Diagram.delta
#print axioms AEC.Earring.Diagram.integral
#print axioms AEC.Earring.Diagram.step_size
#print axioms AEC.Earring.Diagram.live
#print axioms AEC.Earring.Diagram.key
#print axioms AEC.Earring.Diagram.signed
#print axioms AEC.Earring.Diagram.change_of_lift
#print axioms AEC.Earring.Diagram.letter_class
#print axioms AEC.Earring.Diagram.zero_class
