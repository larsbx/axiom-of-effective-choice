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
end



/-! Retain the time interval of every nonconstant signed turn during reduction. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Diagram
open Wild Traversal Bouquet Excursions unitInterval Set
open scoped Classical
variable {p : Loop}

def precedes (e f : Visit p) := e.b ≤ f.a

theorem apart (e f : Visit p) : precedes e f ∨ precedes f e ∨ e = f := by
  by_cases h : e.b ≤ f.a
  · exact Or.inl h
  by_cases k : f.b ≤ e.a
  · exact Or.inr (Or.inl k)
  have a : e.a = f.a := by
    rcases lt_trichotomy e.a f.a with l|l|l
    · exact (e.away f.start ⟨l,lt_of_not_ge h⟩).elim
    · exact l
    · exact (f.away e.start ⟨l,lt_of_not_ge k⟩).elim
  have b : e.b = f.b := by
    rcases lt_trichotomy e.b f.b with l|l|l
    · exact (f.away e.stop ⟨lt_of_not_ge h,l⟩).elim
    · exact l
    · exact (e.away f.stop ⟨lt_of_not_ge k,l⟩).elim
  obtain ⟨t,hl,hr⟩ := exists_between e.lt
  have i := unique_axis (e.active t ⟨hl,hr⟩) (f.active t (by rw [← a,← b]; exact ⟨hl,hr⟩))
  right; right
  cases e; cases f
  simp_all only

theorem same {e f : Visit p} {t : I} (h : t ∈ Ioo e.a e.b) (k : t ∈ Ioo f.a f.b) :
    e = f := by
  rcases apart e f with a|b|c
  · exact (h.2.not_ge (le_trans a k.1.le)).elim
  · exact (k.2.not_ge (le_trans b h.1.le)).elim
  exact c

def here (e : Visit p) := if live e then [e] else []

theorem here_mem (e f : Visit p) : f ∈ here e ↔ f = e ∧ live e := by
  by_cases h : live e <;> simp [here,h]

theorem read_here (e : Visit p) {s : Alphabet} (hi : e.i ∈ s) :
    retract s (based e.loop) = interpret (FreeGroup.mk ((here e).map key)) := by
  rw [e.fixed hi]
  by_cases h : live e
  · rw [here,ite_eq_left h]; exact letter_class e h
  rw [here,ite_eq_right h,zero_class e h]
  exact (map_one interpret).symm

theorem ordered_join (x y : List (Visit p)) (e : Visit p)
    (hx : x.Pairwise precedes) (hy : y.Pairwise precedes)
    (l : ∀ f ∈ x, precedes f e) (r : ∀ f ∈ y, precedes e f) :
    (x ++ here e ++ y).Pairwise precedes := by
  have he : (here e).Pairwise precedes := by unfold here; split <;> simp
  rw [List.pairwise_append,List.pairwise_append]
  refine ⟨⟨hx,he,?_⟩,hy,?_⟩
  · intro f hf g hg
    rw [((here_mem e g).mp hg).1]
    exact l f hf
  · intro f hf g hg
    rcases List.mem_append.mp hf with h|h
    · exact le_trans (l f h) (e.lt.le.trans (r g hg))
    rw [((here_mem e f).mp h).1]
    exact r g hg

end AEC.Earring.Diagram

#print axioms AEC.Earring.Diagram.precedes
#print axioms AEC.Earring.Diagram.apart
#print axioms AEC.Earring.Diagram.same
#print axioms AEC.Earring.Diagram.here
#print axioms AEC.Earring.Diagram.here_mem
#print axioms AEC.Earring.Diagram.read_here
#print axioms AEC.Earring.Diagram.ordered_join
end



/-! Read finite projections with the original visit intervals as labels. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Diagram
open Wild Traversal Bouquet Excursions unitInterval Set
open scoped Classical
variable {p : Loop}

structure Ordered (s : Alphabet) (F : Finset (Visit p)) (a b : I) (L : List (Visit p)) : Prop where
  sorted : L.Pairwise precedes
  mem : ∀ f, f ∈ L ↔ f ∈ F ∧ live f
  inside : ∀ f ∈ L, a ≤ f.a ∧ f.b ≤ b ∧ f.i ∈ s

theorem read_interval (p : Loop) (s : Alphabet) (F : Finset (Visit p)) {a b : I}
    (ha : p a = origin) (hb : p b = origin) (hab : a ≤ b) (cov : Covered s F a b)
    (inc : ∀ e ∈ F, a ≤ e.a ∧ e.b ≤ b ∧ e.i ∈ s) :
    ∃ L, Ordered s F a b L ∧
      retract s (based (slice p ha hb)) = interpret (FreeGroup.mk (L.map key)) := by
  induction F using Finset.strongInductionOn generalizing a b with
  | _ F ih =>
    by_cases ne : F.Nonempty
    · obtain ⟨e,he⟩ := ne
      obtain ⟨l,r,hi⟩ := inc e he
      have cl : Covered s (leftOf F e) a e.a := by
        intro u hu hn
        obtain ⟨f,hf,hj,hfu⟩ := cov u ⟨hu.1,(hu.2.trans e.lt.le).trans r⟩ hn
        have k : f.b ≤ e.a := le_of_not_gt fun g => f.away e.start ⟨hfu.1.trans_le hu.2,g⟩
        exact ⟨f,Finset.mem_filter.mpr ⟨hf,k⟩,hj,hfu⟩
      have cr : Covered s (rightOf F e) e.b b := by
        intro u hu hn
        obtain ⟨f,hf,hj,hfu⟩ := cov u ⟨(l.trans e.lt.le).trans hu.1,hu.2⟩ hn
        have k : e.b ≤ f.a := le_of_not_gt fun g => f.away e.stop ⟨g,hu.1.trans_lt hfu.2⟩
        exact ⟨f,Finset.mem_filter.mpr ⟨hf,k⟩,hj,hfu⟩
      obtain ⟨x,hx,bx⟩ := ih _ (before F he) ha e.start l cl (by
        intro f hf
        obtain ⟨m,k⟩ := Finset.mem_filter.mp hf
        exact ⟨(inc f m).1,k,(inc f m).2.2⟩)
      obtain ⟨y,hy,by'⟩ := ih _ (after F he) e.stop hb r cr (by
        intro f hf
        obtain ⟨m,k⟩ := Finset.mem_filter.mp hf
        exact ⟨k,(inc f m).2⟩)
      have mem (f : Visit p) : f ∈ x ++ here e ++ y ↔ f ∈ F ∧ live f := by
        simp only [List.mem_append,here_mem,hx.mem,hy.mem,leftOf,rightOf,Finset.mem_filter]
        constructor
        · rintro ((⟨⟨m,_⟩,k⟩|⟨rfl,k⟩)|⟨⟨m,_⟩,k⟩)
          · exact ⟨m,k⟩
          · exact ⟨he,k⟩
          · exact ⟨m,k⟩
        · rintro ⟨m,k⟩
          rcases apart f e with a'|b'|rfl
          · exact Or.inl (Or.inl ⟨⟨m,a'⟩,k⟩)
          · exact Or.inr ⟨⟨m,b'⟩,k⟩
          · exact Or.inl (Or.inr ⟨rfl,k⟩)
      refine ⟨x ++ here e ++ y,⟨ordered_join x y e hx.sorted hy.sorted
        (fun f hf => (hx.inside f hf).2.1) (fun f hf => (hy.inside f hf).1),
        mem,fun f hf => inc f ((mem f).mp hf).1⟩,?_⟩
      rw [splice p ha e.stop hb,splice p ha e.start e.stop,map_mul,map_mul,bx,by']
      have eq : FreeGroup.mk ((x ++ here e ++ y).map key) =
          FreeGroup.mk (x.map key) * FreeGroup.mk ((here e).map key) * FreeGroup.mk (y.map key) := by
        rw [List.map_append,List.map_append]; rfl
      rw [eq,map_mul,map_mul,← read_here e hi]; rfl
    · have hh : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp ne
      refine ⟨[],⟨by simp,by simp [hh],by simp⟩,?_⟩
      change _ = interpret 1
      rw [map_one]
      apply Excursions.quiet
      intro t
      obtain ⟨u,hu,he⟩ := in_slice p ha hb hab t
      rw [← he]
      by_contra hn
      obtain ⟨f,hf,_⟩ := cov u hu hn
      exact ne ⟨f,hf⟩

theorem read_null (p : Loop) (h : readLoop (based p) = 1) (s : Alphabet) :
    ∃ L, Ordered s (pool p s) 0 1 L ∧ FreeGroup.Red (L.map key) [] := by
  obtain ⟨L,hl,eq⟩ := read_interval p s _ p.source p.target zero_le_one (pool_covers p s) (by
    intro e he
    obtain ⟨i,hi,k⟩ := Finset.mem_biUnion.mp he
    exact ⟨unitInterval.nonneg _,unitInterval.le_one _,((finite_visits p i).choose_spec.1 e k).symm ▸ hi⟩)
  rw [whole,(invisible _).mp h s] at eq
  have red : FreeGroup.mk (L.map key) = FreeGroup.mk [] :=
    Bouquet.free (eq.symm.trans (map_one interpret).symm)
  obtain ⟨u,hu,h0⟩ := FreeGroup.Red.exact.mp red
  rw [FreeGroup.Red.nil_iff.mp h0] at hu
  exact ⟨L,hl,hu⟩

end AEC.Earring.Diagram

#print axioms AEC.Earring.Diagram.Ordered
#print axioms AEC.Earring.Diagram.read_interval
#print axioms AEC.Earring.Diagram.read_null
end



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
end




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
end



/-! The survivor in a reduction to one letter divides the original list
into two independently null pieces. This locates a noncrossing mate. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Diagram
open Wild Traversal Excursions FreeGroup

theorem survivor {l : Letters} {c : ℕ × Bool} (h : Red l [c]) :
    ∃ a b : Letters, l = a ++ c :: b ∧ Red a [] ∧ Red b [] := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],[],rfl,.refl,.refl⟩
  | head h _ ih =>
    obtain ⟨a,b,e,ha,hb⟩ := ih
    cases h with
    | @not u v i d =>
      rcases List.append_eq_append_iff.mp e with ⟨m,rfl,rfl⟩ | ⟨m,rfl,he⟩
      · refine ⟨u ++ (i,d) :: (i,!d) :: m,b,by simp,?_,hb⟩
        exact Relation.ReflTransGen.head Red.Step.not ha
      · cases m with
        | nil =>
          simp only [List.append_nil,List.nil_append] at *
          subst v
          refine ⟨a ++ [(i,d),(i,!d)],b,by simp,?_,hb⟩
          exact Relation.ReflTransGen.head (show Red.Step _ (a ++ []) from Red.Step.not)
            (by rw [List.append_nil]; exact ha)
        | cons z zs =>
          simp only [List.cons_append,List.cons.injEq] at he
          obtain ⟨rfl,rfl⟩ := he
          refine ⟨a,zs ++ (i,d) :: (i,!d) :: v,by simp,ha,?_⟩
          exact Relation.ReflTransGen.head Red.Step.not hb

variable {p : Loop}
theorem mate {e : Visit p} {l : List (Visit p)} (h : Red ((e::l).map key) []) :
    ∃ (x : List (Visit p)) (f : Visit p) (y : List (Visit p)), l = x ++ f :: y ∧
      key f = ((key e).1,!(key e).2) ∧ Red (x.map key) [] ∧ Red (y.map key) [] := by
  have k : Red (l.map key) [((key e).1,!(key e).2)] :=
    Red.cons_nil_iff_singleton.mp h
  obtain ⟨a,b,eq,ha,hb⟩ := survivor k
  obtain ⟨x,t,rfl,hx,ht⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨f,y,rfl,hf,hy⟩ := List.map_eq_cons_iff.mp ht
  exact ⟨x,f,y,rfl,hf,hx.symm ▸ ha,hy.symm ▸ hb⟩

end AEC.Earring.Diagram

#print axioms AEC.Earring.Diagram.survivor
#print axioms AEC.Earring.Diagram.mate
end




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
end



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
end





/-! A finite diagram is a set of pairs of visits. The pairing condition
ensures distinct bands have disjoint nonzero loci. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Diagram
open Wild Traversal Excursions Fillings unitInterval
open scoped Classical
variable {p : Loop}

abbrev Tile (p : Loop) := Visit p × Visit p

def Color (w : Tile p) (z : Square) (i : ℕ) : Circle :=
  if w.1.i = i then paint w.1 w.2 z else 0

def draw (T : Finset (Tile p)) (z : Square) (i : ℕ) := ∑ w ∈ T, Color w z i

def beat (e : Visit p) (t : I) (i : ℕ) : Circle :=
  if e.i = i then pulse e t else 0

def score (L : List (Visit p)) (t : I) (i : ℕ) := (L.map fun e => beat e t i).sum

theorem draw_cont (T : Finset (Tile p)) (i : ℕ) : Continuous (fun z => draw T z i) := by
  apply continuous_finsetSum
  intro w _
  by_cases h : w.1.i = i
  · simp only [Color,ite_eq_left h]; exact paint_cont _ _
  simp only [Color,ite_eq_right h]; exact continuous_const

structure Paired (L : List (Visit p)) (T : Finset (Tile p)) : Prop where
  ends : ∀ w ∈ T, w.1 ∈ L ∧ w.2 ∈ L ∧ w.1.i = w.2.i ∧ precedes w.1 w.2
  exclusive : ∀ z : Square, ∀ w ∈ T, ∀ v ∈ T, paint w.1 w.2 z ≠ 0 → paint v.1 v.2 z ≠ 0 → w = v
  base : ∀ t i, draw T (0,t) i = score L t i

theorem color_base {e f : Visit p} (ef : precedes e f) (a : live e) (b : live f)
    (k : key f = ((key e).1,!(key e).2)) (t : I) (i : ℕ) :
    Color (e,f) (0,t) i = beat e t i + beat f t i := by
  have eq : f.i = e.i := congrArg Prod.fst k
  have inv : delta f = -delta e := by
    rw [signed f b,signed e a,k]
    cases (key e).2 <;> simp
  simp only [Color,beat,eq,paint_base ef inv]
  split <;> simp

theorem crossing {x y : List (Visit p)} {e f : Visit p}
    (h : (e :: (x ++ f :: y)).Pairwise precedes) :
    precedes e f ∧ (∀ g ∈ x, precedes e g ∧ precedes g f) ∧
      (∀ g ∈ y, precedes f g) ∧ x.Pairwise precedes ∧ y.Pairwise precedes := by
  rw [List.pairwise_cons,List.pairwise_append,List.pairwise_cons] at h
  exact ⟨h.1 f (by simp),fun g hg => ⟨h.1 g (by simp [hg]),h.2.2.2 g hg f (by simp)⟩,
    h.2.2.1.1,h.2.1,h.2.2.1.2⟩

theorem separate_inside {x : List (Visit p)} {e f : Visit p}
    (hx : ∀ g ∈ x, precedes e g ∧ precedes g f)
    {T : Finset (Tile p)} (h : Paired x T) {w : Tile p} (hw : w ∈ T)
    {z : Square} (hn : paint w.1 w.2 z ≠ 0) : under e.b f.a z := by
  obtain ⟨l,r,_,k⟩ := h.ends w hw
  exact under_mono (hx _ l).1 (hx _ r).2 (paint_support k z hn).1

theorem separate_right {y : List (Visit p)} {f : Visit p}
    (hy : ∀ g ∈ y, precedes f g)
    {T : Finset (Tile p)} (h : Paired y T) {w : Tile p} (hw : w ∈ T)
    {z : Square} (hn : paint w.1 w.2 z ≠ 0) : f.b < z.2 := by
  obtain ⟨l,_,_,k⟩ := h.ends w hw
  exact lt_of_le_of_lt (hy _ l) (paint_support k z hn).1.1

end AEC.Earring.Diagram

#print axioms AEC.Earring.Diagram.Tile
#print axioms AEC.Earring.Diagram.Color
#print axioms AEC.Earring.Diagram.draw
#print axioms AEC.Earring.Diagram.beat
#print axioms AEC.Earring.Diagram.score
#print axioms AEC.Earring.Diagram.draw_cont
#print axioms AEC.Earring.Diagram.Paired
#print axioms AEC.Earring.Diagram.color_base
#print axioms AEC.Earring.Diagram.crossing
#print axioms AEC.Earring.Diagram.separate_inside
#print axioms AEC.Earring.Diagram.separate_right
end



/-! Bracket a null subword with a cancelling pair, and recurse on the suffix. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Diagram
open Wild Traversal Excursions Fillings unitInterval
open scoped Classical
variable {p : Loop}

theorem bracket {x y : List (Visit p)} {e f : Visit p}
    (h : (e :: (x ++ f :: y)).Pairwise precedes)
    (he : live e) (hf : live f) (k : key f = ((key e).1,!(key e).2))
    {T U : Finset (Tile p)} (a : Paired x T) (b : Paired y U) :
    Paired (e :: (x ++ f :: y)) (insert (e,f) (T ∪ U)) := by
  obtain ⟨ef,hx,hy,_⟩ := crossing h
  have dis : Disjoint T U := Finset.disjoint_left.mpr (by
    intro w ht hu
    have l : w.1.b ≤ f.a := (hx _ (a.ends _ ht).1).2
    have r : f.b ≤ w.1.a := hy _ (b.ends _ hu).1
    exact w.1.lt.not_ge ((l.trans f.lt.le).trans r))
  have fresh : (e,f) ∉ T ∪ U := by
    intro m
    rcases Finset.mem_union.mp m with t|u
    · exact e.lt.not_ge (hx _ (a.ends _ t).1).1
    · exact f.lt.not_ge (hy _ (b.ends _ u).2.1)
  constructor
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl|m
    · exact ⟨by simp,by simp,(congrArg Prod.fst k).symm,ef⟩
    rcases Finset.mem_union.mp m with t|u
    · obtain ⟨l,r,g⟩ := a.ends w t
      exact ⟨by simp [l],by simp [r],g⟩
    · obtain ⟨l,r,g⟩ := b.ends w u
      exact ⟨by simp [l],by simp [r],g⟩
  · intro z w hw v hv nw nv
    have inside := fun w hw => @separate_inside _ _ _ _ hx T a w hw z
    have right := fun w hw => @separate_right _ _ _ hy U b w hw z
    have outer (o : paint e f z ≠ 0) := paint_support ef z o
    simp only [Finset.mem_insert,Finset.mem_union] at hw hv
    rcases hw with rfl|tw|uw <;> rcases hv with rfl|tv|uv
    · rfl
    · exact ((outer nw).2 (inside v tv nv)).elim
    · exact ((outer nw).1.2.1.not_ge (right v uv nv).le).elim
    · exact ((outer nv).2 (inside w tw nw)).elim
    · exact a.exclusive z w tw v tv nw nv
    · exact ((inside w tw nw).2.1.not_ge (f.lt.trans (right v uv nv)).le).elim
    · exact ((outer nv).1.2.1.not_ge (right w uw nw).le).elim
    · exact ((inside v tv nv).2.1.not_ge (f.lt.trans (right w uw nw)).le).elim
    · exact b.exclusive z w uw v uv nw nv
  · intro t i
    rw [draw,Finset.sum_insert fresh,Finset.sum_union dis,color_base ef he hf k]
    change _ + (draw T (0,t) i + draw U (0,t) i) = _
    rw [a.base,b.base]
    simp only [score,List.map_cons,List.map_append,List.sum_cons,List.sum_append]
    abel

theorem pairing (L : List (Visit p)) (hl : ∀ e ∈ L, live e)
    (ho : L.Pairwise precedes) (hr : FreeGroup.Red (L.map key) []) :
    ∃ T, Paired L T := by
  suffices aux : ∀ n : ℕ, ∀ M : List (Visit p), M.length ≤ n →
      (∀ e ∈ M, live e) → M.Pairwise precedes → FreeGroup.Red (M.map key) [] →
      ∃ T, Paired M T from aux _ L le_rfl hl ho hr
  intro n
  induction n with
  | zero =>
    intro M hm _ _ _
    have eq : M = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hm)
    subst M
    exact ⟨∅,by constructor <;> simp [score,draw]⟩
  | succ n ih =>
    intro M hm liveM order red
    cases M with
    | nil => exact ⟨∅,by constructor <;> simp [score,draw]⟩
    | cons e l =>
      obtain ⟨x,f,y,rfl,hk,h1,h2⟩ := mate red
      simp only [List.length_cons,List.length_append] at hm
      obtain ⟨_,_,_,ox,oy⟩ := crossing order
      obtain ⟨t,ht⟩ := ih x (by omega) (fun w hw => liveM w (by simp [hw])) ox h1
      obtain ⟨u,hu⟩ := ih y (by omega) (fun w hw => liveM w (by simp [hw])) oy h2
      exact ⟨_,bracket order (liveM e (by simp)) (liveM f (by simp)) hk ht hu⟩

end AEC.Earring.Diagram

#print axioms AEC.Earring.Diagram.bracket
#print axioms AEC.Earring.Diagram.pairing
end




/-! Fixing a coordinate leaves only a subset of the square of its finite
set of marked visits as possible bands. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Diagram
open Wild Traversal Excursions Fillings unitInterval
open scoped Classical
variable {p : Loop}

theorem visit_in_pool (s : Alphabet) (e : Visit p) :
    e ∈ pool p s ↔ e.i ∈ s ∧ e ∈ visits p e.i := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp h
    have g := visit_index he
    rw [g]
    exact ⟨hi,he⟩
  · rintro ⟨h,k⟩
    exact Finset.mem_biUnion.mpr ⟨_,h,k⟩

theorem score_eq {s : Alphabet} {L : List (Visit p)} (h : Ordered s (pool p s) 0 1 L)
    (t : I) (i : ℕ) :
    score L t i = if i ∈ s then (straight p t).val i else 0 := by
  have nd : L.Nodup := h.sorted.imp (by
    intro e f k eq
    subst f; exact e.lt.not_ge k)
  unfold score
  rw [← List.sum_toFinset _ nd]
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi,straight_coord]
    have eq : (L.toFinset.filter (fun e => e.i = i)) =
        (visits p i).filter (fun e => live e) := by
      ext e
      simp only [Finset.mem_filter,List.mem_toFinset,h.mem,visit_in_pool]
      constructor
      · rintro ⟨⟨⟨_,k⟩,l⟩,rfl⟩; exact ⟨k,l⟩
      · rintro ⟨m,l⟩
        have g := visit_index m
        exact ⟨⟨by rw [g]; exact ⟨hi,m⟩,l⟩,g⟩
    unfold beat
    rw [← Finset.sum_filter,eq]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun e he hn =>
      of_not_not fun k => hn (Finset.mem_filter.mpr ⟨he,(pulse_active e k).2⟩)
  rw [ite_eq_right hi]
  apply Finset.sum_eq_zero
  intro e he
  have ne : e.i ≠ i := fun g => hi (g ▸ (h.inside e (List.mem_toFinset.mp he)).2.2)
  exact ite_eq_right ne

theorem drawn_space {L : List (Visit p)} {T : Finset (Tile p)} (a : Paired L T) (z : Square) :
    ∃ i, ∀ j, j ≠ i → draw T z j = 0 := by
  by_cases h : ∃ w ∈ T, paint w.1 w.2 z ≠ 0
  · obtain ⟨w,hw,hn⟩ := h
    refine ⟨w.1.i,fun j hj => Finset.sum_eq_zero ?_⟩
    intro v hv
    unfold Color
    split
    · rename_i eq
      exact of_not_not fun k => hj (eq.symm.trans (congrArg (fun x : Tile p => x.1.i)
        (a.exclusive z v hv w hw k hn)))
    · rfl
  push Not at h
  refine ⟨0,fun j _ => Finset.sum_eq_zero ?_⟩
  intro v hv
  simp [Color,h v hv]

theorem drawn_boundary {L : List (Visit p)} {T : Finset (Tile p)} (a : Paired L T)
    (z : Square) (b : z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1) (i : ℕ) : draw T z i = 0 := by
  apply Finset.sum_eq_zero
  intro w hw
  have e : paint w.1 w.2 z = 0 := by
    by_contra hn
    obtain ⟨h1,h2,h3⟩ := under_edges (paint_support (a.ends w hw).2.2.2 z hn).1
    exact b.elim h1 (fun h => h.elim h2 h3)
  simp [Color,e]

def onAxis (T : Finset (Tile p)) (i : ℕ) := T.filter (fun w => w.1.i = i)

theorem restrict_draw (T : Finset (Tile p)) (z : Square) (i : ℕ) :
    draw T z i = draw (onAxis T i) z i := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro w hw hn
  exact ite_eq_right (fun k => hn (Finset.mem_filter.mpr ⟨hw,k⟩))

theorem possible {s : Alphabet} {L : List (Visit p)} (h : Ordered s (pool p s) 0 1 L)
    {T : Finset (Tile p)} (a : Paired L T) (i : ℕ) :
    onAxis T i ⊆ (visits p i) ×ˢ (visits p i) := by
  intro w hw
  obtain ⟨m,k⟩ := Finset.mem_filter.mp hw
  obtain ⟨l,r,g,_⟩ := a.ends w m
  have pick (e : Visit p) (he : e ∈ L) : e ∈ visits p e.i :=
    ((visit_in_pool s e).mp ((h.mem e).mp he).1).2
  exact Finset.mem_product.mpr ⟨k ▸ pick _ l,(g.symm.trans k) ▸ pick _ r⟩

end AEC.Earring.Diagram

#print axioms AEC.Earring.Diagram.visit_in_pool
#print axioms AEC.Earring.Diagram.score_eq
#print axioms AEC.Earring.Diagram.drawn_space
#print axioms AEC.Earring.Diagram.drawn_boundary
#print axioms AEC.Earring.Diagram.onAxis
#print axioms AEC.Earring.Diagram.restrict_draw
#print axioms AEC.Earring.Diagram.possible
end



/-! A fixed coordinate sees a finite family of continuous maps even as the
alphabet grows. Compactness applies before any choice of a global filling. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Diagram
open Wild Traversal Excursions Fillings unitInterval
open scoped Classical
attribute [local instance] Fillings.circleUniform
variable {p : Loop}

def disk {L : List (Visit p)} {T : Finset (Tile p)} (a : Paired L T) : Disk :=
  ⟨fun z => ⟨draw T z,drawn_space a z⟩,by
    apply Continuous.subtype_mk
    exact continuous_pi (draw_cont T)⟩

theorem fills {n : ℕ} {L : List (Visit p)} {T : Finset (Tile p)}
    (h : Ordered (Finset.range n) (pool p (Finset.range n)) 0 1 L)
    (a : Paired L T) : Fills (straight p) n (disk a) := by
  constructor
  · intro t
    apply Subtype.ext; funext i
    change draw T (0,t) i = (Fillings.front n (straight p t)).val i
    simp only [a.base,score_eq h,front_apply,Finset.mem_range]
  · intro t
    apply Subtype.ext; funext i
    exact drawn_boundary a (1,t) (.inl rfl) i
  · intro u
    apply Subtype.ext; funext i
    exact drawn_boundary a (u,0) (.inr (.inl rfl)) i
  · intro u
    apply Subtype.ext; funext i
    exact drawn_boundary a (u,1) (.inr (.inr rfl)) i
  · intro z
    apply Subtype.ext; funext i
    rw [front_apply]
    by_cases k : i < n
    · exact ite_eq_left k
    rw [ite_eq_right k]
    symm
    change draw T z i = 0
    apply Finset.sum_eq_zero
    intro w hw
    have lt := Finset.mem_range.mp (h.inside w.1 (a.ends w hw).1).2.2
    exact ite_eq_right (fun (e : w.1.i = i) => k (e ▸ lt))

theorem control {L : ℕ → List (Visit p)} {T : ℕ → Finset (Tile p)}
    (h : ∀ n, Ordered (Finset.range n) (pool p (Finset.range n)) 0 1 (L n))
    (a : ∀ n, Paired (L n) (T n)) : Controlled (fun n => disk (a n)) := by
  intro i
  let M := ((visits p i) ×ˢ (visits p i)).powerset
  let f : (↥M) → Square → Circle := fun t z => draw t.val z i
  have hf : Equicontinuous f := equicontinuous_finite.mpr fun t => draw_cont _ _
  let u : ℕ → ↥M := fun n =>
    ⟨onAxis (T n) i,Finset.mem_powerset.mpr (possible (h n) (a n) i)⟩
  have eq : (fun (n : ℕ) z => (disk (a n) z).val i) = f ∘ u :=
    funext fun n => funext fun z => restrict_draw (T n) z i
  rw [eq]
  exact hf.comp u

theorem straight_controlled (p : Loop) (h : readLoop (based p) = 1) :
    ∃ D : ℕ → Disk, (∀ n, Fills (straight p) n (D n)) ∧ Controlled D := by
  choose L hl hr using fun n => read_null p h (Finset.range n)
  choose T ht using fun n =>
    pairing (L n) (fun e he => (((hl n).mem e).mp he).2) (hl n).sorted (hr n)
  exact ⟨fun n => disk (ht n),fun n => fills (hl n) (ht n),control hl ht⟩

theorem null_of_invisible (p : Loop) (h : readLoop (based p) = 1) : based p = 1 := by
  obtain ⟨D,hd,hc⟩ := straight_controlled p h
  exact (same_class p).trans (assemble hd hc)

theorem controlled_original (p : Loop) (h : readLoop (based p) = 1) :
    ∃ D : ℕ → Disk, (∀ n, Fills p n (D n)) ∧ Controlled D :=
  (controlled_iff p).mp (null_of_invisible p h)

theorem separates : Separates := Fillings.separation_iff.mpr controlled_original

end AEC.Earring.Diagram

#print axioms AEC.Earring.Diagram.disk
#print axioms AEC.Earring.Diagram.fills
#print axioms AEC.Earring.Diagram.control
#print axioms AEC.Earring.Diagram.straight_controlled
#print axioms AEC.Earring.Diagram.null_of_invisible
#print axioms AEC.Earring.Diagram.controlled_original
#print axioms AEC.Earring.Diagram.separates
end



/-! The actual based loop and integral singular cycle readings are isomorphisms. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring
open Wild Traversal Singular

theorem presented : Presented := presentation.mpr Diagram.separates

theorem readLoop_injective : Function.Injective readLoop := by
  intro p q h
  apply div_eq_one.mp
  apply Diagram.separates
  apply (invisible _).mp
  rw [map_div]
  exact div_eq_one.mpr h

theorem finite_determines (p q : PiOne) :
    p = q ↔ ∀ s, retract s p = retract s q := by
  constructor
  · rintro rfl s; rfl
  intro h
  apply div_eq_one.mp
  apply Diagram.separates (p / q)
  intro s
  rw [map_div]
  exact div_eq_one.mpr (h s)

theorem readLoop_bijective : Function.Bijective readLoop :=
  ⟨readLoop_injective,readLoop_onto⟩

def fundamentalEquiv : PiOne ≃* loops := MulEquiv.ofBijective readLoop readLoop_bijective

theorem fundamental_natural (g : Perm) (p : PiOne) :
    fundamentalEquiv (rename g p) = relabel g (fundamentalEquiv p) :=
  toWords_natural Bouquet.free coverage g p

theorem fundamental_realization (w : Word) :
    fundamentalEquiv (based (path w)) = wordLoop w := read_realization w

theorem realized_eq_iff (v w : Word) :
    based (path v) = based (path w) ↔ wordLoop v = wordLoop w := by
  rw [← read_realization v,← read_realization w,readLoop_injective.eq_iff]

theorem homology_separates : HomologySeparation := separation_implies Diagram.separates

theorem readCycle_injective : Function.Injective readCycle := injective_iff.mpr homology_separates

theorem readCycle_bijective : Function.Bijective readCycle :=
  ⟨readCycle_injective,readCycle_onto⟩

def integralEquiv : Integral ≃+ H := singularEquiv homology_separates

theorem integral_spec (x : Integral) :
    sigma (integralEquiv x) = winds x ∧
    ∀ g : Perm, integralEquiv (g • x) = push g (integralEquiv x) :=
  singularEquiv_spec homology_separates x

theorem integral_loop (p : PiOne) :
    integralEquiv (hurewicz (Additive.ofMul (Group.Abelianization.of p))) =
    Additive.ofMul (Group.Abelianization.of (fundamentalEquiv p)) := readCycle_loop p

theorem winding_kernel_equiv : Nonempty (winds.ker ≃+ sigma.ker) :=
  comparison_iff.mp ⟨integralEquiv,fun x => (integral_spec x).1⟩

end AEC.Earring

#print axioms AEC.Earring.presented
#print axioms AEC.Earring.readLoop_injective
#print axioms AEC.Earring.finite_determines
#print axioms AEC.Earring.readLoop_bijective
#print axioms AEC.Earring.fundamentalEquiv
#print axioms AEC.Earring.fundamental_natural
#print axioms AEC.Earring.fundamental_realization
#print axioms AEC.Earring.realized_eq_iff
#print axioms AEC.Earring.homology_separates
#print axioms AEC.Earring.readCycle_injective
#print axioms AEC.Earring.readCycle_bijective
#print axioms AEC.Earring.integralEquiv
#print axioms AEC.Earring.integral_spec
#print axioms AEC.Earring.integral_loop
#print axioms AEC.Earring.winding_kernel_equiv
end

