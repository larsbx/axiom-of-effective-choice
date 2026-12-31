import BouquetCover

/-! A positive turn carries the sheet v to v times the corresponding
free generator. The middle chart covers the entire open time interval. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Bouquet
open Wild Traversal unitInterval Topology Filter
attribute [local instance] onePos

theorem turn_value (i : ℕ) (t : I) : ((t.val : ℝ) : Circle) = (turn i t).val i := by
  change _ = if i = i then AddCircle.zsmulLoop 1 0 1 t else 0
  simp only [AddCircle.zsmulLoop_apply, ↓reduceIte]
  simp

theorem turn_in_V {s : Alphabet} {i : ℕ} (hi : i ∈ s) {t : I} (h : t ≠ 0) (k : t ≠ 1) :
    turn i t ∈ V s := by
  refine ⟨i,hi,?_⟩
  rw [← turn_value]
  exact nonzero (t.property.1.lt_of_ne (fun e => h (Subtype.ext e.symm)))
    (t.property.2.lt_of_ne (fun e => k (Subtype.ext e)))

theorem origin_in_U (s : Alphabet) : origin ∈ U s := fun _ _ => half_ne.symm

def run (s : Alphabet) (i : ℕ) (v : Sheet) (t : I) : (cover s).TotalSpace :=
  if t = 0 then patch s false v (turn i t)
  else if t = 1 then patch s false (v * FreeGroup.of i) (turn i t)
  else patch s true v (turn i t)

theorem run_first (s : Alphabet) (i : ℕ) (v : Sheet) (t : I) (h : t.val < 1/2) :
    run s i v t = patch s false v (turn i t) := by
  unfold run
  split
  · rfl
  · rename_i ht
    rw [ite_eq_right (show t ≠ 1 from fun e => by subst t; norm_num at h),overlap]
    have ht' := t.property.1.lt_of_ne (fun e => ht (Subtype.ext e.symm))
    rw [tag_on ht' (by linarith) (turn_value i t),ite_eq_right h.not_gt,mul_one]

theorem run_last (s : Alphabet) (i : ℕ) (v : Sheet) (t : I) (h : 1/2 < t.val) :
    run s i v t = patch s false (v * FreeGroup.of i) (turn i t) := by
  unfold run
  rw [ite_eq_right (show t ≠ 0 from fun e => by subst t; norm_num at h)]
  split
  · rfl
  · rename_i ht
    have ht' := t.property.2.lt_of_ne (fun e => ht (Subtype.ext e))
    rw [overlap,tag_on (by linarith) ht' (turn_value i t),ite_eq_left h]

theorem continuous_run {s : Alphabet} {i : ℕ} (hi : i ∈ s) (v : Sheet) :
    Continuous (run s i v) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have step (j : Bool) (w : Sheet) (h : turn i t ∈ chart s j) :
      ContinuousAt (fun u => patch s j w (turn i u)) t :=
    (patch_cont w h).comp (turn i).continuous.continuousAt
  by_cases h : t = 0
  · subst t
    apply (step false v (by rw [Path.source]; exact origin_in_U s)).congr
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (gt_mem_nhds (show (0 : I).val < 1/2 by norm_num))] with u hu
    exact (run_first s i v u hu).symm
  by_cases k : t = 1
  · subst t
    apply (step false (v * FreeGroup.of i) (by rw [Path.target]; exact origin_in_U s)).congr
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (lt_mem_nhds (show 1/2 < (1 : I).val by norm_num))] with u hu
    exact (run_last s i v u hu).symm
  apply (step true v (turn_in_V hi h k)).congr
  filter_upwards [eventually_ne_nhds h,eventually_ne_nhds k] with u hu ku
  simp [run,hu,ku]

abbrev Above (s : Alphabet) := ↥((cover s).proj ⁻¹' {origin})

def point (s : Alphabet) (v : Sheet) : Above s := ⟨patch s false v origin,rfl⟩

theorem point_injective (s : Alphabet) : Function.Injective (point s) := by
  intro a b h
  have e := congrArg (fun z : Above s => ((cover s).localTriv false z.val).2) h
  have val (v : Sheet) : ((cover s).localTriv false (point s v).val).2 = v :=
    congrArg Prod.snd (((cover s).localTriv false).toOpenPartialHomeomorph.right_inv
      (((cover s).mem_localTriv_target false (origin,v)).mpr (origin_in_U s)))
  exact (val a).symm.trans (e.trans (val b))

def travel (s : Alphabet) (p : PiOne) : Above s → Above s := (covering s).monodromy p

theorem travel_mul (s : Alphabet) (p q : PiOne) (v : Above s) :
    travel s (p*q) v = travel s q (travel s p v) :=
  (covering s).monodromy_trans_apply p q v

theorem travel_one (s : Alphabet) (v : Above s) : travel s 1 v = v :=
  congrFun ((covering s).monodromy_refl (x := origin)) v

theorem travel_turn {s : Alphabet} {i : ℕ} (hi : i ∈ s) (v : Sheet) :
    travel s (based (turn i)) (point s v) = point s (v * FreeGroup.of i) := by
  let f : C(I,(cover s).TotalSpace) := ⟨run s i v,continuous_run hi v⟩
  have lift : (cover s).proj ∘ f = turn i := by
    funext t
    change (cover s).proj (run s i v t) = _
    unfold run
    split_ifs <;> rfl
  have start : f 0 = (point s v).val := by
    change run s i v 0 = _
    rw [run_first s i v 0 (by norm_num),Path.source]; rfl
  apply Subtype.ext
  refine ((covering s).monodromy_eq_apply_one (γ := turn i) (e := point s v)
    (Γ := f) lift start).trans ?_
  change run s i v 1 = _
  rw [run_last s i v 1 (by norm_num),Path.target]; rfl

end AEC.Earring.Bouquet

#print axioms AEC.Earring.Bouquet.turn_value
#print axioms AEC.Earring.Bouquet.turn_in_V
#print axioms AEC.Earring.Bouquet.origin_in_U
#print axioms AEC.Earring.Bouquet.run
#print axioms AEC.Earring.Bouquet.run_first
#print axioms AEC.Earring.Bouquet.run_last
#print axioms AEC.Earring.Bouquet.continuous_run
#print axioms AEC.Earring.Bouquet.Above
#print axioms AEC.Earring.Bouquet.point
#print axioms AEC.Earring.Bouquet.point_injective
#print axioms AEC.Earring.Bouquet.travel
#print axioms AEC.Earring.Bouquet.travel_mul
#print axioms AEC.Earring.Bouquet.travel_one
#print axioms AEC.Earring.Bouquet.travel_turn
