import ProjectionBounds

/-! For any finite alphabet, construct a discrete covering of the shrinking
wedge. A chart at the origin avoids the marked half-turns. A second chart
covers the punctured marked circles. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Bouquet
open Wild Set Filter Topology
open scoped Classical
abbrev Sheet := FreeGroup ℕ
scoped instance sheetTopology : TopologicalSpace Sheet := ⊥
scoped instance sheetDiscrete : DiscreteTopology Sheet := ⟨rfl⟩
local instance onePos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def half : Circle := ((1/2 : ℝ) : Circle)

theorem arc_inj {t u : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (e : (t : Circle) = (u : Circle)) : t = u :=
  AddCircle.injOn_coe_Ico 1 0 ⟨ht,by simpa⟩ ⟨hu,by simpa⟩ e

theorem nonzero {t : ℝ} (ht : 0 < t) (ht' : t < 1) : (t : Circle) ≠ 0 :=
  fun e => ht.ne' (arc_inj ht.le ht' le_rfl zero_lt_one e)

theorem half_ne : half ≠ 0 := nonzero (by norm_num) (by norm_num)

def U (s : Alphabet) : Set Space := {x | ∀ i ∈ s, x.val i ≠ half}
def V (s : Alphabet) : Set Space := {x | ∃ i ∈ s, x.val i ≠ 0}

theorem open_U (s : Alphabet) : IsOpen (U s) := by
  have e : U s = ⋂ i : s, {x | x.val i.val ≠ half} := by ext; simp [U]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (coord i.val).continuous continuous_const

theorem open_V (s : Alphabet) : IsOpen (V s) := by
  have e : V s = ⋃ i : s, {x | x.val i.val ≠ 0} := by ext; simp [V]
  rw [e]
  exact isOpen_iUnion fun i => isOpen_ne_fun (coord i.val).continuous continuous_const

theorem outside {s : Alphabet} {x : Space} (h : x ∉ U s) : x ∈ V s := by
  simp [U] at h
  obtain ⟨i,hi,e⟩ := h
  exact ⟨i,hi,e.symm ▸ half_ne⟩

theorem unique_axis {x : Space} {i j : ℕ} (hi : x.val i ≠ 0) (hj : x.val j ≠ 0) : i = j := by
  obtain ⟨k,hk⟩ := x.property
  exact (of_not_not fun h => hi (hk i h)).trans (of_not_not fun h => hj (hk j h)).symm

def Late (x : Space) (i : ℕ) := ∃ t : ℝ, 1/2 < t ∧ t < 1 ∧ (t : Circle) = x.val i

def tag (x : Space) : Sheet :=
  if h : ∃ i, Late x i then FreeGroup.of h.choose else 1

theorem late_nonzero {x : Space} {i : ℕ} (h : Late x i) : x.val i ≠ 0 := by
  obtain ⟨t,ht,hu,e⟩ := h
  rw [← e]
  exact nonzero (by linarith) hu

theorem tag_on {x : Space} {i : ℕ} {t : ℝ} (ht : 0 < t) (hu : t < 1)
    (e : (t : Circle) = x.val i) :
    tag x = if 1/2 < t then FreeGroup.of i else 1 := by
  unfold tag
  split
  · rename_i h
    have hi := unique_axis (late_nonzero h.choose_spec) (show x.val i ≠ 0 by rw [← e]; exact nonzero ht hu)
    obtain ⟨u,hl,hr,he⟩ := h.choose_spec
    rw [hi] at he ⊢
    have eq := arc_inj ht.le hu (by linarith) hr (e.trans he.symm)
    rw [eq,ite_eq_left hl]
  · rename_i h
    exact (ite_eq_right (show ¬ (1:ℝ)/2 < t from fun a => h ⟨i,t,a,hu,e⟩)).symm

theorem tag_local {s : Alphabet} {x : Space} (hx : x ∈ U s ∩ V s) :
    ∀ᶠ y in 𝓝 x, tag y = tag x := by
  obtain ⟨i,hi,hne⟩ := hx.2
  let t := AddCircle.equivIco 1 0 (x.val i)
  have e : (t.val : Circle) = x.val i := AddCircle.coe_equivIco
  have lo : 0 < t.val := t.property.1.lt_of_ne (fun h => hne (by rw [← e,← h]; rfl))
  have up : t.val < 1 := by simpa using t.property.2
  have ne : t.val ≠ 1/2 := fun h => hx.1 i hi (by rw [← e,h]; rfl)
  have near (a b : ℝ) (ha : a < t.val) (hb : t.val < b) :
      ∀ᶠ y in 𝓝 x, ∃ u : ℝ, u ∈ Ioo a b ∧ (u : Circle) = y.val i :=
    ((QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1:ℝ)) _
      (isOpen_Ioo (a := a) (b := b))).preimage (coord i).continuous).mem_nhds ⟨t.val,⟨ha,hb⟩,e⟩
  rcases ne.lt_or_gt with h|h
  · filter_upwards [near 0 (1/2) lo h] with y hy
    obtain ⟨u,⟨a,b⟩,hu⟩ := hy
    rw [tag_on a (by linarith) hu,tag_on lo up e,ite_eq_right b.not_gt,ite_eq_right h.not_gt]
  · filter_upwards [near (1/2) 1 h up] with y hy
    obtain ⟨u,⟨a,b⟩,hu⟩ := hy
    rw [tag_on (by linarith) b hu,tag_on lo up e,ite_eq_left a,ite_eq_left h]

def chart (s : Alphabet) (i : Bool) := if i then V s else U s
def change (i j : Bool) (a v : Sheet) : Sheet :=
  if i = j then v else if i then v * a else v * a⁻¹

theorem continuous_change (s : Alphabet) (i j : Bool) :
    ContinuousOn (fun p : Space × Sheet => change i j (tag p.1) p.2)
      ((chart s i ∩ chart s j) ×ˢ univ) := by
  by_cases h : i = j
  · simp only [change,ite_eq_left h]
    exact continuous_snd.continuousOn
  intro p hp
  have hx : p.1 ∈ U s ∩ V s := by
    have k := hp.1
    cases i <;> cases j <;> simp_all [chart,Set.inter_comm]
  have ht : ∀ᶠ q : Space × Sheet in 𝓝 p, tag q.1 = tag p.1 :=
    continuous_fst.continuousAt.eventually (tag_local hx)
  have hv : ∀ᶠ q : Space × Sheet in 𝓝 p, q.2 = p.2 :=
    continuous_snd.continuousAt.eventually (show ∀ᶠ y in 𝓝 p.2, y = p.2 by rw [nhds_discrete]; simp)
  apply ContinuousAt.continuousWithinAt
  apply (continuousAt_const (y := change i j (tag p.1) p.2)).congr
  filter_upwards [ht,hv] with q a b
  exact congrArg₂ (change i j) a.symm b.symm

def cover (s : Alphabet) : FiberBundleCore Bool Space Sheet where
  baseSet := chart s
  isOpen_baseSet i := by cases i; exact open_U s; exact open_V s
  indexAt x := if x ∈ U s then false else true
  mem_baseSet_at x := by split; exact ‹_›; exact outside ‹_›
  coordChange i j x := change i j (tag x)
  coordChange_self := by intros; simp [change]
  continuousOn_coordChange := continuous_change s
  coordChange_comp := by
    intro i j k x hx v
    cases i <;> cases j <;> cases k <;> simp [change]

theorem covering (s : Alphabet) : IsCoveringMap (cover s).proj :=
  FiberBundle.isCoveringMap (F := Sheet) (E := (cover s).Fiber)

def patch (s : Alphabet) (i : Bool) (v : Sheet) (x : Space) : (cover s).TotalSpace :=
  ((cover s).localTriv i).toOpenPartialHomeomorph.symm (x,v)

theorem patch_cont {s : Alphabet} {i : Bool} {x : Space} (v : Sheet) (h : x ∈ chart s i) :
    ContinuousAt (patch s i v) x := by
  have he : (x,v) ∈ ((cover s).localTriv i).toOpenPartialHomeomorph.target :=
    ((cover s).mem_localTriv_target i _).mpr h
  have hc : ContinuousAt (fun y : Space => (y,v)) x := by fun_prop
  exact ContinuousAt.comp (f := fun y : Space => (y,v))
    (((cover s).localTriv i).toOpenPartialHomeomorph.symm.continuousAt he) hc

theorem overlap (s : Alphabet) (x : Space) (v : Sheet) :
    patch s true v x = patch s false (v * tag x) x := by
  change (⟨x,change true ((cover s).indexAt x) (tag x) v⟩ : (cover s).TotalSpace) =
    ⟨x,change false ((cover s).indexAt x) (tag x) (v * tag x)⟩
  cases (cover s).indexAt x <;> simp [change]

end AEC.Earring.Bouquet

#print axioms AEC.Earring.Bouquet.Sheet
#print axioms AEC.Earring.Bouquet.sheetTopology
#print axioms AEC.Earring.Bouquet.sheetDiscrete
#print axioms AEC.Earring.Bouquet.onePos
#print axioms AEC.Earring.Bouquet.half
#print axioms AEC.Earring.Bouquet.arc_inj
#print axioms AEC.Earring.Bouquet.nonzero
#print axioms AEC.Earring.Bouquet.half_ne
#print axioms AEC.Earring.Bouquet.U
#print axioms AEC.Earring.Bouquet.V
#print axioms AEC.Earring.Bouquet.open_U
#print axioms AEC.Earring.Bouquet.open_V
#print axioms AEC.Earring.Bouquet.outside
#print axioms AEC.Earring.Bouquet.unique_axis
#print axioms AEC.Earring.Bouquet.Late
#print axioms AEC.Earring.Bouquet.tag
#print axioms AEC.Earring.Bouquet.late_nonzero
#print axioms AEC.Earring.Bouquet.tag_on
#print axioms AEC.Earring.Bouquet.tag_local
#print axioms AEC.Earring.Bouquet.chart
#print axioms AEC.Earring.Bouquet.change
#print axioms AEC.Earring.Bouquet.continuous_change
#print axioms AEC.Earring.Bouquet.cover
#print axioms AEC.Earring.Bouquet.covering
#print axioms AEC.Earring.Bouquet.patch
#print axioms AEC.Earring.Bouquet.patch_cont
#print axioms AEC.Earring.Bouquet.overlap
