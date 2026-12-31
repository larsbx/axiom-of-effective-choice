import WindingComparison

/-! Realize every coherent word by a single continuous loop. Each finite
retraction has the class prescribed by interpreting letters as turns.
No hypothesis about detecting null homotopies is needed. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Traversal
open Wild unitInterval

abbrev Cut := Word × (ℕ × Bool) × Word

def Works (w : Word) : Option Cut → Prop
  | none => ∀ n, w.read (Finset.range n) = []
  | some (a,x,b) =>
    (∀ s, w.read s = a.read s ++ (letter x).read s ++ b.read s) ∧
    ∀ n, w.read (Finset.range n) ≠ [] → x.1 < n

theorem exists_cut (w : Word) : ∃ c, Works w c := by
  classical
  by_cases h : ∃ i : ℕ, w.read {i} ≠ []
  · let i := Nat.find h
    have hi : w.read {i} ≠ [] := Nat.find_spec h
    obtain ⟨x,l,e⟩ := List.exists_cons_of_ne_nil hi
    obtain ⟨hx,_,hd⟩ := cut w e
    refine ⟨some (front i w,x,rest i w),hd,fun n hn => ?_⟩
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ hn
    have hy' := List.filter_eq_self.mp (w.restrict (Finset.Subset.refl (Finset.range n))) y hy
    simp [keep] at hy'
    rw [hx]
    apply lt_of_le_of_lt _ hy'
    apply Nat.find_min' h
    rw [← w.restrict (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hy'))]
    exact fun hnil => (List.filter_eq_nil_iff.mp hnil y hy) (by simp [keep])
  · refine ⟨none,fun n => ?_⟩
    by_contra hn
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ hn
    have hy' := List.filter_eq_self.mp (w.restrict (Finset.Subset.refl (Finset.range n))) y hy
    simp [keep] at hy'
    apply h
    refine ⟨y.1,?_⟩
    rw [← w.restrict (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hy'))]
    exact fun hnil => (List.filter_eq_nil_iff.mp hnil y hy) (by simp [keep])

def pivot (w : Word) := (exists_cut w).choose

theorem pivot_spec (w : Word) : Works w (pivot w) := (exists_cut w).choose_spec

def arc (x : ℕ × Bool) : Loop := if x.2 then turn x.1 else (turn x.1).symm

def stage (w : Word) : ℕ → Loop
  | 0 => Path.refl origin
  | d+1 => match pivot w with
    | none => Path.refl origin
    | some (a,x,b) => ((stage a d).trans (arc x)).trans (stage b d)

theorem absent (w : Word) (i : ℕ) (h : w.read {i} = []) (d : ℕ) :
    Silent i (stage w d) := by
  induction d generalizing w with
  | zero => exact fun _ => rfl
  | succ d ih =>
    have hw := pivot_spec w
    rw [stage]
    cases e : pivot w with
    | none => exact fun _ => rfl
    | some c =>
      obtain ⟨a,x,b⟩ := c
      rw [e] at hw
      obtain ⟨hd,_⟩ := hw
      rw [hd] at h
      simp [letter,keep,List.filter_cons] at h
      refine trans_silent (trans_silent (ih a h.1) ?_) (ih b h.2.2)
      intro t
      unfold arc
      split <;> apply turn_other _ _ (Ne.symm h.2.1)

theorem bounds {w a b : Word} {x : ℕ × Bool} (n : ℕ)
    (h : Works w (some (a,x,b))) (hne : w.read (Finset.range n) ≠ []) :
    (a.read (Finset.range n)).length < (w.read (Finset.range n)).length ∧
    (b.read (Finset.range n)).length < (w.read (Finset.range n)).length := by
  obtain ⟨hd,hx⟩ := h
  rw [hd]
  simp [letter,keep,hx n hne]
  omega

def depth (w : Word) (n : ℕ) := (w.read (Finset.range n)).length

theorem stable (w : Word) (n i : ℕ) (hi : i < n) (d e : ℕ)
    (hd : depth w n ≤ d) (he : depth w n ≤ e) : Agrees i (stage w d) (stage w e) := by
  induction d generalizing w e with
  | zero =>
    by_cases h : w.read (Finset.range n) = []
    · have z : w.read {i} = [] := by
        rw [← w.restrict (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hi)),h]; rfl
      exact fun t => (absent w i z _ t).trans (absent w i z _ t).symm
    have pos : 0 < depth w n := List.length_pos_iff.mpr h
    omega
  | succ d ih =>
    by_cases h : w.read (Finset.range n) = []
    · have z : w.read {i} = [] := by
        rw [← w.restrict (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hi)),h]; rfl
      exact fun t => (absent w i z _ t).trans (absent w i z _ t).symm
    have pos : 0 < depth w n := List.length_pos_iff.mpr h
    cases e with
    | zero => omega
    | succ e =>
      have hw := pivot_spec w
      rw [stage,stage]
      cases eq : pivot w with
      | none => rw [eq] at hw; exact (h (hw n)).elim
      | some c =>
        obtain ⟨a,x,b⟩ := c
        rw [eq] at hw
        have k : depth a n < depth w n ∧ depth b n < depth w n := bounds n hw h
        exact trans_agrees (trans_agrees (ih a e (by omega) (by omega))
          (fun _ => rfl)) (ih b e (by omega) (by omega))

def tile (w : Word) (t : I) (i : ℕ) := (stage w (depth w (i+1)) t).val i

theorem tile_valid (w : Word) (t : I) :
    ∃ i, ∀ j, j ≠ i → tile w t j = 0 := by
  by_cases h : ∀ i, tile w t i = 0
  · exact ⟨0,fun j _ => h j⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  refine ⟨i,fun j hj => ?_⟩
  let d := depth w (i+1) + depth w (j+1)
  have a := stable w (i+1) i (by omega) _ d le_rfl (by unfold d; omega) t
  have b := stable w (j+1) j (by omega) _ d le_rfl (by unfold d; omega) t
  obtain ⟨l,hl⟩ := (stage w d t).property
  have eq : i = l := by
    by_contra ne
    exact hi (a.trans (hl i ne))
  exact b.trans (hl j (eq ▸ hj))

def path (w : Word) : Loop where
  toFun t := ⟨tile w t,tile_valid w t⟩
  source' := by
    apply Subtype.ext; funext i
    change (stage w (depth w (i+1)) 0).val i = _
    rw [Path.source]
  target' := by
    apply Subtype.ext; funext i
    change (stage w (depth w (i+1)) 1).val i = _
    rw [Path.target]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (coord i).continuous.comp (stage w (depth w (i+1))).continuous

def based (p : Loop) : PiOne := Path.Homotopic.Quotient.mk p

theorem join_based (p q : Loop) : based (p.trans q) = based p * based q :=
  Path.Homotopic.Quotient.mk_trans p q

theorem retract_eq (s : Alphabet) (p q : Loop) (h : ∀ i ∈ s, Agrees i p q) :
    retract s (based p) = retract s (based q) := by
  apply congrArg (Path.Homotopic.Quotient.mk (x₀ := origin) (x₁ := origin))
  apply Path.ext
  funext t
  apply Subtype.ext
  funext i
  change (if i ∈ s then (p t).val i else 0) = (if i ∈ s then (q t).val i else 0)
  split
  · exact h i ‹_› t
  · rfl

theorem retract_limit (w : Word) (s : Alphabet) (n : ℕ) (hs : s ⊆ Finset.range n) :
    retract s (based (path w)) = retract s (based (stage w (depth w n))) := by
  apply retract_eq
  intro i hi
  have sub : Finset.range (i+1) ⊆ Finset.range n :=
    Finset.range_mono (Finset.mem_range.mp (hs hi))
  have le : depth w (i+1) ≤ depth w n := by
    unfold depth
    rw [← w.restrict sub]
    exact List.length_filter_le _ _
  exact stable w (i+1) i (by omega) _ _ le_rfl le

def interpret : FreeGroup ℕ →* PiOne := FreeGroup.lift fun i => based (turn i)

theorem axis_projection (s : Alphabet) (i : ℕ) :
    retract s (based (turn i)) = if i ∈ s then based (turn i) else 1 := by
  split
  · rename_i h
    apply congrArg (Path.Homotopic.Quotient.mk (x₀ := origin) (x₁ := origin))
    apply Path.ext
    funext t
    apply Subtype.ext
    funext j
    change (if j ∈ s then (turn i t).val j else 0) = _
    by_cases k : j ∈ s
    · exact ite_eq_left k
    · rw [ite_eq_right k]; exact (turn_other i j (fun e => k (e.symm ▸ h)) t).symm
  · rename_i h
    rw [← map_one (retract s)]
    exact retract_eq s (turn i) (Path.refl origin)
      (fun j hj => turn_other i j (fun e => h (e ▸ hj)))

theorem read_arc (s : Alphabet) (x : ℕ × Bool) :
    retract s (based (arc x)) = interpret ((letter x).eval s) := by
  rcases x with ⟨i,_|_⟩
  · change retract s (based (turn i))⁻¹ = _
    rw [map_inv,axis_projection]
    by_cases h : i ∈ s
    · simp [letter,Word.eval,keep,h,FreeGroup.mk_eq_inv_of,interpret]
    · simp [letter,Word.eval,keep,h,interpret,show FreeGroup.mk ([] : Letters) = 1 from rfl]
  · change retract s (based (turn i)) = _
    rw [axis_projection]
    by_cases h : i ∈ s
    · simp [letter,Word.eval,keep,h,interpret,show FreeGroup.mk [(i,true)] = FreeGroup.of i from rfl]
    · simp [letter,Word.eval,keep,h,interpret,show FreeGroup.mk ([] : Letters) = 1 from rfl]

theorem finite_stage (w : Word) (s : Alphabet) (n : ℕ) (hs : s ⊆ Finset.range n)
    (d : ℕ) (hd : depth w n ≤ d) :
    retract s (based (stage w d)) = interpret (w.eval s) := by
  induction d using Nat.strong_induction_on generalizing w with
  | ind d ih =>
    by_cases h : w.read (Finset.range n) = []
    · have z : w.read s = [] := by rw [← w.restrict hs,h]; rfl
      have key := retract_eq s (stage w d) (Path.refl origin) (by
        intro i hi
        have zi : w.read {i} = [] := by
          rw [← w.restrict (Finset.singleton_subset_iff.mpr hi),z]; rfl
        exact absent w i zi d)
      rw [key,Word.eval,z]
      exact (map_one (retract s)).trans (map_one interpret).symm
    have pos : 0 < depth w n := List.length_pos_iff.mpr h
    cases d with
    | zero => omega
    | succ d =>
      have hw := pivot_spec w
      rw [stage]
      cases eq : pivot w with
      | none => rw [eq] at hw; exact (h (hw n)).elim
      | some c =>
        obtain ⟨a,x,b⟩ := c
        rw [eq] at hw
        have k : depth a n < depth w n ∧ depth b n < depth w n := bounds n hw h
        have e : w.eval s = a.eval s * (letter x).eval s * b.eval s := by
          change FreeGroup.mk (w.read s) = _
          rw [hw.1]
          rfl
        simp only [join_based,map_mul,read_arc,e,ih d (by omega) a (by omega),
          ih d (by omega) b (by omega)]

/-- One loop works simultaneously at every finite alphabet. -/
theorem realizes (w : Word) (s : Alphabet) :
    retract s (based (path w)) = interpret (w.eval s) := by
  obtain ⟨n,hn⟩ := Finset.exists_nat_subset_range s
  exact (retract_limit w s n hn).trans (finite_stage w s n hn _ le_rfl)

end AEC.Earring.Traversal

#print axioms AEC.Earring.Traversal.Cut
#print axioms AEC.Earring.Traversal.Works
#print axioms AEC.Earring.Traversal.exists_cut
#print axioms AEC.Earring.Traversal.pivot
#print axioms AEC.Earring.Traversal.pivot_spec
#print axioms AEC.Earring.Traversal.arc
#print axioms AEC.Earring.Traversal.stage
#print axioms AEC.Earring.Traversal.absent
#print axioms AEC.Earring.Traversal.bounds
#print axioms AEC.Earring.Traversal.depth
#print axioms AEC.Earring.Traversal.stable
#print axioms AEC.Earring.Traversal.tile
#print axioms AEC.Earring.Traversal.tile_valid
#print axioms AEC.Earring.Traversal.path
#print axioms AEC.Earring.Traversal.based
#print axioms AEC.Earring.Traversal.join_based
#print axioms AEC.Earring.Traversal.retract_eq
#print axioms AEC.Earring.Traversal.retract_limit
#print axioms AEC.Earring.Traversal.interpret
#print axioms AEC.Earring.Traversal.axis_projection
#print axioms AEC.Earring.Traversal.read_arc
#print axioms AEC.Earring.Traversal.finite_stage
#print axioms AEC.Earring.Traversal.realizes
