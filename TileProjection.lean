import Noncrossing
import Straightening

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
