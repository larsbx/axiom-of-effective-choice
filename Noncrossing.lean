import DiagramTiles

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
