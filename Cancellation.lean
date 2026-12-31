import VisitOrder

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
