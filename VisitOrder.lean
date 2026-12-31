import VisitTurns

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
