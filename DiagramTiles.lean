import BandSupport
import OrderedReading
import Cancellation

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
