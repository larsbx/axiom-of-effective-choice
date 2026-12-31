import TileProjection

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
