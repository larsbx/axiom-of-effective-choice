import VisitOrder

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
