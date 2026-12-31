import QuietLoops

/-! Charge each segment of a projected loop to a disjoint collection of
visits. A fixed alphabet has a finite budget even before free reduction. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Excursions
open Wild Traversal Bouquet unitInterval Set
open scoped Classical
variable {p : Loop}

def Covered (s : Alphabet) (F : Finset (Visit p)) (a b : I) : Prop :=
  ∀ t ∈ Icc a b, p t ∉ U s → ∃ e ∈ F, e.i ∈ s ∧ t ∈ Ioo e.a e.b

def weight (r : Alphabet) (e : Visit p) := (e.letters.filter (keep r)).length

def leftOf (F : Finset (Visit p)) (e : Visit p) := F.filter fun f => f.b ≤ e.a
def rightOf (F : Finset (Visit p)) (e : Visit p) := F.filter fun f => e.b ≤ f.a

theorem before (F : Finset (Visit p)) {e : Visit p} (he : e ∈ F) : leftOf F e ⊂ F :=
  (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
    ⟨e,he,fun h => e.lt.not_ge (Finset.mem_filter.mp h).2⟩

theorem after (F : Finset (Visit p)) {e : Visit p} (he : e ∈ F) : rightOf F e ⊂ F :=
  (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
    ⟨e,he,fun h => e.lt.not_ge (Finset.mem_filter.mp h).2⟩

theorem charge {F : Finset (Visit p)} {e : Visit p} (he : e ∈ F) (r : Alphabet) :
    weight r e + ((∑ f ∈ leftOf F e, weight r f) + ∑ f ∈ rightOf F e, weight r f) ≤
      ∑ f ∈ F, weight r f := by
  have d : Disjoint (leftOf F e) (rightOf F e) := Finset.disjoint_left.mpr (by
    intro f hf hg
    exact f.lt.not_ge (((Finset.mem_filter.mp hf).2.trans e.lt.le).trans (Finset.mem_filter.mp hg).2))
  have n : e ∉ leftOf F e ∪ rightOf F e := by
    intro h
    rcases Finset.mem_union.mp h with hl|hr
    · exact e.lt.not_ge (Finset.mem_filter.mp hl).2
    · exact e.lt.not_ge (Finset.mem_filter.mp hr).2
  rw [← Finset.sum_union d,← Finset.sum_insert n]
  exact Finset.sum_le_sum_of_subset (Finset.insert_subset he
    (Finset.union_subset (before F he).1 (after F he).1))

theorem decompose (p : Loop) (s : Alphabet) (F : Finset (Visit p)) {a b : I}
    (ha : p a = origin) (hb : p b = origin) (hab : a ≤ b) (cov : Covered s F a b) :
    ∃ l : Letters, retract s (based (slice p ha hb)) = interpret (FreeGroup.mk l) ∧
      ∀ r : Alphabet, (l.filter (keep r)).length ≤ ∑ f ∈ F, weight r f := by
  induction F using Finset.strongInductionOn generalizing a b with
  | _ F ih =>
    by_cases h : ∀ t ∈ Icc a b, p t ∈ U s
    · refine ⟨[],?_,fun r => Nat.zero_le _⟩
      change _ = interpret 1
      rw [map_one]
      apply quiet
      intro t
      obtain ⟨u,hu,he⟩ := in_slice p ha hb hab t
      rw [← he]; exact h u hu
    push Not at h
    obtain ⟨t,ht,hne⟩ := h
    obtain ⟨e,he,hi,ht'⟩ := cov t ht hne
    have l : a ≤ e.a := le_of_not_gt fun k => e.away ha ⟨k,ht.1.trans_lt ht'.2⟩
    have r : e.b ≤ b := le_of_not_gt fun k => e.away hb ⟨ht'.1.trans_le ht.2,k⟩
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
    obtain ⟨x,hx,bx⟩ := ih _ (before F he) ha e.start l cl
    obtain ⟨y,hy,by'⟩ := ih _ (after F he) e.stop hb r cr
    refine ⟨x ++ e.letters ++ y,?_,?_⟩
    · rw [splice p ha e.stop hb,splice p ha e.start e.stop,map_mul,map_mul,hx,hy]
      have eq : FreeGroup.mk (x ++ e.letters ++ y) =
          FreeGroup.mk x * FreeGroup.mk e.letters * FreeGroup.mk y := rfl
      rw [eq,map_mul,map_mul,← e.read hi]; rfl
    · intro z
      simp only [List.filter_append,List.length_append]
      apply le_trans _ (charge he z)
      unfold weight
      have lx := bx z
      have ly := by' z
      unfold weight at lx ly
      omega

def visits (p : Loop) (i : ℕ) := (finite_visits p i).choose
def pool (p : Loop) (s : Alphabet) := s.biUnion (visits p)

theorem pool_covers (p : Loop) (s : Alphabet) : Covered s (pool p s) 0 1 := by
  intro t _ hn
  simp [U] at hn
  obtain ⟨i,hi,ht⟩ := hn
  obtain ⟨e,he,k⟩ := (finite_visits p i).choose_spec.2 t ht
  exact ⟨e,Finset.mem_biUnion.mpr ⟨i,hi,he⟩,
    ((finite_visits p i).choose_spec.1 e he).symm ▸ hi,k⟩

theorem budget (p : Loop) (r s : Alphabet) (h : r ⊆ s) :
    ∑ f ∈ pool p s, weight r f = ∑ f ∈ pool p r, weight r f := by
  symm
  apply Finset.sum_subset (Finset.biUnion_subset_biUnion_of_subset_left (visits p) h)
  intro e he hn
  obtain ⟨i,_,k⟩ := Finset.mem_biUnion.mp he
  have hi := (finite_visits p i).choose_spec.1 e k
  have n : e.i ∉ r := fun hr => hn (Finset.mem_biUnion.mpr ⟨i,hi ▸ hr,k⟩)
  rw [weight,e.erase n]; rfl

theorem bounded : Bounded := by
  intro u
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective (x₀ := origin) (x₁ := origin) u
  choose l h b using fun n => decompose p (Finset.range n) _ p.source p.target
    (by exact zero_le_one) (pool_covers p (Finset.range n))
  refine ⟨l,fun n => ?_,fun s => ⟨∑ f ∈ pool p s, weight s f,fun n hn =>
    (b n s).trans_eq (budget p s _ hn)⟩⟩
  have eq := h n
  rw [whole] at eq
  exact eq

end AEC.Earring.Excursions

#print axioms AEC.Earring.Excursions.Covered
#print axioms AEC.Earring.Excursions.weight
#print axioms AEC.Earring.Excursions.leftOf
#print axioms AEC.Earring.Excursions.rightOf
#print axioms AEC.Earring.Excursions.before
#print axioms AEC.Earring.Excursions.after
#print axioms AEC.Earring.Excursions.charge
#print axioms AEC.Earring.Excursions.decompose
#print axioms AEC.Earring.Excursions.visits
#print axioms AEC.Earring.Excursions.pool
#print axioms AEC.Earring.Excursions.pool_covers
#print axioms AEC.Earring.Excursions.budget
#print axioms AEC.Earring.Excursions.bounded
