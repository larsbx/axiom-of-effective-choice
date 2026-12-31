import FiniteProjections

/-! Replace coherence across bouquets by a boundedness criterion on
individual finite representatives. The bound is before reduction. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Traversal
open Wild Filter

theorem nested_retract {s t : Alphabet} (h : s ⊆ t) (p : PiOne) :
    retract s (retract t p) = retract s p := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective (x₀ := origin) (x₁ := origin) p
  apply congrArg (Path.Homotopic.Quotient.mk (x₀ := origin) (x₁ := origin))
  apply Path.ext
  funext u
  apply Subtype.ext
  funext i
  change (if i ∈ s then (if i ∈ t then (p u).val i else 0) else 0) =
    (if i ∈ s then (p u).val i else 0)
  by_cases hi : i ∈ s
  · simp [hi,h hi]
  · simp [hi]

theorem restrict_list (s : Alphabet) (l : Letters) :
    retract s (interpret (FreeGroup.mk l)) = interpret (FreeGroup.mk (l.filter (keep s))) := by
  induction l with
  | nil =>
    change retract s (interpret 1) = interpret 1
    simp
  | cons x l ih =>
    have e : interpret (FreeGroup.mk [x]) = based (arc x) := by
      rcases x with ⟨i,_|_⟩
      · rw [FreeGroup.mk_eq_inv_of,map_inv,interpret,FreeGroup.lift_apply_of]
        exact (Path.Homotopic.Quotient.mk_symm (turn i)).symm
      · exact FreeGroup.lift_apply_of
    change retract s (interpret (FreeGroup.mk [x] * FreeGroup.mk l)) =
      interpret (FreeGroup.mk (([x] ++ l).filter (keep s)))
    rw [List.filter_append,map_mul,map_mul,ih,e,read_arc]
    exact (map_mul interpret ((letter x).eval s) (FreeGroup.mk (l.filter (keep s)))).symm

def Short (s : Alphabet) (k : ℕ) : Set Letters :=
  {l | l.length ≤ k ∧ ∀ x ∈ l, x.1 ∈ s}

theorem finite_short (s : Alphabet) (k : ℕ) : (Short s k).Finite := by
  induction k with
  | zero =>
    apply (Set.finite_singleton ([] : Letters)).subset
    intro l h
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h.1)
  | succ k ih =>
    have letters := s.finite_toSet.prod (Set.finite_univ (α := Bool))
    apply ((Set.finite_singleton ([] : Letters)).union (Set.Finite.image2 List.cons letters ih)).subset
    rintro (_|⟨x,l⟩) h
    · exact Or.inl rfl
    exact Or.inr ⟨x,⟨h.2 x (by simp),Set.mem_univ _⟩,l,
      ⟨Nat.le_of_succ_le_succ h.1,fun y hy => h.2 y (List.mem_cons_of_mem _ hy)⟩,rfl⟩

def Bounded : Prop :=
  ∀ p : PiOne, ∃ L : ℕ → Letters,
    (∀ n, retract (Finset.range n) p = interpret (FreeGroup.mk (L n))) ∧
    ∀ s : Alphabet, ∃ k : ℕ, ∀ n, s ⊆ Finset.range n → ((L n).filter (keep s)).length ≤ k

theorem covers_iff_bounded : Covers ↔ Bounded := by
  constructor
  · intro cov p
    obtain ⟨w,hw⟩ := cov p
    refine ⟨fun n => w.read (Finset.range n),fun n => hw _,fun s => ⟨(w.read s).length,?_⟩⟩
    intro n hs
    rw [w.restrict hs]
  intro bound p
  obtain ⟨l,hl,hb⟩ := bound p
  let u := hyperfilter ℕ
  have large (s : Alphabet) : ∀ᶠ n in (u : Filter ℕ), s ⊆ Finset.range n := by
    obtain ⟨m,hm⟩ := Finset.exists_nat_subset_range s
    exact ((eventually_ge_atTop m).filter_mono
      (show (u : Filter ℕ) ≤ atTop from Nat.hyperfilter_le_atTop)).mono
        fun _ e => hm.trans (Finset.range_mono e)
  have pick (s : Alphabet) : ∃ a : Letters, ∀ᶠ n in (u : Filter ℕ), (l n).filter (keep s) = a := by
    obtain ⟨k,hk⟩ := hb s
    let _ : Finite (Short s k) := (finite_short s k).to_subtype
    have h : ∀ᶠ n in (u : Filter ℕ), ∃ a : Short s k, (l n).filter (keep s) = a.val := by
      apply (large s).mono
      intro n hn
      refine ⟨⟨_,hk n hn,?_⟩,rfl⟩
      intro x hx
      simpa [keep] using (List.mem_filter.mp hx).2
    obtain ⟨a,ha⟩ := Ultrafilter.eventually_exists_iff.mp h
    exact ⟨a.val,ha⟩
  choose a ha using pick
  have coherent {s t : Alphabet} (h : s ⊆ t) : (a t).filter (keep s) = a s := by
    obtain ⟨n,hs,ht⟩ := ((ha s).and (ha t)).exists
    rw [← hs,← ht,List.filter_filter]
    apply List.filter_congr
    simp [keep]
    exact fun _ => ⟨fun _ e => h e,fun _ e => h e⟩
  refine ⟨⟨a,coherent⟩,fun s => ?_⟩
  obtain ⟨n,hs,hn⟩ := ((ha s).and (large s)).exists
  change retract s p = interpret (FreeGroup.mk (a s))
  rw [← nested_retract hn p,hl,restrict_list,hs]

/-- A geometric presentation must agree both with finite retractions
and with the standard generators on finite words. -/
def Presented : Prop :=
  ∃ e : PiOne ≃* loops,
    (∀ p s, retract s p = interpret ((e p).val s)) ∧
    ∀ (l : Letters) s, (e (interpret (FreeGroup.mk l))).val s =
      FreeGroup.mk (l.filter (keep s))

theorem presentation_iff :
    Presented ↔ Function.Injective interpret ∧ Bounded ∧ Separates := by
  constructor
  · rintro ⟨e,hp,hf⟩
    have free : Function.Injective interpret := by
      intro x y h
      obtain ⟨l,rfl⟩ := Quot.exists_rep x
      obtain ⟨m,rfl⟩ := Quot.exists_rep y
      let s := (l.map Prod.fst ++ m.map Prod.fst).toFinset
      have hl : l.filter (keep s) = l := List.filter_eq_self.mpr (by
        intro a ha
        exact decide_eq_true (List.mem_toFinset.mpr
          (List.mem_append_left _ (List.mem_map_of_mem ha))))
      have hm : m.filter (keep s) = m := List.filter_eq_self.mpr (by
        intro a ha
        exact decide_eq_true (List.mem_toFinset.mpr
          (List.mem_append_right _ (List.mem_map_of_mem ha))))
      have he := congrArg (fun z => (e z).val s) h
      change (e (interpret (FreeGroup.mk l))).val s = (e (interpret (FreeGroup.mk m))).val s at he
      rw [hf,hf,hl,hm] at he
      exact he
    refine ⟨free,covers_iff_bounded.mp ?_,?_⟩
    · intro p
      obtain ⟨w,hw⟩ := (e p).property
      exact ⟨w,fun s => by rw [hp,hw]⟩
    · intro p h
      apply e.injective
      rw [map_one]
      apply Subtype.ext
      funext s
      exact free ((hp p s).symm.trans ((h s).trans (map_one interpret).symm))
  · rintro ⟨free,b,sep⟩
    have cov := covers_iff_bounded.mpr b
    refine ⟨(reading free cov sep).fundamental,fun p s =>
      (decode_retract free cov s p).symm,fun l s => ?_⟩
    exact free ((decode_retract free cov s _).trans (restrict_list s l))

/-- The three explicit geometric obligations give a comparison in degree
one which respects every winding coordinate and every circle permutation. -/
theorem singular_comparison (free : Function.Injective interpret)
    (b : Bounded) (sep : Separates) :
    ∃ e : Integral ≃+ H, (∀ c, sigma (e c) = winds c) ∧
      ∀ g : Perm, ∀ c, e (g • c) = push g (e c) := by
  have cov := covers_iff_bounded.mpr b
  let r := reading free cov sep
  exact ⟨r.compare,r.preserves (calibrated free cov sep),r.equivariant⟩

end AEC.Earring.Traversal

#print axioms AEC.Earring.Traversal.nested_retract
#print axioms AEC.Earring.Traversal.restrict_list
#print axioms AEC.Earring.Traversal.Short
#print axioms AEC.Earring.Traversal.finite_short
#print axioms AEC.Earring.Traversal.Bounded
#print axioms AEC.Earring.Traversal.covers_iff_bounded
#print axioms AEC.Earring.Traversal.Presented
#print axioms AEC.Earring.Traversal.presentation_iff
#print axioms AEC.Earring.Traversal.singular_comparison
