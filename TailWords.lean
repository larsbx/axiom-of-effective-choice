import WildExtension

/-! Moving a zero-winding class away from any finite initial alphabet. -/
set_option warningAsError true
namespace AEC.Wild

def wordLoop (w : Word) : loops := ⟨w.eval,w,rfl⟩
def cls (w : Word) : Homology := Group.Abelianization.of (wordLoop w)

def retain (p : ℕ → Bool) (w : Word) : Word where
  read s := (w.read s).filter (fun x => p x.1)
  restrict {s t} h := by
    rw [← w.restrict h, List.filter_filter, List.filter_filter]
    simp only [Bool.and_comm]

def avoid (i : ℕ) (x : ℕ × Bool) := decide (x.1 ≠ i)

theorem cut_filter (i : ℕ) (p : ℕ × Bool → Bool)
    (hp : ∀ x, avoid i x = false → p x = true) (l : Letters) :
    (l.filter p).takeWhile (avoid i) = (l.takeWhile (avoid i)).filter p ∧
    (l.filter p).dropWhile (avoid i) = (l.dropWhile (avoid i)).filter p := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons x l ih =>
    cases h : avoid i x with
    | false => simp [hp x h,h]
    | true => cases h' : p x <;> simp [h,h',ih]

def front (i : ℕ) (w : Word) : Word where
  read s := (w.read (insert i s)).takeWhile (avoid i)
  restrict {s t} h := by
    have eq := (cut_filter i (keep (insert i s)) (by simp [avoid,keep])
      (w.read (insert i t))).1
    rw [w.restrict (Finset.insert_subset_insert i h)] at eq
    rw [eq]
    apply List.filter_congr
    intro x hx
    have hn : avoid i x = true := by
      generalize w.read (insert i t) = l at hx
      induction l with
      | nil => simp at hx
      | cons a l ih =>
        cases ha : avoid i a <;> simp [ha] at hx
        rcases hx with rfl | hx
        · exact ha
        · exact ih hx
    simp [avoid] at hn
    simp [keep, hn]

def rest (i : ℕ) (w : Word) : Word where
  read s := ((w.read (insert i s)).dropWhile (avoid i)).tail.filter (keep s)
  restrict {s t} h := by
    have eq := (cut_filter i (keep (insert i s)) (by simp [avoid,keep])
      (w.read (insert i t))).2
    rw [w.restrict (Finset.insert_subset_insert i h)] at eq
    rw [eq, List.filter_filter]
    have aux (l : Letters) (hl : l = [] ∨ ∃ a b, l = a :: b ∧ a.1 = i) :
        (l.filter (keep (insert i s))).tail = l.tail.filter (keep (insert i s)) := by
      rcases hl with rfl | ⟨a,b,rfl,ha⟩
      · rfl
      · simp [keep, ha]
    rw [aux, List.filter_filter]
    · apply List.filter_congr
      intro a _
      by_cases e : a.1 ∈ s
      · simp [keep,e,h e]
      · simp [keep,e]
    · generalize w.read (insert i t) = l
      induction l with
      | nil => exact Or.inl rfl
      | cons a l ih =>
        by_cases ha : a.1 = i
        · exact Or.inr ⟨a,l,by simp [avoid,ha],ha⟩
        · simpa [avoid,ha] using ih

def letter (x : ℕ × Bool) : Word where
  read s := [x].filter (keep s)
  restrict {s t} h := by
    simp only [List.filter_filter]
    apply List.filter_congr
    simp [keep]
    exact fun e => h e

theorem cut {i : ℕ} (w : Word) {x : ℕ × Bool} {l : Letters}
    (e : w.read {i} = x :: l) :
    x.1 = i ∧ (rest i w).read {i} = l ∧ ∀ s,
      w.read s = (front i w).read s ++ (letter x).read s ++ (rest i w).read s := by
  have split (s : Alphabet) :
      ∃ a b, w.read (insert i s) = a ++ x :: b ∧
        (∀ y ∈ a, avoid i y = true) ∧ (b.filter (keep {i})) = l ∧ x.1 = i := by
    have h := w.restrict (show ({i} : Alphabet) ⊆ insert i s by simp)
    rw [e] at h
    obtain ⟨a,b,eq,ha,hx,hb⟩ := List.filter_eq_cons_iff.mp h
    exact ⟨a,b,eq,by simpa [keep,avoid] using ha,hb,by simpa [keep] using hx⟩
  obtain ⟨a,b,eq,ha,hb,hx⟩ := split {i}
  refine ⟨hx, ?_, fun s => ?_⟩
  · simp only [rest,eq,List.dropWhile_append_of_pos ha]
    simp [avoid,hx,hb]
  · obtain ⟨u,v,hu,hv,_,_⟩ := split s
    have h := w.restrict (show s ⊆ insert i s by simp)
    rw [hu,List.filter_append] at h
    have he : u.filter (keep s) = u := by
      apply List.filter_eq_self.mpr
      intro y hy
      have t := List.filter_eq_self.mp (w.restrict (Finset.Subset.refl (insert i s))) y
        (by rw [hu]; exact List.mem_append_left _ hy)
      have hn := hv y hy
      simp [avoid] at hn
      simpa [keep,hn] using t
    rw [← h, he]
    simp only [front, letter, rest, hu, List.takeWhile_append_of_pos hv,
      List.dropWhile_append_of_pos hv, List.append_assoc]
    simp [avoid, hx, List.filter_cons]
    split <;> rfl

def dropIndex (i : ℕ) (w : Word) := retain (fun n => decide (n ≠ i)) w

theorem class_append (a b c w : Word)
    (h : ∀ s, w.read s = a.read s ++ b.read s ++ c.read s) :
    cls w = cls a * cls b * cls c := by
  have eq : wordLoop w = wordLoop a * wordLoop b * wordLoop c := by
    apply Subtype.ext
    funext s
    change FreeGroup.mk (w.read s) = FreeGroup.mk (a.read s ++ b.read s ++ c.read s)
    rw [h]
  simp only [cls, eq, map_mul]

theorem empty_class (w : Word) (h : ∀ s, w.read s = []) : cls w = 1 := by
  have eq : wordLoop w = 1 := by
    apply Subtype.ext
    funext s
    change FreeGroup.mk (w.read s) = 1
    rw [h]; rfl
  rw [cls, eq, map_one]

theorem drop_eq (i : ℕ) (w : Word) (h : w.read {i} = []) : dropIndex i w = w := by
  have e : (dropIndex i w).read = w.read := by
    funext s
    apply List.filter_eq_self.mpr
    intro x hx
    have a := w.restrict (show ({i} : Alphabet) ⊆ insert i s by simp)
    rw [h, List.filter_eq_nil_iff] at a
    have b := w.restrict (show s ⊆ insert i s by simp)
    rw [← b] at hx
    simpa [keep] using a x (List.mem_of_mem_filter hx)
  generalize dropIndex i w = v at *
  cases w; cases v; simp only [Word.mk.injEq]; exact e

theorem delete_formula (i : ℕ) (w : Word) :
    cls w = cls (dropIndex i w) * cls (letter (i,true)) ^ (wind i (wordLoop w)).toAdd := by
  suffices ∀ l : Letters, ∀ v : Word, v.read {i} = l →
      cls v = cls (dropIndex i v) * cls (letter (i,true)) ^
        (exponentSum i (FreeGroup.mk l)).toAdd from this _ w rfl
  intro l
  induction l with
  | nil =>
    intro v hv
    rw [drop_eq i v hv, ← FreeGroup.one_eq_mk, map_one]
    change cls v = cls v * _ ^ (0 : ℤ)
    simp
  | cons x l ih =>
    intro v hv
    obtain ⟨hx,hr,hcut⟩ := cut v hv
    have hf : (front i v).read {i} = [] := by
      simp [front, hv, avoid, hx]
    have del := class_append (dropIndex i (front i v)) (dropIndex i (letter x))
      (dropIndex i (rest i v)) (dropIndex i v) (by
        intro s; simp only [dropIndex, retain, hcut, List.filter_append])
    have zero : cls (dropIndex i (letter x)) = 1 := by
      apply empty_class
      intro s
      simp [dropIndex, retain, letter, List.filter_filter, hx]
    rw [drop_eq _ _ hf, zero, mul_one] at del
    have hx' : cls (letter x) = cls (letter (i,true)) ^
        (exponentSum i (FreeGroup.mk [x])).toAdd := by
      rcases x with ⟨k,b⟩
      change k = i at hx
      subst k
      cases b
      · have neg : wordLoop (letter (i,false)) = (wordLoop (letter (i,true)))⁻¹ := by
          apply Subtype.ext
          funext s
          change FreeGroup.mk ((letter (i,false)).read s) =
            (FreeGroup.mk ((letter (i,true)).read s))⁻¹
          by_cases h : i ∈ s <;> simp [letter,keep,h,FreeGroup.inv_mk,FreeGroup.invRev]
        simp [cls,neg,exponentSum,FreeGroup.mk_eq_inv_of,delta]
      · simp [exponentSum,FreeGroup.mk_eq_of,delta]
    rw [class_append _ _ _ _ hcut, ih _ hr, del, hx',
      show FreeGroup.mk (x::l) = FreeGroup.mk [x] * FreeGroup.mk l from rfl, map_mul,
      show ∀ a b : Multiplicative ℤ, (a*b).toAdd = a.toAdd + b.toAdd from fun _ _ => rfl, zpow_add]
    ac_rfl

def Tail (n : ℕ) (w : Word) : Prop := ∀ s, (∀ i ∈ s, i < n) → w.read s = []

theorem tail_rep (k : sigma.ker) (n : ℕ) : ∃ w : Word,
    Additive.ofMul (cls w) = k.val ∧ Tail n w := by
  induction n with
  | zero =>
    obtain ⟨⟨_, ⟨w,rfl⟩⟩,e⟩ := Group.Abelianization.surjective_of loops k.val.toMul
    refine ⟨w, e, fun s hs => ?_⟩
    have h := w.restrict (Finset.Subset.refl s)
    have hh : (w.read s).filter (keep s) = [] := List.filter_eq_nil_iff.mpr (by
      intro a _ ha; exact Nat.not_lt_zero _ (hs _ (of_decide_eq_true ha)))
    exact h.symm.trans hh
  | succ n ih =>
    obtain ⟨w,e,hw⟩ := ih
    refine ⟨dropIndex n w, ?_, fun s hs => ?_⟩
    · have hz : (wind n (wordLoop w)).toAdd = 0 := by
        change sigma (Additive.ofMul (cls w)) n = 0
        rw [e, k.property]; rfl
      have t := delete_formula n w
      rw [hz,zpow_zero,mul_one] at t
      rw [← t,e]
    · have h := w.restrict (Finset.erase_subset n s)
      rw [hw (s.erase n) (fun j hj => by
        obtain ⟨h1,h2⟩ := Finset.mem_erase.mp hj
        exact lt_of_le_of_ne (Nat.le_of_lt_succ (hs j h2)) h1)] at h
      apply List.filter_eq_nil_iff.mpr
      intro a ha hne
      have hm := List.filter_eq_self.mp (w.restrict (Finset.Subset.refl s)) a ha
      exact List.filter_eq_nil_iff.mp h a ha (decide_eq_true (Finset.mem_erase.mpr
        ⟨of_decide_eq_true hne,of_decide_eq_true hm⟩))

end AEC.Wild

#print axioms AEC.Wild.wordLoop
#print axioms AEC.Wild.cls
#print axioms AEC.Wild.retain
#print axioms AEC.Wild.avoid
#print axioms AEC.Wild.cut_filter
#print axioms AEC.Wild.front
#print axioms AEC.Wild.rest
#print axioms AEC.Wild.letter
#print axioms AEC.Wild.cut
#print axioms AEC.Wild.dropIndex
#print axioms AEC.Wild.class_append
#print axioms AEC.Wild.empty_class
#print axioms AEC.Wild.drop_eq
#print axioms AEC.Wild.delete_formula
#print axioms AEC.Wild.Tail
#print axioms AEC.Wild.tail_rep
