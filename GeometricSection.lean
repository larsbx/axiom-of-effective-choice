import NestedLoops

/-! A direct additive section on the topological earring. No fundamental
group presentation is assumed. Work inside the subgroup of classes which
admit tail representatives after subtracting each finite winding prefix. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring
open Wild Extension

def tailGroup (n : ℕ) : AddSubgroup Integral where
  carrier := {x | ∃ p, (∀ i, i < n → Silent i p) ∧ trace p = x}
  zero_mem' := ⟨Path.refl origin,fun _ _ _ => rfl,trace_zero⟩
  add_mem' := by
    rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact ⟨p.trans q,fun i hi => trans_silent (hp i hi) (hq i hi),trace_mul _ _⟩
  neg_mem' := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p.symm,fun i hi t => hp i hi _,trace_neg p⟩

theorem silent_winds {n : ℕ} {x : Integral} (h : x ∈ tailGroup n) (i : ℕ) (hi : i < n) :
    winds x i = 0 := by
  obtain ⟨p,hp,rfl⟩ := h
  exact wind_zero _ _ (hp i hi)

def removeHead (n : ℕ) : Integral →+ Integral :=
  AddMonoidHom.mk' (fun x => x - ∑ i ∈ Finset.range n, winds x i • trace (turn i)) (by
    intro x y
    simp only [map_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    abel)

def prepared : AddSubgroup Integral where
  carrier := {x | ∀ n, removeHead n x ∈ tailGroup n}
  zero_mem' := fun n => by rw [map_zero]; exact (tailGroup n).zero_mem
  add_mem' := fun {x y} hx hy n => by rw [map_add]; exact (tailGroup n).add_mem (hx n) (hy n)
  neg_mem' := fun {x} hx n => by rw [map_neg]; exact (tailGroup n).neg_mem (hx n)

theorem untouched (n : ℕ) (x : Integral) (h : ∀ i, i < n → winds x i = 0) :
    removeHead n x = x := by
  change x - ∑ i ∈ Finset.range n, winds x i • trace (turn i) = x
  rw [Finset.sum_eq_zero (fun i hi => by rw [h i (Finset.mem_range.mp hi),zero_smul]), sub_zero]

theorem turn_coord (i j : ℕ) : winds (trace (turn i)) j = if j = i then 1 else 0 := by
  split
  · subst j; exact turn_self _
  · exact wind_zero _ _ (turn_other _ _ ‹_›)

theorem turn_prepared (i : ℕ) : trace (turn i) ∈ prepared := by
  intro n
  change trace (turn i) - ∑ j ∈ Finset.range n, winds (trace (turn i)) j • trace (turn j)
    ∈ tailGroup n
  simp only [turn_coord,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_range]
  split
  · rw [sub_self]; exact (tailGroup n).zero_mem
  · rw [sub_zero]; exact ⟨turn i,fun j hj => turn_other i j (by omega),rfl⟩

theorem nested_class (x : ℕ → Integral) (hx : ∀ n, x n ∈ tailGroup n)
    (pr : ∀ n, x n ∈ prepared) (q : ℕ → ℕ) :
    ∃ a : ℕ → Integral, (∀ n, a n ∈ tailGroup n) ∧ (∀ n, a n ∈ prepared) ∧
      ∀ n, a n = x n + q n • a (n+1) := by
  choose p hp he using (show ∀ n, ∃ p, (∀ i, i < n → Silent i p) ∧ trace p = x n from hx)
  let a (n : ℕ) := trace (infiniteLoop p q hp n)
  have ta (n : ℕ) : a n ∈ tailGroup n := ⟨_,limit_quiet p q hp n,rfl⟩
  have eq (n : ℕ) : a n = x n + q n • a (n+1) := (limit_trace p q hp n).trans (by rw [he])
  refine ⟨a,ta,?_,eq⟩
  intro n k
  suffices ∀ d m : ℕ, k ≤ m + d → removeHead k (a m) ∈ tailGroup k from this k n (by omega)
  intro d
  induction d with
  | zero =>
    intro m hm
    rw [untouched k _ (fun i hi => silent_winds (ta m) i (by omega))]
    exact ⟨_,fun i hi => limit_quiet p q hp m i (by omega),rfl⟩
  | succ d ih =>
    intro m hm
    rw [eq m,map_add,map_nsmul]
    exact (tailGroup k).add_mem (pr m k) ((tailGroup k).nsmul_mem
      (ih (m+1) (by omega)) _)

def restricted : prepared →+ Base := winds.comp prepared.subtype

theorem restricted_onto : Function.Surjective restricted := by
  intro b
  let x (i : ℕ) := b i • trace (turn i)
  have t (i : ℕ) : x i ∈ tailGroup i :=
    (tailGroup i).zsmul_mem ⟨turn i,fun j h => turn_other _ _ h.ne,rfl⟩ _
  obtain ⟨a,ta,pa,e⟩ := nested_class x t (fun i => prepared.zsmul_mem (turn_prepared i) _) (fun _ => 1)
  refine ⟨⟨a 0,pa 0⟩,?_⟩
  change winds (a 0) = b
  funext i
  suffices ∀ j ≤ i, winds (a j) i = b i from this 0 (Nat.zero_le _)
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [e i,one_smul,map_add,Pi.add_apply,silent_winds (ta (i+1)) i (by omega)]
    simp [x,map_zsmul,turn_self]
  | of_succ j hj ih =>
    rw [e j,one_smul,map_add,Pi.add_apply,ih]
    simp [x,map_zsmul,turn_coord,show i ≠ j by omega]

theorem restricted_solve (q : ℕ → ℕ) (c : ℕ → restricted.ker) :
    ∃ a : ℕ → prepared, (∀ n, restricted (a n) = 0) ∧
      ∀ n, a n = (c n).val + q n • a (n+1) := by
  let x (n : ℕ) := (c n).val.val
  have hz (n : ℕ) : winds (x n) = 0 := (c n).property
  have ht (n : ℕ) : x n ∈ tailGroup n := by
    rw [← untouched n (x n) (by rw [hz]; exact fun _ _ => rfl)]
    exact (c n).val.property n
  obtain ⟨a,ta,pa,e⟩ := nested_class x ht (fun n => (c n).val.property) q
  refine ⟨fun n => ⟨a n,pa n⟩,?_,fun n => Subtype.ext (e n)⟩
  intro n
  change winds (a n) = 0
  funext i
  suffices ∀ d m : ℕ, i < m + d → winds (a m) i = 0 from this (i+1) n (by omega)
  intro d
  induction d with
  | zero => exact fun m h => silent_winds (ta m) i h
  | succ d ih =>
    intro m h
    rw [e m,map_add,hz,zero_add,map_nsmul,Pi.smul_apply,ih (m+1) (by omega),smul_zero]

theorem geometric_section : Nonempty (Splitting winds) := by
  obtain ⟨s⟩ := ExtensionArgument.additive_section restricted restricted_onto restricted_solve
  exact ⟨⟨prepared.subtype.comp s.val,s.property⟩⟩

theorem winds_onto : Function.Surjective winds := by
  obtain ⟨s⟩ := geometric_section
  exact fun b => ⟨s.val b,s.property b⟩

end AEC.Earring

#print axioms AEC.Earring.tailGroup
#print axioms AEC.Earring.silent_winds
#print axioms AEC.Earring.removeHead
#print axioms AEC.Earring.prepared
#print axioms AEC.Earring.untouched
#print axioms AEC.Earring.turn_coord
#print axioms AEC.Earring.turn_prepared
#print axioms AEC.Earring.nested_class
#print axioms AEC.Earring.restricted
#print axioms AEC.Earring.restricted_onto
#print axioms AEC.Earring.restricted_solve
#print axioms AEC.Earring.geometric_section
#print axioms AEC.Earring.winds_onto
