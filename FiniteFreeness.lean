import TurnLift

/-! Finite words act faithfully on sheets once the alphabet contains
all the letters occurring in the words under comparison. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Bouquet
open Wild Traversal

theorem travel_letter {s : Alphabet} {i : ℕ} (hi : i ∈ s) (b : Bool) (v : Sheet) :
    travel s (interpret (FreeGroup.mk [(i,b)])) (point s v) =
      point s (v * FreeGroup.mk [(i,b)]) := by
  cases b with
  | true =>
    rw [FreeGroup.mk_eq_of,interpret,FreeGroup.lift_apply_of]
    exact travel_turn hi v
  | false =>
    rw [FreeGroup.mk_eq_inv_of,map_inv,interpret,FreeGroup.lift_apply_of]
    have h := travel_turn hi (v * (FreeGroup.of i)⁻¹)
    rw [inv_mul_cancel_right] at h
    rw [← h,← travel_mul,mul_inv_cancel,travel_one]

theorem travel_list {s : Alphabet} (l : Letters) (h : ∀ x ∈ l, x.1 ∈ s) (v : Sheet) :
    travel s (interpret (FreeGroup.mk l)) (point s v) = point s (v * FreeGroup.mk l) := by
  induction l generalizing v with
  | nil =>
    change travel s (interpret 1) _ = point s (v * 1)
    rw [map_one,travel_one,mul_one]
  | cons x l ih =>
    have e : FreeGroup.mk (x::l) = FreeGroup.mk [x] * FreeGroup.mk l := rfl
    rw [e,map_mul,travel_mul,travel_letter (h x (by simp)) x.2,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),mul_assoc]

theorem free : Function.Injective interpret := by
  intro x y e
  obtain ⟨l,rfl⟩ := Quot.exists_rep x
  obtain ⟨m,rfl⟩ := Quot.exists_rep y
  let s := (l.map Prod.fst ++ m.map Prod.fst).toFinset
  have hl : ∀ a ∈ l, a.1 ∈ s := fun _ ha =>
    List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem ha))
  have hm : ∀ a ∈ m, a.1 ∈ s := fun _ ha =>
    List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem ha))
  change interpret (FreeGroup.mk l) = interpret (FreeGroup.mk m) at e
  have h := travel_list l hl 1
  rw [e,travel_list m hm,one_mul,one_mul] at h
  exact point_injective s h.symm

end AEC.Earring.Bouquet

#print axioms AEC.Earring.Bouquet.travel_letter
#print axioms AEC.Earring.Bouquet.travel_list
#print axioms AEC.Earring.Bouquet.free
