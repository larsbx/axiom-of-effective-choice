import Quantitative
import Mathlib.Data.Finite.Perm

/-! Independent exactly-one pairs in a CNF. The original variables are left fixed. -/
set_option warningAsError true

namespace AEC.Complexity.SAT

open MulAction Quantitative

abbrev Literal (V : Type) := V × Bool
abbrev CNF (V : Type) := List (List (Literal V))

def Satisfies {V : Type} (F : CNF V) (a : V → Bool) : Prop :=
  ∀ c ∈ F, ∃ l ∈ c, a l.1 = l.2

def check {V : Type} (F : CNF V) (a : V → Bool) : Bool :=
  F.all fun c => c.any fun l => a l.1 == l.2

theorem check_iff {V : Type} (F : CNF V) (a : V → Bool) :
    check F a = true ↔ Satisfies F a := by
  simp [check, Satisfies, List.all_eq_true, List.any_eq_true]

abbrev Model {V : Type} (F : CNF V) := {a : V → Bool // Satisfies F a}

variable {V : Type}

/-- Each fresh variable identifies its pair and its position in that pair. -/
abbrev PaddedVar (V : Type) (k : ℕ) := V ⊕ (Fin k × Bool)

def pairClause (k : ℕ) (i : Fin k) (sign : Bool) : List (Literal (PaddedVar V k)) :=
  [(.inr (i, false), sign), (.inr (i, true), sign)]

def pad (F : CNF V) (k : ℕ) : CNF (PaddedVar V k) :=
  (F.map (List.map fun l => (Sum.inl l.1, l.2))) ++
    List.ofFn (fun i => pairClause k i true) ++ List.ofFn (fun i => pairClause k i false)

theorem pad_length (F : CNF V) (k : ℕ) : (pad F k).length = F.length + 2 * k := by
  simp [pad]
  omega

theorem satisfies_pad_iff (F : CNF V) (k : ℕ) (a : PaddedVar V k → Bool) :
    Satisfies (pad F k) a ↔
      Satisfies F (fun v => a (.inl v)) ∧ ∀ i, a (.inr (i, true)) = !(a (.inr (i, false))) := by
  have clauses :
      Satisfies (pad F k) a ↔ Satisfies F (fun v => a (.inl v)) ∧
        (∀ i : Fin k, a (.inr (i, false)) = true ∨ a (.inr (i, true)) = true) ∧
        (∀ i : Fin k, a (.inr (i, false)) = false ∨ a (.inr (i, true)) = false) := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        obtain ⟨lit, hl, he⟩ := h (c.map fun l => (Sum.inl l.1, l.2)) (by
          simp only [pad, List.mem_append]
          exact Or.inl (Or.inl (List.mem_map_of_mem hc)))
        have hm : ∃ l : Literal V, l ∈ c ∧ (Sum.inl l.1, l.2) = lit := List.mem_map.mp hl
        obtain ⟨src, hsrc, eq⟩ := hm
        rw [← eq] at he
        exact ⟨src, hsrc, he⟩
      · intro i
        simpa [pairClause] using h (pairClause k i true)
          (by simp [pad, List.mem_ofFn])
      · intro i
        simpa [pairClause] using h (pairClause k i false)
          (by simp [pad, List.mem_ofFn])
    · rintro ⟨old, pos, neg⟩ c hc
      simp only [pad, List.mem_append, List.mem_map, List.mem_ofFn] at hc
      rcases hc with (⟨c, hc, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · obtain ⟨l, hl, he⟩ := old c hc
        exact ⟨_, List.mem_map_of_mem hl, he⟩
      · simpa [pairClause] using pos i
      · simpa [pairClause] using neg i
  rw [clauses]
  constructor
  · rintro ⟨old, pos, neg⟩
    refine ⟨old, fun i => ?_⟩
    specialize pos i
    specialize neg i
    cases h₁ : a (.inr (i, false)) <;> cases h₂ : a (.inr (i, true)) <;>
      simp_all
  · rintro ⟨old, h⟩
    refine ⟨old, fun i => ?_, fun i => ?_⟩ <;>
      rw [h i] <;> cases a (.inr (i, false)) <;> simp

def modelEquiv (F : CNF V) (k : ℕ) : Model (pad F k) ≃ Model F × (Fin k → Bool) where
  toFun a := (⟨fun v => a.1 (.inl v), ((satisfies_pad_iff F k a.1).mp a.2).1⟩,
    fun i => a.1 (.inr (i, false)))
  invFun p :=
    ⟨Sum.elim p.1.1 (fun (i, side) => if side then !(p.2 i) else p.2 i),
      (satisfies_pad_iff F k _).mpr ⟨p.1.2, by intro i; rfl⟩⟩
  left_inv a := by
    apply Subtype.ext
    funext v
    rcases v with v | ⟨i, side⟩
    · rfl
    · cases side
      · rfl
      · exact (((satisfies_pad_iff F k a.1).mp a.2).2 i).symm
  right_inv _ := rfl

theorem sat_pad_iff (F : CNF V) (k : ℕ) : Nonempty (Model (pad F k)) ↔ Nonempty (Model F) :=
  ⟨fun ⟨a⟩ => ⟨(modelEquiv F k a).1⟩, fun ⟨a⟩ => ⟨(modelEquiv F k).symm (a, fun _ => false)⟩⟩

abbrev Swaps (k : ℕ) := Fin k → Equiv.Perm Bool

private def permuteOrientation {F : CNF V} {k : ℕ} (g : Swaps k)
    (a : Model F × (Fin k → Bool)) : Model F × (Fin k → Bool) :=
  (a.1, fun i => g i (a.2 i))

/-- The coordinate permutation exchanges the positions in its own pair. -/
instance modelAction (F : CNF V) (k : ℕ) : MulAction (Swaps k) (Model (pad F k)) where
  smul g a := (modelEquiv F k).symm (permuteOrientation g (modelEquiv F k a))
  one_smul a := (modelEquiv F k).symm_apply_apply a
  mul_smul g h a := by
    change (modelEquiv F k).symm (permuteOrientation (g * h) (modelEquiv F k a)) =
      (modelEquiv F k).symm (permuteOrientation g (modelEquiv F k ((modelEquiv F k).symm
        (permuteOrientation h (modelEquiv F k a)))))
    rw [Equiv.apply_symm_apply]
    rfl

theorem relabel_old (F : CNF V) (k : ℕ) (g : Swaps k) (a : Model (pad F k)) (v : V) :
    (g • a).1 (.inl v) = a.1 (.inl v) := rfl

/-- The action of a coordinate transposition is the precomposition action on the two variables. -/
theorem relabel_pair (F : CNF V) (k : ℕ) (g : Swaps k) (a : Model (pad F k))
    (i : Fin k) (side : Bool) :
    (g • a).1 (.inr (i, side)) = a.1 (.inr (i, (g i).symm side)) := by
  have h := ((satisfies_pad_iff F k a.1).mp a.2).2 i
  let choice := a.1 (.inr (i, false))
  have value (s : Bool) : a.1 (.inr (i, s)) = (if choice = s then false else true) := by
    cases s <;> cases e : choice <;> simp_all [choice]
  change (if side then !(g i choice) else g i choice) = _
  calc
    _ = (if g i choice = side then false else true) := by cases side <;> cases g i choice <;> decide
    _ = a.1 (.inr (i, (g i).symm side)) := by
      simp only [value, ← (g i).eq_symm_apply]

def orbitEquiv (F : CNF V) (k : ℕ) (a : Model (pad F k)) :
    orbit (Swaps k) a ≃ (Fin k → Bool) where
  toFun y := (modelEquiv F k y.1).2
  invFun b := ⟨(modelEquiv F k).symm ((modelEquiv F k a).1, b), by
    refine ⟨fun i => Equiv.swap ((modelEquiv F k a).2 i) (b i), ?_⟩
    change (modelEquiv F k).symm (_, _) = _
    simp only [Equiv.swap_apply_left]⟩
  left_inv y := by
    apply Subtype.ext
    obtain ⟨g, hg⟩ := y.2
    have h : (modelEquiv F k y.1).1 = (modelEquiv F k a).1 := by
      rw [← hg]
      change ((modelEquiv F k) ((modelEquiv F k).symm
        (permuteOrientation g (modelEquiv F k a)))).1 = _
      simp [permuteOrientation]
    change (modelEquiv F k).symm ((modelEquiv F k a).1, (modelEquiv F k y.1).2) = y.1
    rw [← h, Prod.eta, Equiv.symm_apply_apply]
  right_inv b := congrArg Prod.snd ((modelEquiv F k).apply_symm_apply _)

theorem orbit_card (F : CNF V) (k : ℕ) (a : Model (pad F k)) :
    Nat.card (orbit (Swaps k) a) = 2 ^ k := by
  simp [Nat.card_congr (orbitEquiv F k a), Nat.card_eq_fintype_card]

/-- Only a single old model is needed. The space of old models need not be finite. -/
theorem mark_budget_iff (F : CNF V) (k b : ℕ) (h : Nonempty (Model F)) :
    EncodableAt (Swaps k) (Model (pad F k)) b ↔ k ≤ b := by
  rw [encodable_iff, ← Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  constructor
  · rintro ⟨M, act, decode, ⟨m⟩, finite, size, equivariant⟩
    let orbitImage : orbit (Swaps k) m → orbit (Swaps k) (decode m) := fun y =>
      ⟨decode y.1, by
        obtain ⟨g, hg⟩ := y.2
        exact ⟨g, (equivariant g m).symm.trans (congrArg decode hg)⟩⟩
    have onto : Function.Surjective orbitImage := by
      intro y
      obtain ⟨g, hg⟩ := y.2
      exact ⟨⟨g • m, ⟨g, rfl⟩⟩, Subtype.ext ((equivariant g m).trans hg)⟩
    calc
      2 ^ k = Nat.card (orbit (Swaps k) (decode m)) := (orbit_card F k _).symm
      _ ≤ Nat.card (orbit (Swaps k) m) := Nat.card_le_card_of_surjective orbitImage onto
      _ ≤ Nat.card M := Nat.card_le_card_of_injective _ Subtype.val_injective
      _ ≤ 2 ^ b := size
  · intro bound
    obtain ⟨a⟩ := (sat_pad_iff F k).mpr h
    let O := orbit (Swaps k) a
    let : Finite O := Finite.of_equiv _ (orbitEquiv F k a).symm
    exact ⟨O, inferInstance, Subtype.val, ⟨⟨a, mem_orbit_self a⟩⟩, inferInstance,
      (orbit_card F k a).le.trans bound, fun _ _ => rfl⟩

end AEC.Complexity.SAT

#print axioms AEC.Complexity.SAT.Satisfies
#print axioms AEC.Complexity.SAT.check
#print axioms AEC.Complexity.SAT.check_iff
#print axioms AEC.Complexity.SAT.pairClause
#print axioms AEC.Complexity.SAT.pad
#print axioms AEC.Complexity.SAT.pad_length
#print axioms AEC.Complexity.SAT.satisfies_pad_iff
#print axioms AEC.Complexity.SAT.modelEquiv
#print axioms AEC.Complexity.SAT.sat_pad_iff
#print axioms AEC.Complexity.SAT.modelAction
#print axioms AEC.Complexity.SAT.relabel_old
#print axioms AEC.Complexity.SAT.relabel_pair
#print axioms AEC.Complexity.SAT.orbitEquiv
#print axioms AEC.Complexity.SAT.orbit_card
#print axioms AEC.Complexity.SAT.mark_budget_iff
