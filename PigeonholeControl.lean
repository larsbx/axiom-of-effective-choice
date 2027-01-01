import SATPadding

/-! The same pigeonhole CNF is the input to both proof formats. -/
set_option warningAsError true

namespace AEC.Complexity.Pigeonhole

open SAT

abbrev Var (n : ℕ) := Fin (n + 1) × Fin n

def pigeonClause (n : ℕ) (p : Fin (n + 1)) : List (Literal (Var n)) :=
  List.ofFn fun h => ((p, h), true)

def collisionClause (n : ℕ) (p q : Fin (n + 1)) (h : Fin n) : List (Literal (Var n)) :=
  [((p, h), false), ((q, h), false)]

/-- One positive clause per pigeon and one negative clause per hole and unordered pair. -/
def formula (n : ℕ) : CNF (Var n) :=
  List.ofFn (pigeonClause n) ++
    (List.finRange (n + 1)).flatMap fun p =>
      (List.finRange (n + 1)).flatMap fun q =>
        if p < q then List.ofFn (collisionClause n p q) else []

theorem pigeon_mem (n : ℕ) (p : Fin (n + 1)) : pigeonClause n p ∈ formula n := by
  exact List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨p, rfl⟩))

theorem collision_mem (n : ℕ) (p q : Fin (n + 1)) (hpq : p < q) (h : Fin n) :
    collisionClause n p q h ∈ formula n := by
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨p, by simp, List.mem_flatMap.mpr ⟨q, by simp, ?_⟩⟩
  simp [hpq, List.mem_ofFn]

/-- The CNF encodes the negation of the totality-implies-collision tautology. -/
theorem satisfies_formula_iff (n : ℕ) (a : Var n → Bool) :
    Satisfies (formula n) a ↔
      (∀ p, ∃ h, a (p, h) = true) ∧
        ¬ (∃ p q, p < q ∧ ∃ h, a (p, h) = true ∧ a (q, h) = true) := by
  constructor
  · intro sat
    refine ⟨fun p => ?_, ?_⟩
    · obtain ⟨_, hl, hv⟩ := sat _ (pigeon_mem n p)
      obtain ⟨h, rfl⟩ := List.mem_ofFn.mp hl
      exact ⟨h, hv⟩
    · rintro ⟨p, q, hpq, h, hp, hq⟩
      obtain ⟨_, hl, hv⟩ := sat _ (collision_mem n p q hpq h)
      simp only [collisionClause, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simp [hp] at hv
      · simp [hq] at hv
  · rintro ⟨total, noCollision⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc
      obtain ⟨h, hh⟩ := total p
      exact ⟨_, List.mem_ofFn.mpr ⟨h, rfl⟩, hh⟩
    · obtain ⟨p, _, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨q, _, hc⟩ := List.mem_flatMap.mp hc
      split at hc
      next hpq =>
        obtain ⟨h, rfl⟩ := List.mem_ofFn.mp hc
        cases hp : a (p, h)
        · exact ⟨_, List.mem_cons_self, hp⟩
        · cases hq : a (q, h)
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hq⟩
          · exact (noCollision ⟨p, q, hpq, h, hp, hq⟩).elim
      next => simp at hc

theorem unsatisfiable (n : ℕ) : ¬ Nonempty (Model (formula n)) := by
  rintro ⟨⟨a, sat⟩⟩
  obtain ⟨total, noCollision⟩ := (satisfies_formula_iff n a).mp sat
  choose place placed using total
  have distinct (p q : Fin (n + 1)) (hpq : p < q) : place p ≠ place q := by
    intro eq
    exact noCollision ⟨p, q, hpq, place p, placed p, eq ▸ placed q⟩
  have injective : Function.Injective place := by
    intro p q eq
    rcases lt_trichotomy p q with h | rfl | h
    · exact (distinct p q h eq).elim
    · rfl
    · exact (distinct q p h eq.symm).elim
  have size := Fintype.card_le_of_injective place injective
  simp at size

/-- A head-pivot resolution inference, sufficient to check the small trace below. -/
theorem resolve_mem_sound {V : Type} {a : V → Bool} {pivot : V}
    {left right : List (Literal V)}
    (l : ∃ lit ∈ (pivot, true) :: left, a lit.1 = lit.2)
    (r : ∃ lit ∈ (pivot, false) :: right, a lit.1 = lit.2) :
    ∃ lit ∈ left ++ right, a lit.1 = lit.2 := by
  obtain ⟨x, hx, hax⟩ := l
  obtain ⟨y, hy, hay⟩ := r
  rcases List.mem_cons.mp hx with rfl | hx
  · rcases List.mem_cons.mp hy with rfl | hy
    · cases hax.symm.trans hay
    · exact ⟨y, List.mem_append_right _ hy, hay⟩
  · exact ⟨x, List.mem_append_left _ hx, hax⟩

/-- Resolve the two-pigeon, one-hole CNF in two pivot steps. -/
theorem resolution_control : ¬ Nonempty (Model (formula 1)) := by
  rintro ⟨⟨a, sat⟩⟩
  let p : Var 1 := (0, 0)
  let q : Var 1 := (1, 0)
  have hp : ∃ lit ∈ ([(p, true)] : List (Literal (Var 1))), a lit.1 = lit.2 :=
    sat _ (pigeon_mem 1 0)
  have hq : ∃ lit ∈ ([(q, true)] : List (Literal (Var 1))), a lit.1 = lit.2 :=
    sat _ (pigeon_mem 1 1)
  have hcollision : ∃ lit ∈ ([(p, false), (q, false)] : List (Literal (Var 1))),
      a lit.1 = lit.2 :=
    sat _ (collision_mem 1 0 1 (by decide) 0)
  have hneg : ∃ lit ∈ ([(q, false)] : List (Literal (Var 1))), a lit.1 = lit.2 :=
    resolve_mem_sound (left := []) (right := [(q, false)]) hp hcollision
  obtain ⟨_, h, _⟩ := resolve_mem_sound (left := []) (right := []) hq hneg
  simp at h

/-- A proof format determines which evidence is accepted and how its length is measured. -/
structure RefutationFormat where
  Evidence : Type
  verify : ℕ → Evidence → Bool
  length : Evidence → ℕ
  sound : ∀ n e, verify n e = true → ¬ Nonempty (Model (formula n))

def Fits (S : RefutationFormat) (n budget : ℕ) : Prop :=
  ∃ e, S.verify n e = true ∧ S.length e ≤ budget

/-- At any common budget bracketed by the evidence bounds, the two formats
make different admission decisions for the very same CNF. The published
asymptotic Frege upper and resolution lower bounds enter as hypotheses. -/
theorem comparison_at_budget (frege resolution : RefutationFormat) (n budget lower : ℕ)
    (upper : Fits frege n budget) (gap : budget < lower)
    (bound : ∀ e, resolution.verify n e = true → lower ≤ resolution.length e) :
    Fits frege n budget ∧ ¬ Fits resolution n budget := by
  refine ⟨upper, ?_⟩
  rintro ⟨e, accepted, small⟩
  exact (not_le_of_gt gap) ((bound e accepted).trans small)

end AEC.Complexity.Pigeonhole

#print axioms AEC.Complexity.Pigeonhole.pigeonClause
#print axioms AEC.Complexity.Pigeonhole.collisionClause
#print axioms AEC.Complexity.Pigeonhole.formula
#print axioms AEC.Complexity.Pigeonhole.pigeon_mem
#print axioms AEC.Complexity.Pigeonhole.collision_mem
#print axioms AEC.Complexity.Pigeonhole.satisfies_formula_iff
#print axioms AEC.Complexity.Pigeonhole.unsatisfiable
#print axioms AEC.Complexity.Pigeonhole.resolve_mem_sound
#print axioms AEC.Complexity.Pigeonhole.resolution_control
#print axioms AEC.Complexity.Pigeonhole.RefutationFormat
#print axioms AEC.Complexity.Pigeonhole.Fits
#print axioms AEC.Complexity.Pigeonhole.comparison_at_budget
