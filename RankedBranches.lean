import Authorized
import Mathlib.Data.Finite.Perm

/-! The directed graph with edges source → branch i → target and no other edges. -/
set_option warningAsError true

namespace AEC.Complexity.Branches

open MulAction Quantitative Authorized

inductive Vertex (m : ℕ)
  | source
  | branch (i : Fin m)
  | target

inductive Edge (m : ℕ) : Vertex m → Vertex m → Type
  | enter (i : Fin m) : Edge m .source (.branch i)
  | exit (i : Fin m) : Edge m (.branch i) .target

inductive Walk (m : ℕ) : Vertex m → Vertex m → Type
  | nil (v : Vertex m) : Walk m v v
  | step {u v w : Vertex m} (edge : Edge m u v) (tail : Walk m v w) : Walk m u w

abbrev Path (m : ℕ) := Walk m .source .target

def path {m : ℕ} (i : Fin m) : Path m :=
  .step (.enter i) (.step (.exit i) (.nil _))

def pathIndex {m : ℕ} : Path m → Fin m
  | .step (.enter i) _ => i

def pathEquiv (m : ℕ) : Fin m ≃ Path m where
  toFun := path
  invFun := pathIndex
  left_inv _ := rfl
  right_inv p := by
    cases p with
    | step edge tail =>
      cases edge with
      | enter i =>
        cases tail with
        | step edge tail =>
          cases edge
          cases tail with
          | nil => rfl
          | step edge _ => cases edge

abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)

variable (m : ℕ)

instance pathAction : MulAction (Perm m) (Path m) where
  smul g p := path (g (pathIndex p))
  one_smul := (pathEquiv m).right_inv
  mul_smul _ _ _ := rfl

instance vertexAction : MulAction (Perm m) (Vertex m) where
  smul g
    | .source => .source
    | .target => .target
    | .branch i => .branch (g i)
  one_smul := by rintro (_ | i | _) <;> rfl
  mul_smul := by rintro _ _ (_ | i | _) <;> rfl

instance finitePaths : Finite (Path m) := Finite.of_equiv _ (pathEquiv m)

instance finiteVertices : Finite (Vertex m) := by
  let encode : Vertex m → Unit ⊕ (Fin m ⊕ Unit)
    | .source => .inl ()
    | .branch i => .inr (.inl i)
    | .target => .inr (.inr ())
  exact Finite.of_injective encode (by rintro (_ | i | _) (_ | j | _) h <;> simp_all [encode])

instance transitivePaths : IsPretransitive (Perm m) (Path m) where
  exists_smul_eq x y := by
    refine ⟨Equiv.swap (pathIndex x) (pathIndex y), ?_⟩
    change path (Equiv.swap (pathIndex x) (pathIndex y) (pathIndex x)) = y
    rw [Equiv.swap_apply_left]
    exact (pathEquiv m).right_inv y

theorem reachable_iff : Nonempty (Path m) ↔ 0 < m :=
  ⟨fun ⟨p⟩ => (pathIndex p).pos, fun h => ⟨path ⟨0, h⟩⟩⟩

variable [NeZero m]

instance somePath : Nonempty (Path m) := ⟨path (0 : Fin m)⟩

omit [NeZero m] in
/-- The affirmative verdict is a one-element output space. -/
theorem verdict_bits : bits (Perm m) Unit = 0 := by
  exact (zero_bits_iff _ _).mpr ⟨(), fun _ => rfl⟩

theorem unrestricted_bits : bits (Perm m) (Path m) = Nat.clog 2 m := by
  rw [bits, transitive_marks, ← Nat.card_congr (pathEquiv m), Nat.card_fin]

/-- The supplier can name any branch. -/
def names : Scheme (Perm m) :=
  ⟨Fin m, inferInstance, inferInstance, inferInstance⟩

/-- The supplier specifies an ordering as a bijection from slots to branches.
Relabeling acts on the branches, which is left multiplication. -/
def rankings : Scheme (Perm m) :=
  ⟨Perm m, inferInstance, inferInstance, inferInstance⟩

/-- The supplier can mark any vertex, including either endpoint. -/
def vertices : Scheme (Perm m) :=
  ⟨Vertex m, inferInstance, inferInstance, ⟨.source⟩⟩

omit [NeZero m] in
private theorem single_scheme (S : Scheme (Perm m)) (decode : S.Mark → Path m)
    (equivariant : ∀ (g : Perm m) v, decode (g • v) = g • decode v) :
    IsLeast (Sizes (Path m) ({S} : Set (Scheme (Perm m)))) (Nat.card S.Mark) := by
  refine ⟨⟨S, rfl, (decoder_iff _ _ _).mp ⟨decode, equivariant⟩, rfl⟩, ?_⟩
  rintro _ ⟨T, hT, _, rfl⟩
  have eq : T = S := hT
  subst T
  rfl

theorem naming_cost : IsLeast (Sizes (Path m) ({names m} : Set (Scheme (Perm m)))) m := by
  have h := single_scheme m (names m) path (fun _ _ => rfl)
  simpa [names, Nat.card_fin] using h

theorem ranking_cost :
    IsLeast (Sizes (Path m) ({rankings m} : Set (Scheme (Perm m)))) m.factorial := by
  have h := single_scheme m (rankings m) (fun r => path ((show Perm m from r) 0)) (fun _ _ => rfl)
  change IsLeast _ (Nat.card (Perm m)) at h
  rwa [Nat.card_perm, Nat.card_fin] at h

theorem naming_budget_iff (b : ℕ) :
    Fits (Path m) ({names m} : Set (Scheme (Perm m))) b ↔ Nat.clog 2 m ≤ b :=
  Authorized.minimum_bits _ _ (naming_cost m) b

theorem ranking_budget_iff (b : ℕ) :
    Fits (Path m) ({rankings m} : Set (Scheme (Perm m))) b ↔ Nat.clog 2 m.factorial ≤ b :=
  Authorized.minimum_bits _ _ (ranking_cost m) b

theorem vertex_mark_blocks (hm : 1 < m) (b : ℕ) :
    ¬ Fits (Path m) ({vertices m} : Set (Scheme (Perm m))) b := by
  apply (impossible_iff _ _).mpr _ b
  rintro S hS
  have eq : S = vertices m := hS
  subst S
  refine ⟨(Vertex.source : Vertex m), fun p h => ?_⟩
  have fixed : ∀ g : Perm m, g • p = p :=
    fun g => mem_stabilizer_iff.mp (h (mem_stabilizer_iff.mpr rfl))
  have zero := (zero_bits_iff (Perm m) (Path m)).mpr ⟨p, fixed⟩
  rw [unrestricted_bits] at zero
  exact (Nat.clog_pos (by decide : 1 < 2) hm).ne' zero

theorem four_branch_control :
    Fits (Path 4) ({names 4} : Set (Scheme (Perm 4))) 2 ∧
      ¬ Fits (Path 4) ({rankings 4} : Set (Scheme (Perm 4))) 4 ∧
      Fits (Path 4) ({rankings 4} : Set (Scheme (Perm 4))) 5 ∧
      ¬ Fits (Path 4) ({vertices 4} : Set (Scheme (Perm 4))) 5 := by
  rw [naming_budget_iff, ranking_budget_iff, ranking_budget_iff]
  exact ⟨by decide, by decide, by decide, vertex_mark_blocks 4 (by decide) 5⟩

end AEC.Complexity.Branches

#print axioms AEC.Complexity.Branches.Vertex
#print axioms AEC.Complexity.Branches.Edge
#print axioms AEC.Complexity.Branches.Walk
#print axioms AEC.Complexity.Branches.path
#print axioms AEC.Complexity.Branches.pathIndex
#print axioms AEC.Complexity.Branches.pathEquiv
#print axioms AEC.Complexity.Branches.pathAction
#print axioms AEC.Complexity.Branches.vertexAction
#print axioms AEC.Complexity.Branches.finitePaths
#print axioms AEC.Complexity.Branches.finiteVertices
#print axioms AEC.Complexity.Branches.transitivePaths
#print axioms AEC.Complexity.Branches.reachable_iff
#print axioms AEC.Complexity.Branches.somePath
#print axioms AEC.Complexity.Branches.verdict_bits
#print axioms AEC.Complexity.Branches.unrestricted_bits
#print axioms AEC.Complexity.Branches.names
#print axioms AEC.Complexity.Branches.rankings
#print axioms AEC.Complexity.Branches.vertices
#print axioms AEC.Complexity.Branches.naming_cost
#print axioms AEC.Complexity.Branches.ranking_cost
#print axioms AEC.Complexity.Branches.naming_budget_iff
#print axioms AEC.Complexity.Branches.ranking_budget_iff
#print axioms AEC.Complexity.Branches.vertex_mark_blocks
#print axioms AEC.Complexity.Branches.four_branch_control
