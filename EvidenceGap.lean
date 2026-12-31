import Quantitative

/-! One realized answer with n interchangeable pieces of accepted evidence. -/
set_option warningAsError true

namespace AEC.Quantitative.Gap
open Symmetry

def problem (n : ℕ) : Problem.{0,0,0} where
  Code := Unit
  WF _ := True
  Witness _ := Unit
  Eligible _ _ := True
  Forbidden _ _ := False
  Evidence _ _ := Fin n
  verify _ _ _ := true
  verify_sound _ _ _ _ := ⟨True.intro, id⟩

variable (n : ℕ)
def input : (problem n).Input := ⟨(), trivial⟩
abbrev Pairs := Fiber (problem n) (input n)
abbrev Answers := Realized (problem n) (input n)
abbrev Sym := Equiv.Perm (Pairs n)

def evidenceEquiv : Pairs n ≃ Fin n where
  toFun x := x.2.evidence
  invFun i := ⟨(), ⟨i, rfl⟩⟩
  left_inv := by rintro ⟨⟨⟩, ⟨i, _⟩⟩; rfl
  right_inv _ := rfl

/-- Each permutation of accepted pairs gives an actual AEC self-equivalence. -/
def transport (g : Sym n) : CertifiedEquiv (problem n) (input n) (input n) where
  witness := Univalence.TypeEquiv.refl _
  certified := ⟨g, g.symm, g.left_inv, g.right_inv⟩
  projects _ := Subsingleton.elim (α := Unit) _ _

instance finitePairs : Finite (Pairs n) := Finite.of_equiv _ (evidenceEquiv n).symm

instance onlyAnswer : Subsingleton (Answers n) :=
  ⟨fun _ _ => Subtype.ext (Subsingleton.elim (α := Unit) _ _)⟩

instance answerAction : MulAction (Sym n) (Answers n) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem projects (g : Sym n) (x : Pairs n) : forget (g • x) = g • forget x :=
  Subsingleton.elim _ _

variable [NeZero n]

instance somePair : Nonempty (Pairs n) := ⟨(evidenceEquiv n).symm 0⟩
instance someAnswer : Nonempty (Answers n) := ⟨forget ((evidenceEquiv n).symm 0)⟩

theorem exact_costs :
    bits (Sym n) (Answers n) = 0 ∧
    marks (Sym n) (Pairs n) = n ∧
    bits (Sym n) (Pairs n) = Nat.clog 2 n := by
  have h : marks (Sym n) (Pairs n) = n :=
    (transitive_marks _ _).trans ((Nat.card_congr (evidenceEquiv n)).trans (Nat.card_fin n))
  refine ⟨(zero_bits_iff _ _).mpr ⟨forget ((evidenceEquiv n).symm 0), fun _ => rfl⟩, h, ?_⟩
  rw [bits, h]

/-- The difference in minimum fixed widths realizes every natural number. -/
theorem exact_gap (k : ℕ) :
    bits (Sym (2^k)) (Pairs (2^k)) - bits (Sym (2^k)) (Answers (2^k)) = k := by
  obtain ⟨a, _, c⟩ := exact_costs (2^k)
  rw [a, c, Nat.sub_zero, Nat.clog_pow _ _ (by decide)]

theorem unbounded_gap (b : ℕ) :
    ∃ (m : ℕ) (_ : NeZero m), EncodableAt (Sym m) (Answers m) 0 ∧
      ¬ EncodableAt (Sym m) (Pairs m) b := by
  refine ⟨2^(b+1), inferInstance, ?_⟩
  rw [minimum_bits, minimum_bits]
  have a := (exact_costs (2^(b+1))).1
  have h := exact_gap (b+1)
  omega

/-- Three certificates force rounding up, even though one word goes unused. -/
theorem three_control :
    EncodableAt (Sym 3) (Pairs 3) 2 ∧ ¬ EncodableAt (Sym 3) (Pairs 3) 1 := by
  rw [encodable_iff, encodable_iff, minimum_marks, minimum_marks, (exact_costs 3).2.1]
  decide

end AEC.Quantitative.Gap

#print axioms AEC.Quantitative.Gap.problem
#print axioms AEC.Quantitative.Gap.input
#print axioms AEC.Quantitative.Gap.Pairs
#print axioms AEC.Quantitative.Gap.Answers
#print axioms AEC.Quantitative.Gap.Sym
#print axioms AEC.Quantitative.Gap.evidenceEquiv
#print axioms AEC.Quantitative.Gap.transport
#print axioms AEC.Quantitative.Gap.finitePairs
#print axioms AEC.Quantitative.Gap.onlyAnswer
#print axioms AEC.Quantitative.Gap.answerAction
#print axioms AEC.Quantitative.Gap.projects
#print axioms AEC.Quantitative.Gap.somePair
#print axioms AEC.Quantitative.Gap.someAnswer
#print axioms AEC.Quantitative.Gap.exact_costs
#print axioms AEC.Quantitative.Gap.exact_gap
#print axioms AEC.Quantitative.Gap.unbounded_gap
#print axioms AEC.Quantitative.Gap.three_control
