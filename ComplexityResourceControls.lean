import ComplexityResources
import PigeonholeControl

/-! Controls for uniformity, advice scope and proof-length accounting. -/
set_option warningAsError true

namespace AEC.Complexity.ResourceControls

open Symmetry

def bitProblem : Problem where
  Code := Bool
  WF _ := True
  Witness _ := Bool
  Eligible x b := b = x.1
  Forbidden _ _ := False
  Evidence _ _ := Unit
  verify x b _ := b == x.1
  verify_sound _ _ _ h := ⟨beq_iff_eq.mp h, id⟩

def bitInput (b : Bool) : bitProblem.Input := ⟨b, trivial⟩

def bitPair (x : bitProblem.Input) : Fiber bitProblem x :=
  ⟨x.1, ⟨(), by
    change ((x.1 : Bool) == (x.1 : Bool)) = true
    exact beq_self_eq_true (x.1 : Bool)⟩⟩

def bitEncoding (size : Bool → ℕ) : Encoding bitProblem where
  size x := size x.1
  witnessLength _ _ := 1
  evidenceLength _ _ := 0
  verifyTime _ _ := 1

def bitEvidence : EvidenceBudget := ⟨fun _ => 1, fun _ => 0, fun _ => 1⟩
def bitProduction : ProductionBudget := ⟨fun _ => 1, fun _ => 0⟩

/-- The model contains only the two constant-output programs. -/
def constantMachine : Machine bitProblem where
  Program := Bool
  run bit _ := ⟨some ⟨bit, ()⟩, 1, 0⟩

theorem bit_pointwise (size : Bool → ℕ) : Pointwise (bitEncoding size) bitEvidence :=
  fun x => ⟨bitPair x, le_rfl, le_rfl, le_rfl⟩

/-- The supplied description may depend on size, so it works here when
the size index distinguishes the two inputs. -/
def bitAdvice : ByLength (bitEncoding Bool.toNat) constantMachine bitEvidence bitProduction
    (fun _ => 1) (fun _ => 1) where
  programAt n := decide (0 < n)
  description _ := le_rfl
  pair := bitPair
  emits x := by obtain ⟨b, _⟩ := x; cases b <;> rfl
  production _ := ⟨le_rfl, le_rfl⟩
  evidence _ := ⟨le_rfl, le_rfl, le_rfl⟩

private theorem wrongBit (p b : Bool) (h : p ≠ b) (z : Fiber bitProblem (bitInput b)) :
    (constantMachine.run p (bitInput b)).output ≠ some (proposal z) := by
  intro eq
  have hp := congrArg (Option.map Sigma.fst) eq
  change some p = some z.1 at hp
  exact h ((Option.some.inj hp).trans z.2.sound.1)

private theorem blocked (p : constantMachine.Program) :
    (∀ z : Fiber bitProblem (bitInput false),
      (constantMachine.run p (bitInput false)).output ≠ some (proposal z)) ∨
    (∀ z : Fiber bitProblem (bitInput true),
      (constantMachine.run p (bitInput true)).output ≠ some (proposal z)) := by
  cases p with
  | false => exact Or.inr (wrongBit false true (by decide))
  | true => exact Or.inl (wrongBit true false (by decide))

theorem bit_no_uniform (size : Bool → ℕ) :
    ¬ Nonempty (Uniform (bitEncoding size) constantMachine bitEvidence bitProduction) :=
  no_uniform_of_two_inputs (bitInput false) (bitInput true) blocked

theorem bit_no_same_size_advice :
    ¬ Nonempty (ByLength (bitEncoding (fun _ => 1)) constantMachine bitEvidence bitProduction
      (fun _ => 1) (fun _ => 1)) :=
  no_byLength_of_same_size (bitInput false) (bitInput true) rfl blocked

end AEC.Complexity.ResourceControls

namespace AEC.Complexity.Pigeonhole

open Symmetry

/-- The proof format supplies evidence for one fixed negative verdict. -/
def refutationProblem (S : RefutationFormat) : Problem where
  Code := ℕ
  WF _ := True
  Witness _ := Unit
  Eligible x _ := ¬ Nonempty (SAT.Model (formula x.1))
  Forbidden _ _ := False
  Evidence _ _ := S.Evidence
  verify x _ e := S.verify x.1 e
  verify_sound x _ e h := ⟨S.sound x.1 e h, id⟩

def refutationEncoding (S : RefutationFormat) (inputSize : ℕ → ℕ)
    (checkTime : ℕ → S.Evidence → ℕ) : Encoding (refutationProblem S) where
  size x := inputSize x.1
  witnessLength _ _ := 0
  evidenceLength _ z := S.length z.2
  verifyTime x z := checkTime x.1 z.2

def refutationInput (S : RefutationFormat) (n : ℕ) : (refutationProblem S).Input := ⟨n, trivial⟩

theorem refutation_budget_iff (S : RefutationFormat) (inputSize : ℕ → ℕ)
    (checkTime : ℕ → S.Evidence → ℕ) (B : EvidenceBudget) (n : ℕ) :
    (∃ z : Fiber (refutationProblem S) (refutationInput S n),
        B.accepts (refutationEncoding S inputSize checkTime) (refutationInput S n) z) ↔
      ∃ e, S.verify n e = true ∧
        S.length e ≤ B.evidence (inputSize n) ∧ checkTime n e ≤ B.verify (inputSize n) := by
  constructor
  · rintro ⟨⟨_, ⟨e, he⟩⟩, _, len, time⟩
    exact ⟨e, he, len, time⟩
  · rintro ⟨e, he, len, time⟩
    exact ⟨⟨(), ⟨e, he⟩⟩, Nat.zero_le _, len, time⟩

/-- A pointwise resource claim implies the previous proof-length claim,
but the old claim alone has no verifier-time field. -/
theorem refutation_pointwise_fits (S : RefutationFormat) (inputSize : ℕ → ℕ)
    (checkTime : ℕ → S.Evidence → ℕ) (B : EvidenceBudget)
    (h : Pointwise (refutationEncoding S inputSize checkTime) B) (n : ℕ) :
    Fits S n (B.evidence (inputSize n)) := by
  obtain ⟨e, he, len, _⟩ :=
    (refutation_budget_iff S inputSize checkTime B n).mp (h (refutationInput S n))
  exact ⟨e, he, len⟩

end AEC.Complexity.Pigeonhole

#print axioms AEC.Complexity.ResourceControls.bitProblem
#print axioms AEC.Complexity.ResourceControls.bitInput
#print axioms AEC.Complexity.ResourceControls.bitPair
#print axioms AEC.Complexity.ResourceControls.bitEncoding
#print axioms AEC.Complexity.ResourceControls.bitEvidence
#print axioms AEC.Complexity.ResourceControls.bitProduction
#print axioms AEC.Complexity.ResourceControls.constantMachine
#print axioms AEC.Complexity.ResourceControls.bit_pointwise
#print axioms AEC.Complexity.ResourceControls.bitAdvice
#print axioms AEC.Complexity.ResourceControls.bit_no_uniform
#print axioms AEC.Complexity.ResourceControls.bit_no_same_size_advice
#print axioms AEC.Complexity.Pigeonhole.refutationProblem
#print axioms AEC.Complexity.Pigeonhole.refutationEncoding
#print axioms AEC.Complexity.Pigeonhole.refutationInput
#print axioms AEC.Complexity.Pigeonhole.refutation_budget_iff
#print axioms AEC.Complexity.Pigeonhole.refutation_pointwise_fits
