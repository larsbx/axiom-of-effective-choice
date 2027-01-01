import AEC

/-! Resource grades for AEC. Concrete machine models supply the execution and accounting. -/
set_option warningAsError true

namespace AEC.Complexity
open Symmetry

universe u v w a
variable {P Q R : Problem.{u, v, w}}

/-- The proposed pair emitted by a machine can still fail the verifier. -/
abbrev Proposal (P : Problem.{u, v, w}) (x : P.Input) :=
  Σ a : P.Witness x, P.Evidence x a

def proposal {x : P.Input} (z : Fiber P x) : Proposal P x :=
  ⟨z.1, z.2.evidence⟩

/-- These measures are determined by the encoding and the verifier. -/
structure Encoding (P : Problem.{u, v, w}) where
  size : P.Input → Nat
  witnessLength : (x : P.Input) → P.Witness x → Nat
  evidenceLength : (x : P.Input) → Proposal P x → Nat
  verifyTime : (x : P.Input) → Proposal P x → Nat

structure EvidenceBudget where
  witness : Nat → Nat
  evidence : Nat → Nat
  verify : Nat → Nat

def EvidenceBudget.accepts (B : EvidenceBudget) (E : Encoding P)
    (x : P.Input) (z : Fiber P x) : Prop :=
  E.witnessLength x z.1 ≤ B.witness (E.size x) ∧
    E.evidenceLength x (proposal z) ≤ B.evidence (E.size x) ∧
    E.verifyTime x (proposal z) ≤ B.verify (E.size x)

/-- Each input has a checked pair within the three evidence bounds. -/
def Pointwise (E : Encoding P) (B : EvidenceBudget) : Prop :=
  ∀ x, ∃ z : Fiber P x, B.accepts E x z

structure ProductionBudget where
  time : Nat → Nat
  workspace : Nat → Nat

structure Run (α : Type a) where
  output : α
  time : Nat
  workspace : Nat

def ProductionBudget.accepts (B : ProductionBudget) (n : Nat) (run : Run α) : Prop :=
  run.time ≤ B.time n ∧ run.workspace ≤ B.workspace n

/-- A model with fixed program descriptions and measured executions on well-formed inputs. -/
structure Machine (P : Problem.{u, v, w}) where
  Program : Type
  run : Program → (x : P.Input) → Run (Option (Proposal P x))

/-- A raw accounting model also measures runs outside the well-formed domain.
Its charges must agree with the checked machine inside that domain. -/
structure RawAccounting (E : Encoding P) (M : Machine P) where
  size : P.Code → Nat
  time : M.Program → P.Code → Nat
  workspace : M.Program → P.Code → Nat
  size_agrees : ∀ x : P.Input, size x.1 = E.size x
  time_agrees : ∀ p (x : P.Input), time p x.1 = (M.run p x).time
  workspace_agrees : ∀ p (x : P.Input), workspace p x.1 = (M.run p x).workspace

def RawAccounting.bounded {E : Encoding P} {M : Machine P}
    (A : RawAccounting E M) (T : ProductionBudget) (p : M.Program) : Prop :=
  ∀ code, A.time p code ≤ T.time (A.size code) ∧
    A.workspace p code ≤ T.workspace (A.size code)

theorem RawAccounting.restrict {E : Encoding P} {M : Machine P} (A : RawAccounting E M)
    {T : ProductionBudget} {p : M.Program} (h : A.bounded T p) (x : P.Input) :
    T.accepts (E.size x) (M.run p x) := by
  simpa only [ProductionBudget.accepts, A.size_agrees, A.time_agrees, A.workspace_agrees] using h x.1

/-- One program emits the checked pair at every input within both sets of bounds. -/
structure Uniform (E : Encoding P) (M : Machine P) (B : EvidenceBudget) (T : ProductionBudget) where
  program : M.Program
  pair : (x : P.Input) → Fiber P x
  emits : ∀ x, (M.run program x).output = some (proposal (pair x))
  production : ∀ x, T.accepts (E.size x) (M.run program x)
  evidence : ∀ x, B.accepts E x (pair x)

variable {E : Encoding P} {M : Machine P} {B : EvidenceBudget} {T : ProductionBudget}

theorem Uniform.pointwise (s : Uniform E M B T) : Pointwise E B :=
  fun x => ⟨s.pair x, s.evidence x⟩

/-- A grade on witnesses which requires the same program to emit accepted evidence. -/
def programGrade (E : Encoding P) (M : Machine P) (B : EvidenceBudget) (T : ProductionBudget) :
    Grade P := fun rule =>
  ∃ p : M.Program, ∀ x, ∃ c : Certificate P x (rule x),
    (M.run p x).output = some (proposal ⟨rule x, c⟩) ∧
        T.accepts (E.size x) (M.run p x) ∧ B.accepts E x ⟨rule x, c⟩

def Uniform.solution (s : Uniform E M B T) : Solution P (programGrade E M B T) where
  rule x := (s.pair x).1
  admissible := ⟨s.program, fun x => ⟨(s.pair x).2, s.emits x, s.production x, s.evidence x⟩⟩
  certificates x := (s.pair x).2

/-- One program description per input size is supplied as advice.
The size bound charges that description once at each size. -/
structure ByLength (E : Encoding P) (M : Machine P) (B : EvidenceBudget) (T : ProductionBudget)
    (programLength : M.Program → Nat) (allowance : Nat → Nat) where
  programAt : Nat → M.Program
  description : ∀ n, programLength (programAt n) ≤ allowance n
  pair : (x : P.Input) → Fiber P x
  emits : ∀ x, (M.run (programAt (E.size x)) x).output = some (proposal (pair x))
  production : ∀ x, T.accepts (E.size x) (M.run (programAt (E.size x)) x)
  evidence : ∀ x, B.accepts E x (pair x)

theorem ByLength.pointwise {length : M.Program → Nat} {allowance : Nat → Nat}
    (s : ByLength E M B T length allowance) : Pointwise E B :=
  fun x => ⟨s.pair x, s.evidence x⟩

def Uniform.asByLength (s : Uniform E M B T) {length : M.Program → Nat} {allowance : Nat → Nat}
    (h : ∀ n, length s.program ≤ allowance n) : ByLength E M B T length allowance where
  programAt _ := s.program
  description := h
  pair := s.pair
  emits := s.emits
  production := s.production
  evidence := s.evidence

/-- Every uniform program must serve both inputs, even if they have distinct sizes. -/
theorem no_uniform_of_two_inputs (x y : P.Input)
    (h : ∀ p : M.Program, (∀ z : Fiber P x, (M.run p x).output ≠ some (proposal z)) ∨
      (∀ z : Fiber P y, (M.run p y).output ≠ some (proposal z))) :
    ¬ Nonempty (Uniform E M B T) := by
  rintro ⟨s⟩
  rcases h s.program with blocked | blocked
  · exact blocked (s.pair x) (s.emits x)
  · exact blocked (s.pair y) (s.emits y)

/-- Supplying a program per size cannot separate two inputs of the same size. -/
theorem no_byLength_of_same_size {length : M.Program → Nat} {allowance : Nat → Nat}
    (x y : P.Input) (size_eq : E.size x = E.size y)
    (h : ∀ p : M.Program, (∀ z : Fiber P x, (M.run p x).output ≠ some (proposal z)) ∨
      (∀ z : Fiber P y, (M.run p y).output ≠ some (proposal z))) :
    ¬ Nonempty (ByLength E M B T length allowance) := by
  rintro ⟨s⟩
  rcases h (s.programAt (E.size x)) with blocked | blocked
  · exact blocked (s.pair x) (s.emits x)
  · rw [size_eq] at blocked
    exact blocked (s.pair y) (s.emits y)

namespace Reduction

def pullPair (r : AEC.Reduction P Q) (x : P.Input)
    (z : Fiber Q (r.input x)) : Fiber P x :=
  ⟨r.witness x z.1, r.certificate x z.1 z.2⟩

theorem pullPair_comp (r : AEC.Reduction P Q) (s : AEC.Reduction Q R)
    (x : P.Input) (z : Fiber R (s.input (r.input x))) :
    pullPair (r.comp s) x z = pullPair r x (pullPair s (r.input x) z) := rfl

end Reduction

/-- A semantic reduction with separately justified evidence accounting. -/
structure Transfer (E : Encoding P) (F : Encoding Q) (B C : EvidenceBudget) where
  reduction : AEC.Reduction P Q
  evidence : ∀ x (z : Fiber Q (reduction.input x)),
    C.accepts F (reduction.input x) z → B.accepts E x (Reduction.pullPair reduction x z)

variable {F : Encoding Q} {C : EvidenceBudget}

theorem Transfer.pointwise (r : Transfer E F B C) (h : Pointwise F C) : Pointwise E B := by
  intro x
  obtain ⟨z, hz⟩ := h (r.reduction.input x)
  exact ⟨Reduction.pullPair r.reduction x z, r.evidence x z hz⟩

def Transfer.comp {G : Encoding R} {D : EvidenceBudget} (r : Transfer E F B C)
    (s : Transfer F G C D) : Transfer E G B D where
  reduction := r.reduction.comp s.reduction
  evidence x z h := r.evidence x _ (s.evidence (r.reduction.input x) z h)

/-- A program compiler must prove emission and production bounds in addition
to the certificate translation provided by a semantic reduction. -/
structure Simulation (r : Transfer E F B C) (M : Machine P) (N : Machine Q)
    (T U : ProductionBudget) where
  compile : N.Program → M.Program
  emits : ∀ p x (z : Fiber Q (r.reduction.input x)),
    (N.run p (r.reduction.input x)).output = some (proposal z) →
      (M.run (compile p) x).output = some (proposal (Reduction.pullPair r.reduction x z))
  production : ∀ p x, U.accepts (F.size (r.reduction.input x)) (N.run p (r.reduction.input x)) →
    T.accepts (E.size x) (M.run (compile p) x)

variable {N : Machine Q} {U : ProductionBudget}

def Simulation.pull {r : Transfer E F B C} (s : Simulation r M N T U)
    (target : Uniform F N C U) : Uniform E M B T where
  program := s.compile target.program
  pair x := Reduction.pullPair r.reduction x (target.pair (r.reduction.input x))
  emits x := s.emits target.program x _ (target.emits (r.reduction.input x))
  production x := s.production target.program x (target.production (r.reduction.input x))
  evidence x := r.evidence x _ (target.evidence (r.reduction.input x))

def Simulation.comp {G : Encoding R} {D : EvidenceBudget} {L : Machine R} {V : ProductionBudget}
    {r : Transfer E F B C} {s : Transfer F G C D}
    (f : Simulation r M N T U) (g : Simulation s N L U V) :
    Simulation (r.comp s) M L T V where
  compile p := f.compile (g.compile p)
  emits p x z h := f.emits (g.compile p) x _ (g.emits p (r.reduction.input x) z h)
  production p x h := f.production (g.compile p) x (g.production p (r.reduction.input x) h)

end AEC.Complexity

#print axioms AEC.Complexity.proposal
#print axioms AEC.Complexity.Encoding
#print axioms AEC.Complexity.EvidenceBudget
#print axioms AEC.Complexity.EvidenceBudget.accepts
#print axioms AEC.Complexity.Pointwise
#print axioms AEC.Complexity.ProductionBudget
#print axioms AEC.Complexity.Run
#print axioms AEC.Complexity.ProductionBudget.accepts
#print axioms AEC.Complexity.Machine
#print axioms AEC.Complexity.RawAccounting
#print axioms AEC.Complexity.RawAccounting.bounded
#print axioms AEC.Complexity.RawAccounting.restrict
#print axioms AEC.Complexity.Uniform
#print axioms AEC.Complexity.Uniform.pointwise
#print axioms AEC.Complexity.programGrade
#print axioms AEC.Complexity.Uniform.solution
#print axioms AEC.Complexity.ByLength
#print axioms AEC.Complexity.ByLength.pointwise
#print axioms AEC.Complexity.Uniform.asByLength
#print axioms AEC.Complexity.no_uniform_of_two_inputs
#print axioms AEC.Complexity.no_byLength_of_same_size
#print axioms AEC.Complexity.Reduction.pullPair
#print axioms AEC.Complexity.Reduction.pullPair_comp
#print axioms AEC.Complexity.Transfer
#print axioms AEC.Complexity.Transfer.pointwise
#print axioms AEC.Complexity.Transfer.comp
#print axioms AEC.Complexity.Simulation
#print axioms AEC.Complexity.Simulation.pull
#print axioms AEC.Complexity.Simulation.comp
