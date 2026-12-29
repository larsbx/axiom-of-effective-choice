import Std
import Lean.Elab.Tactic.Omega

set_option warningAsError true

namespace AEC

universe u v w

/-- A presented problem and a verifier sound for its local witness judgment. -/
structure Problem where
  Code : Type u
  WF : Code → Prop
  Witness : {b : Code // WF b} → Type v
  Eligible : (b : {b : Code // WF b}) → Witness b → Prop
  Forbidden : (b : {b : Code // WF b}) → Witness b → Prop
  Evidence : (b : {b : Code // WF b}) → Witness b → Type w
  verify : (b : {b : Code // WF b}) → (a : Witness b) → Evidence b a → Bool
  verify_sound : ∀ b a e, verify b a e = true → Eligible b a ∧ ¬ Forbidden b a

abbrev Problem.Input (P : Problem.{u, v, w}) := {b : P.Code // P.WF b}

abbrev Rule (P : Problem.{u, v, w}) := (b : P.Input) → P.Witness b

def ValidAt (P : Problem.{u, v, w}) (b : P.Input) (a : P.Witness b) : Prop :=
  P.Eligible b a ∧ ¬ P.Forbidden b a

structure Certificate (P : Problem.{u, v, w}) (b : P.Input) (a : P.Witness b) where
  evidence : P.Evidence b a
  accepted : P.verify b a evidence = true

theorem Certificate.sound {P : Problem.{u, v, w}} {b : P.Input} {a : P.Witness b}
    (c : Certificate P b a) : ValidAt P b a :=
  P.verify_sound b a c.evidence c.accepted

abbrev Certificates (P : Problem.{u, v, w}) (s : Rule P) :=
  (b : P.Input) → Certificate P b (s b)

abbrev Grade (P : Problem.{u, v, w}) := Rule P → Prop

structure Solution (P : Problem.{u, v, w}) (K : Grade P) where
  rule : Rule P
  admissible : K rule
  certificates : Certificates P rule

theorem Solution.sound {P : Problem.{u, v, w}} {K : Grade P} (s : Solution P K) :
    ∀ b, ValidAt P b (s.rule b) :=
  fun b => (s.certificates b).sound

/-- The denial cases carry a proof for the same problem and grade as the solution. -/
inductive Obstruction (P : Problem.{u, v, w}) (K : Grade P) : Type (max u v) where
  | empty (b : P.Input) (noneEligible : ∀ a, ¬ P.Eligible b a)
  | allForbidden (b : P.Input) (forbidden : ∀ a, P.Eligible b a → P.Forbidden b a)
  | counterexample (fails : ∀ s : Rule P, K s → ∃ b, ¬ ValidAt P b (s b))

theorem Obstruction.refute {P : Problem.{u, v, w}} {K : Grade P}
    (certificate : Obstruction P K) (s : Solution P K) : False := by
  cases certificate with
  | empty b noneEligible =>
      exact noneEligible (s.rule b) (s.sound b).1
  | allForbidden b forbidden =>
      exact (s.sound b).2 (forbidden (s.rule b) (s.sound b).1)
  | counterexample fails =>
      obtain ⟨b, blocked⟩ := fails s.rule s.admissible
      exact blocked (s.sound b)

theorem Obstruction.sound {P : Problem.{u, v, w}} {K : Grade P}
    (c : Obstruction P K) : ¬ Nonempty (Solution P K) := by
  intro h
  obtain ⟨s⟩ := h
  exact c.refute s

inductive Outcome (P : Problem.{u, v, w}) (K : Grade P) where
  | found (s : Solution P K)
  | obstructed (c : Obstruction P K)
  | unknown

/-- Reducing P to Q lets a certified Q-witness solve the corresponding P-input. -/
structure Reduction (P Q : Problem.{u, v, w}) where
  input : P.Input → Q.Input
  witness : (b : P.Input) → Q.Witness (input b) → P.Witness b
  certificate : (b : P.Input) → (a : Q.Witness (input b)) →
    Certificate Q (input b) a → Certificate P b (witness b a)

namespace Reduction

variable {P Q R S : Problem.{u, v, w}}

def pullRule (r : Reduction P Q) (s : Rule Q) : Rule P :=
  fun b => r.witness b (s (r.input b))

def pullCertificates (r : Reduction P Q) {s : Rule Q} (c : Certificates Q s) :
    Certificates P (r.pullRule s) :=
  fun b => r.certificate b (s (r.input b)) (c (r.input b))

def Respects (r : Reduction P Q) (KP : Grade P) (KQ : Grade Q) : Prop :=
  ∀ s, KQ s → KP (r.pullRule s)

def pullSolution (r : Reduction P Q) {KP : Grade P} {KQ : Grade Q}
    (h : r.Respects KP KQ) (s : Solution Q KQ) : Solution P KP where
  rule := r.pullRule s.rule
  admissible := h s.rule s.admissible
  certificates := r.pullCertificates s.certificates

def identity (P : Problem.{u, v, w}) : Reduction P P where
  input := fun b => b
  witness := fun _ a => a
  certificate := fun _ _ c => c

def comp (r : Reduction P Q) (t : Reduction Q R) : Reduction P R where
  input := fun b => t.input (r.input b)
  witness := fun b a => r.witness b (t.witness (r.input b) a)
  certificate := fun b a c =>
    r.certificate b (t.witness (r.input b) a) (t.certificate (r.input b) a c)

theorem comp_pullRule (r : Reduction P Q) (t : Reduction Q R) (s : Rule R) :
    (r.comp t).pullRule s = r.pullRule (t.pullRule s) := rfl

theorem comp_pullCertificates (r : Reduction P Q) (t : Reduction Q R)
    {s : Rule R} (c : Certificates R s) :
    (r.comp t).pullCertificates c = r.pullCertificates (t.pullCertificates c) := rfl

theorem identity_pullCertificates {s : Rule P} (c : Certificates P s) :
    (identity P).pullCertificates c = c := rfl

theorem identity_comp (r : Reduction P Q) : (identity P).comp r = r := by
  cases r
  rfl

theorem comp_identity (r : Reduction P Q) : r.comp (identity Q) = r := by
  cases r
  rfl

theorem comp_assoc (r : Reduction P Q) (t : Reduction Q R) (q : Reduction R S) :
    (r.comp t).comp q = r.comp (t.comp q) := rfl

theorem respects_comp {KP : Grade P} {KQ : Grade Q} {KR : Grade R}
    {r : Reduction P Q} {t : Reduction Q R}
    (hr : r.Respects KP KQ) (ht : t.Respects KQ KR) :
    (r.comp t).Respects KP KR :=
  fun s hs => hr (t.pullRule s) (ht s hs)

theorem identity_pullSolution {K : Grade P} (s : Solution P K) :
    (identity P).pullSolution (fun _ hs => hs) s = s := by
  cases s
  rfl

/-- Transporting a full certified selector along a composite is sequential transport. -/
theorem comp_pullSolution {KP : Grade P} {KQ : Grade Q} {KR : Grade R}
    {r : Reduction P Q} {t : Reduction Q R}
    (hr : r.Respects KP KQ) (ht : t.Respects KQ KR) (s : Solution R KR) :
    (r.comp t).pullSolution (respects_comp hr ht) s =
      r.pullSolution hr (t.pullSolution ht s) := rfl

theorem obstruction_lifts (r : Reduction P Q) {KP : Grade P} {KQ : Grade Q}
    (h : r.Respects KP KQ) (c : Obstruction P KP) :
    ¬ Nonempty (Solution Q KQ) := by
  intro hasSolution
  obtain ⟨s⟩ := hasSolution
  exact c.refute (r.pullSolution h s)

end Reduction

end AEC

namespace AEC.Benchmarks

structure ProofEvidence (p : Prop) : Type where
  proof : p

section FiniteChoice

variable {α : Type}

def firstAccepted (test : α → Bool) : List α → Option α
  | [] => none
  | a :: rest => if test a = true then some a else firstAccepted test rest

theorem firstAccepted_sound (test : α → Bool) (items : List α) (a : α)
    : firstAccepted test items = some a → a ∈ items ∧ test a = true := by
  induction items with
  | nil => simp [firstAccepted]
  | cons x rest ih =>
      intro found
      by_cases hx : test x = true
      · have hxa : x = a := by simpa [firstAccepted, hx] using found
        subst a
        exact ⟨by simp, hx⟩
      · have recFound : firstAccepted test rest = some a := by
          simpa [firstAccepted, hx] using found
        have checked := ih recFound
        exact ⟨List.mem_cons.mpr (Or.inr checked.1), checked.2⟩

theorem firstAccepted_none (test : α → Bool) (items : List α) :
    firstAccepted test items = none ↔ ∀ a, a ∈ items → test a ≠ true := by
  induction items with
  | nil => simp [firstAccepted]
  | cons x rest ih =>
      by_cases hx : test x = true
      · constructor
        · intro impossible
          simp [firstAccepted, hx] at impossible
        · intro allRejected
          exact False.elim ((allRejected x (by simp)) hx)
      · simp only [firstAccepted, ite_eq_right hx, ih]
        constructor
        · intro tailReject a ha
          rcases List.mem_cons.mp ha with equal | inRest
          · subst a
            exact hx
          · exact tailReject a inRest
        · intro allRejected a ha
          exact allRejected a (List.mem_cons.mpr (Or.inr ha))

def allowed (a : Nat) : Bool := (a == 1) || (a == 2)

def finiteProblem (menu : Bool → List Nat) : Problem.{0, 0, 0} where
  Code := Bool
  WF := fun _ => True
  Witness := fun _ => Nat
  Eligible := fun b a => a ∈ menu b.val
  Forbidden := fun _ a => allowed a ≠ true
  Evidence := fun b a => ProofEvidence (a ∈ menu b.val)
  verify := fun _ a _ => allowed a
  verify_sound := fun _ _ cert accepted => ⟨cert.proof, fun h => h accepted⟩

def sampleMenu (b : Bool) : List Nat := if b then [3, 2, 0] else [0, 1, 2]

def finiteRule (b : (finiteProblem sampleMenu).Input) : Nat :=
  (firstAccepted allowed (sampleMenu b.val)).getD 0

theorem finiteRule_found (b : (finiteProblem sampleMenu).Input) :
    firstAccepted allowed (sampleMenu b.val) = some (finiteRule b) := by
  rcases b with ⟨b, wf⟩
  cases b <;> rfl

def finiteCertificates : Certificates (finiteProblem sampleMenu) finiteRule :=
  fun b =>
    let sound := firstAccepted_sound allowed (sampleMenu b.val) (finiteRule b) (finiteRule_found b)
    ⟨⟨sound.1⟩, sound.2⟩

def finiteSolution : Solution (finiteProblem sampleMenu) (fun _ => True) :=
  ⟨finiteRule, True.intro, finiteCertificates⟩

def rejectMenu : Bool → List Nat := fun _ => [0, 3]

def finiteObstruction : Obstruction (finiteProblem rejectMenu) (fun _ => True) := by
  refine .allForbidden ⟨false, True.intro⟩ ?_
  intro a eligible
  change a ∈ ([0, 3] : List Nat) at eligible
  change allowed a ≠ true
  exact (firstAccepted_none allowed [0, 3]).mp (by rfl) a eligible

theorem finiteMenuHasNoSolution :
    ¬ Nonempty (Solution (finiteProblem rejectMenu) (fun _ => True)) :=
  finiteObstruction.sound

def reindex (menu : Bool → List Nat) (f : Bool → Bool) :
    Reduction (finiteProblem (fun b => menu (f b))) (finiteProblem menu) where
  input := fun b => ⟨f b.val, True.intro⟩
  witness := fun _ a => a
  certificate := fun _ _ c => ⟨c.evidence, c.accepted⟩

def twiceReindexed :
    Solution (finiteProblem (fun b => sampleMenu (!(!b)))) (fun _ => True) :=
  ((reindex (fun b => sampleMenu (!b)) Bool.not).comp
    (reindex sampleMenu Bool.not)).pullSolution (fun _ _ => True.intro) finiteSolution

example : finiteSolution.rule ⟨false, True.intro⟩ = (1 : Nat) := rfl
example : finiteSolution.rule ⟨true, True.intro⟩ = (2 : Nat) := rfl
example : twiceReindexed.rule ⟨false, True.intro⟩ = (1 : Nat) := rfl
example : twiceReindexed.rule ⟨true, True.intro⟩ = (2 : Nat) := rfl
example : firstAccepted allowed [0, 3] = none := rfl

end FiniteChoice

section LeastElement

abbrev Stream := Nat → Bool

/-- The presentation supplies 1 immediately and supplies 0 on an observed event. -/
def Appears (s : Stream) (a : Nat) : Prop :=
  a = 1 ∨ (a = 0 ∧ ∃ n, s n = true)

def SmallerAppeared (s : Stream) (a : Nat) : Prop :=
  ∃ x, Appears s x ∧ x < a

def leastProblem : Problem.{0, 0, 0} where
  Code := Stream
  WF := fun _ => True
  Witness := fun _ => Nat
  Eligible := fun b a => Appears b.val a
  Forbidden := fun b a => SmallerAppeared b.val a
  Evidence := fun b a => ProofEvidence (Appears b.val a ∧ ¬ SmallerAppeared b.val a)
  verify := fun _ _ _ => true
  verify_sound := fun _ _ e _ => e.proof

def streamInput (s : Stream) : leastProblem.Input := ⟨s, True.intro⟩

def alwaysAbsent : Stream := fun _ => false
def appearsAt (n : Nat) : Stream := fun t => decide (t = n)

theorem streamHasWitness (s : Stream) : ∃ a, Appears s a :=
  ⟨1, Or.inl rfl⟩

/-- Every output is determined by some finite prefix of the stream it reads. -/
def FinitePrefix (choose : Rule leastProblem) : Prop :=
  ∀ s, ∃ bound, ∀ t, (∀ n, n < bound → t n = s n) →
    choose (streamInput t) = choose (streamInput s)

theorem appearsOnSilentStream {a : Nat} (h : Appears alwaysAbsent a) : a = 1 := by
  rcases h with hOne | ⟨_, ⟨n, hn⟩⟩
  · exact hOne
  · simp [alwaysAbsent] at hn

def finitePrefixLeastRefutation :
    Obstruction leastProblem FinitePrefix := by
  apply Obstruction.counterexample
  intro choose finite
  obtain ⟨bound, response⟩ := finite alwaysAbsent
  cases decEq (α := Nat) (choose (streamInput alwaysAbsent)) 1 with
  | isTrue silentValue =>
    have samePrefix : ∀ n, n < bound → appearsAt bound n = alwaysAbsent n := by
      intro n hn
      have different : n ≠ bound := Nat.ne_of_lt hn
      simp [appearsAt, alwaysAbsent, different]
    have delayedValue : choose (streamInput (appearsAt bound)) = (1 : Nat) :=
      (response (appearsAt bound) samePrefix).trans silentValue
    refine ⟨streamInput (appearsAt bound), ?_⟩
    intro good
    apply good.2
    change SmallerAppeared (appearsAt bound) (choose (streamInput (appearsAt bound)))
    rw [delayedValue]
    exact ⟨0, Or.inr ⟨rfl, bound, by simp [appearsAt]⟩, by decide⟩
  | isFalse silentValue =>
    exact ⟨streamInput alwaysAbsent, fun valid => silentValue (appearsOnSilentStream valid.1)⟩

theorem noFinitePrefixLeastSelector : ¬ Nonempty (Solution leastProblem FinitePrefix) :=
  finitePrefixLeastRefutation.sound

/-- An index presentation with the precise self-reference law used in the proof. -/
structure IndexPresentation where
  occurs : Nat → Nat → Prop
  effective : (Nat → Nat) → Prop
  diagonal : ∀ pick, effective pick → ∃ e, ∀ a,
    occurs e a ↔ a = 1 ∨ (a = 0 ∧ pick e = 1)

theorem noIndexedEffectiveLeastSelector (I : IndexPresentation) (pick : Nat → Nat)
    (effective : I.effective pick)
    (least : ∀ e, (∃ a, I.occurs e a) →
      I.occurs e (pick e) ∧ ∀ a, I.occurs e a → pick e ≤ a) : False := by
  obtain ⟨e, diagonal⟩ := I.diagonal pick effective
  have oneOccurs : I.occurs e 1 := (diagonal 1).mpr (Or.inl rfl)
  obtain ⟨chosen, minimal⟩ := least e ⟨1, oneOccurs⟩
  by_cases chosenOne : pick e = 1
  · have zeroOccurs : I.occurs e 0 :=
      (diagonal 0).mpr (Or.inr ⟨rfl, chosenOne⟩)
    have bound := minimal 0 zeroOccurs
    rw [chosenOne] at bound
    exact (by decide : ¬ ((1 : Nat) ≤ 0)) bound
  · rcases (diagonal (pick e)).mp chosen with one | ⟨_, one⟩
    · exact chosenOne one
    · exact chosenOne one

end LeastElement

section Symmetry

def swap (a : Bool) : Bool := !a

def symmetryProblem : Problem.{0, 0, 0} where
  Code := Unit
  WF := fun _ => True
  Witness := fun _ => Bool
  Eligible := fun _ _ => True
  Forbidden := fun _ a => swap a ≠ a
  Evidence := fun _ _ => Unit
  verify := fun _ a _ => decide (swap a = a)
  verify_sound := fun _ _ _ h => ⟨True.intro, fun unequal => unequal (of_decide_eq_true h)⟩

theorem swap_has_no_fixed_point (a : Bool) : swap a ≠ a := by
  cases a <;> decide

def swapObstruction : Obstruction symmetryProblem (fun _ => True) :=
  .allForbidden ⟨(), True.intro⟩ (fun a _ => swap_has_no_fixed_point a)

theorem symmetryFiberInhabited (b : symmetryProblem.Input) :
    ∃ a, symmetryProblem.Eligible b a :=
  ⟨false, True.intro⟩

theorem noEquivariantSelector : ¬ Nonempty (Solution symmetryProblem (fun _ => True)) :=
  swapObstruction.sound

example : symmetryProblem.verify ⟨(), True.intro⟩ false () = false := rfl
example : symmetryProblem.verify ⟨(), True.intro⟩ true () = false := rfl

end Symmetry

end AEC.Benchmarks

#print axioms AEC.Certificate.sound
#print axioms AEC.Obstruction.sound
#print axioms AEC.Reduction.comp_assoc
#print axioms AEC.Reduction.comp_pullCertificates
#print axioms AEC.Benchmarks.finiteSolution
#print axioms AEC.Benchmarks.finiteMenuHasNoSolution
#print axioms AEC.Benchmarks.noFinitePrefixLeastSelector
#print axioms AEC.Benchmarks.noIndexedEffectiveLeastSelector
#print axioms AEC.Benchmarks.noEquivariantSelector

namespace AEC.ZFCBoundary

universe u v w

/-- Ordinary family choice at the displayed Lean universe levels. -/
def OrdinaryChoice : Prop :=
  ∀ (I : Type u) (A : I → Type v),
    (∀ i, Nonempty (A i)) → Nonempty ((i : I) → A i)

abbrev LocalCertified (P : Problem.{u, v, w}) (b : P.Input) :=
  Σ a : P.Witness b, Certificate P b a

def UnrestrictedAEC : Prop :=
  ∀ P : Problem.{u, v, w},
    (∀ b, Nonempty (LocalCertified P b)) →
      Nonempty (Solution P (fun _ => True))

/-- A supplied family of local data already gives a rule and its certificates. -/
def assemble {P : Problem.{u, v, w}} (localData : (b : P.Input) → LocalCertified P b) :
    Solution P (fun _ => True) where
  rule := fun b => (localData b).1
  admissible := True.intro
  certificates := fun b => (localData b).2

theorem unrestricted_of_choice (P : Problem.{u, v, w})
    (choice : OrdinaryChoice.{u, max v w})
    (localExists : ∀ b, Nonempty (LocalCertified P b)) :
    Nonempty (Solution P (fun _ => True)) := by
  obtain ⟨localData⟩ := choice P.Input (LocalCertified P) localExists
  exact ⟨assemble localData⟩

/-- View a family as a problem with every input and witness allowed. -/
def plainProblem {I : Type u} (A : I → Type v) : Problem.{u, v, v} where
  Code := I
  WF := fun _ => True
  Witness := fun b => A b.val
  Eligible := fun _ _ => True
  Forbidden := fun _ _ => False
  Evidence := fun _ _ => ULift.{v} Unit
  verify := fun _ _ _ => true
  verify_sound := fun _ _ _ _ => ⟨True.intro, fun impossible => impossible⟩

theorem ordinaryChoice_iff_unrestrictedAEC :
    OrdinaryChoice.{u, v} ↔ UnrestrictedAEC.{u, v, v} := by
  constructor
  · intro choice P localExists
    exact unrestricted_of_choice P choice localExists
  · intro aec I A inhabited
    have localExists : ∀ b, Nonempty (LocalCertified (plainProblem A) b) := by
      intro b
      obtain ⟨a⟩ := inhabited b.val
      exact ⟨⟨a, ⟨⟨()⟩, rfl⟩⟩⟩
    obtain ⟨solution⟩ := aec (plainProblem A) localExists
    exact ⟨fun i => solution.rule ⟨i, True.intro⟩⟩

/-- Optional ambient classical principle. The equivalence above takes choice as a premise. -/
theorem ordinaryChoice_classical : OrdinaryChoice.{u, v} := by
  intro I A inhabited
  exact ⟨fun i => Classical.choice (inhabited i)⟩

open AEC.Benchmarks

/-- A family of presented finite menus is selectable by scanning each list. -/
def finiteFamilyWitness {I : Type u} {A : Type} (menu : I → List A)
    (test : I → A → Bool)
    (inhabited : ∀ i, ∃ a, a ∈ menu i ∧ test i a = true)
    (i : I) : {a : A // a ∈ menu i ∧ test i a = true} := by
  match scanned : firstAccepted (test i) (menu i) with
  | some a => exact ⟨a, firstAccepted_sound (test i) (menu i) a scanned⟩
  | none =>
      have rejected := (firstAccepted_none (test i) (menu i)).mp scanned
      have impossible : False := by
        obtain ⟨a, member, passed⟩ := inhabited i
        exact rejected a member passed
      exact impossible.elim

abbrev Event (s : Stream) : Prop := ∃ n, s n = true

abbrev LeastOnStream (s : Stream) (a : Nat) : Prop :=
  ValidAt leastProblem (streamInput s) a

private theorem zero_is_least {s : Stream} (event : Event s) : LeastOnStream s 0 :=
  by
  refine ⟨Or.inr ⟨rfl, event⟩, ?_⟩
  intro smaller
  obtain ⟨x, _, below⟩ := smaller
  omega

private theorem one_is_least {s : Stream} (noEvent : ¬ Event s) : LeastOnStream s 1 := by
  refine ⟨Or.inl rfl, ?_⟩
  intro smaller
  obtain ⟨x, occurs, below⟩ := smaller
  rcases occurs with one | ⟨_, event⟩
  · subst x
    omega
  · exact noEvent event

private theorem least_le_of_appears {s : Stream} {a x : Nat}
    (least : LeastOnStream s a) (occurs : Appears s x) : a ≤ x := by
  by_cases below : x < a
  · exact (least.2 ⟨x, occurs, below⟩).elim
  · omega

private theorem least_unique {s : Stream} {a x : Nat}
    (first : LeastOnStream s a) (second : LeastOnStream s x) : x = a :=
  Nat.le_antisymm (least_le_of_appears second first.1) (least_le_of_appears first second.1)

/-- This graph is total and single-valued under excluded middle for the event
    predicate. The proof uses the supplied cases. -/
theorem leastGraph_total_unique
    (eventEM : ∀ s : Stream, Event s ∨ ¬ Event s) (s : Stream) :
    ∃ a, LeastOnStream s a ∧ ∀ x, LeastOnStream s x → x = a := by
  rcases eventEM s with event | noEvent
  · have least := zero_is_least event
    exact ⟨0, least, fun _ other => least_unique least other⟩
  · have least := one_is_least noEvent
    exact ⟨1, least, fun _ other => least_unique least other⟩

/-- The distinction between a total graph and given deciding data is explicit. -/
def leastRuleFromDecisions (eventDecision : (s : Stream) → Decidable (Event s)) :
    Rule leastProblem :=
  fun b => @ite Nat (Event b.val) (eventDecision b.val) 0 1

theorem leastRuleFromDecisions_sound (eventDecision : (s : Stream) → Decidable (Event s))
    (b : leastProblem.Input) : ValidAt leastProblem b (leastRuleFromDecisions eventDecision b) := by
  obtain ⟨s, _⟩ := b
  letI : Decidable (Event s) := eventDecision s
  change LeastOnStream s (if Event s then 0 else 1)
  by_cases event : Event s
  · rw [ite_eq_left event]
    exact zero_is_least event
  · rw [ite_eq_right event]
    exact one_is_least event

def leastSolutionFromDecisions (eventDecision : (s : Stream) → Decidable (Event s)) :
    Solution leastProblem (fun _ => True) :=
  ⟨leastRuleFromDecisions eventDecision, True.intro, fun b =>
    ⟨⟨leastRuleFromDecisions_sound eventDecision b⟩, rfl⟩⟩

/-- Ordinary choice at the raw symmetry fiber can pick a label. -/
theorem rawSymmetryHasSelector :
    ∃ s : Rule symmetryProblem, ∀ b, symmetryProblem.Eligible b (s b) :=
  ⟨fun _ => false, fun _ => True.intro⟩

/-- The chosen label in a one-object swap example would have to be fixed. -/
theorem noRawSymmetrySelectorRespectingSwap :
    ¬ (∃ s : Rule symmetryProblem, ∀ b, swap (s b) = s b) := by
  intro equivariant
  obtain ⟨s, fixed⟩ := equivariant
  let b : symmetryProblem.Input := ⟨(), True.intro⟩
  exact swap_has_no_fixed_point (s b) (fixed b)

abbrev labelledTwoPointProblem : Problem.{0, 0, 0} :=
  plainProblem (fun _ : Unit => Bool)

/-- The unrestricted interpretation can return an actual certified label. -/
def labelledTwoPointSolution : Solution labelledTwoPointProblem (fun _ => True) :=
  assemble (P := labelledTwoPointProblem) (fun _ => ⟨false, ⟨⟨()⟩, rfl⟩⟩)

def SwapEquivariant : Grade labelledTwoPointProblem :=
  fun choose => ∀ b, swap (choose b) = choose b

/-- The swap constraint alone rules out a solution for the same problem and verifier. -/
theorem noSwapEquivariantCertifiedSelector :
    ¬ Nonempty (Solution labelledTwoPointProblem SwapEquivariant) := by
  intro certified
  obtain ⟨s⟩ := certified
  let b : labelledTwoPointProblem.Input := ⟨(), True.intro⟩
  exact swap_has_no_fixed_point (s.rule b) (s.admissible b)

example : labelledTwoPointSolution.rule ⟨(), True.intro⟩ = false := rfl

/-- The indexed presentation emits 1 and emits 0 exactly when the source halts. -/
structure HaltingEncoding where
  halts : Nat → Prop
  occurs : Nat → Nat → Prop
  code : Nat → Nat
  code_spec : ∀ e a, occurs (code e) a ↔ a = 1 ∨ (a = 0 ∧ halts e)

def IndexedLeast (E : HaltingEncoding) (pick : Nat → Nat) : Prop :=
  ∀ i, (∃ a, E.occurs i a) →
    E.occurs i (pick i) ∧ ∀ a, E.occurs i a → pick i ≤ a

def haltingTest (E : HaltingEncoding) (pick : Nat → Nat) (e : Nat) : Bool :=
  decide (pick (E.code e) = 0)

theorem indexedLeast_test_correct {E : HaltingEncoding} {pick : Nat → Nat}
    (least : IndexedLeast E pick) (e : Nat) :
    haltingTest E pick e = true ↔ E.halts e := by
  have oneOccurs : E.occurs (E.code e) 1 := (E.code_spec e 1).mpr (Or.inl rfl)
  obtain ⟨chosen, minimal⟩ := least (E.code e) ⟨1, oneOccurs⟩
  constructor
  · intro yes
    have zero : pick (E.code e) = 0 := of_decide_eq_true yes
    rcases (E.code_spec e (pick (E.code e))).mp chosen with one | ⟨_, event⟩
    · have inconsistent : (0 : Nat) = 1 := zero.symm.trans one
      exact ((by decide : (0 : Nat) ≠ 1) inconsistent).elim
    · exact event
  · intro event
    have zeroOccurs : E.occurs (E.code e) 0 :=
      (E.code_spec e 0).mpr (Or.inr ⟨rfl, event⟩)
    have bound := minimal 0 zeroOccurs
    have zero : pick (E.code e) = 0 := by omega
    simp [haltingTest, zero]

/-- The grade hypothesis explicitly accounts for encoding, one selector call,
    and the computable zero test. -/
theorem noEffectiveIndexedLeastViaHalting (E : HaltingEncoding)
    (effectiveSelector : (Nat → Nat) → Prop)
    (effectiveDecision : (Nat → Bool) → Prop)
    (gradeClosed : ∀ pick, effectiveSelector pick → effectiveDecision (haltingTest E pick))
    (undecidable : ∀ test, effectiveDecision test →
      ¬ (∀ e, test e = true ↔ E.halts e)) :
    ¬ (∃ pick, effectiveSelector pick ∧ IndexedLeast E pick) := by
  intro existsPick
  obtain ⟨pick, effective, least⟩ := existsPick
  exact undecidable (haltingTest E pick) (gradeClosed pick effective)
    (indexedLeast_test_correct least)

/-- Additional ambient choice cannot repair the finite-prefix obstruction. -/
theorem classicalLeastGraph_without_finitePrefixSelector
    (eventEM : ∀ s : Stream, Event s ∨ ¬ Event s) :
    (∀ s : Stream, ∃ a, LeastOnStream s a ∧ ∀ x, LeastOnStream s x → x = a) ∧
      ¬ Nonempty (Solution leastProblem FinitePrefix) :=
  ⟨leastGraph_total_unique eventEM, noFinitePrefixLeastSelector⟩

end AEC.ZFCBoundary

#print axioms AEC.Reduction.identity_pullSolution
#print axioms AEC.Reduction.comp_pullSolution
#print axioms AEC.ZFCBoundary.labelledTwoPointSolution
#print axioms AEC.ZFCBoundary.noSwapEquivariantCertifiedSelector
#print axioms AEC.ZFCBoundary.ordinaryChoice_iff_unrestrictedAEC
#print axioms AEC.ZFCBoundary.ordinaryChoice_classical
#print axioms AEC.ZFCBoundary.finiteFamilyWitness
#print axioms AEC.ZFCBoundary.leastGraph_total_unique
#print axioms AEC.ZFCBoundary.leastSolutionFromDecisions
#print axioms AEC.ZFCBoundary.classicalLeastGraph_without_finitePrefixSelector
#print axioms AEC.ZFCBoundary.rawSymmetryHasSelector
#print axioms AEC.ZFCBoundary.noRawSymmetrySelectorRespectingSwap
#print axioms AEC.ZFCBoundary.indexedLeast_test_correct
#print axioms AEC.ZFCBoundary.noEffectiveIndexedLeastViaHalting

namespace AEC.Univalence

universe u v

/-- An equivalence presented by a map and a two-sided inverse. -/
structure TypeEquiv (A : Type u) (B : Type v) where
  toFun : A → B
  invFun : B → A
  leftInv : ∀ a, invFun (toFun a) = a
  rightInv : ∀ b, toFun (invFun b) = b

def swapEquiv : TypeEquiv Bool Bool where
  toFun := Benchmarks.swap
  invFun := Benchmarks.swap
  leftInv := by intro a; cases a <;> rfl
  rightInv := by intro a; cases a <;> rfl

abbrev BareSelector := (A : Type) → Nonempty A → A

def RespectsEquivalences (pick : BareSelector) : Prop :=
  ∀ (A B : Type) (e : TypeEquiv A B) (ha : Nonempty A) (hb : Nonempty B),
    e.toFun (pick A ha) = pick B hb

/-- Inhabitation alone cannot support an equivalence-natural choice of element. -/
theorem noNaturalBareSelector (pick : BareSelector)
    (natural : RespectsEquivalences pick) : False := by
  let inhabited : Nonempty Bool := ⟨false⟩
  exact Benchmarks.swap_has_no_fixed_point (pick Bool inhabited)
    (natural Bool Bool swapEquiv inhabited inhabited)

/-- Lean's native equality on types cannot encode the Boolean swap as transport. -/
theorem native_transport_cannot_swap (path : Bool = Bool) :
    cast path false ≠ swapEquiv.toFun false := by
  have trivial : path = (rfl : Bool = Bool) := Subsingleton.elim _ _
  rw [trivial]
  decide

/-- A map preserving the witness criterion takes a valid witness to the unique target witness. -/
theorem uniqueWitness_transport {A : Type u} {B : Type v}
    (e : TypeEquiv A B) {P : A → Prop} {Q : B → Prop}
    (preserve : ∀ a, P a → Q (e.toFun a))
    (unique : ∀ x y, Q x → Q y → x = y)
    (source : {a // P a}) (target : {b // Q b}) :
    e.toFun source.val = target.val :=
  unique _ _ (preserve source.val source.property) target.property

def AcceptsExactlyOne (accept : Bool → Bool) : Prop :=
  (∃ a, accept a = true) ∧
    (∀ a b, accept a = true → accept b = true → a = b)

def uniqueBoolProblem : Problem.{0, 0, 0} where
  Code := Bool → Bool
  WF := AcceptsExactlyOne
  Witness := fun _ => Bool
  Eligible := fun b a => b.val a = true
  Forbidden := fun _ _ => False
  Evidence := fun _ _ => Unit
  verify := fun b a _ => b.val a
  verify_sound := fun _ _ _ accepted => ⟨accepted, fun impossible => impossible⟩

def pickAccepted (accept : Bool → Bool) : Bool :=
  if accept false = true then false else true

theorem pickAccepted_sound (b : uniqueBoolProblem.Input) :
    b.val (pickAccepted b.val) = true := by
  cases (inferInstance : Decidable (b.val false = true)) with
  | isFalse rejectsFalse =>
    obtain ⟨candidate, accepted⟩ := b.property.1
    cases candidate with
    | false => exact False.elim (rejectsFalse accepted)
    | true => simpa only [pickAccepted, ite_eq_right rejectsFalse] using accepted
  | isTrue acceptsFalse =>
    simpa only [pickAccepted, ite_eq_left acceptsFalse] using acceptsFalse

def PreservesAcceptance (e : TypeEquiv Bool Bool)
    (source target : uniqueBoolProblem.Input) : Prop :=
  ∀ a, target.val (e.toFun a) = source.val a

def NaturalSelection : Grade uniqueBoolProblem :=
  fun pick => ∀ (source target : uniqueBoolProblem.Input) (e : TypeEquiv Bool Bool),
    PreservesAcceptance e source target →
      e.toFun (pick source) = pick target

def certifiedBoolSolution : Solution uniqueBoolProblem NaturalSelection where
  rule := fun b => pickAccepted b.val
  admissible := by
    intro source target e preserves
    exact uniqueWitness_transport e
      (P := fun a => source.val a = true) (Q := fun a => target.val a = true)
      (fun a accepted => (preserves a).trans accepted) target.property.2
      ⟨pickAccepted source.val, pickAccepted_sound source⟩
      ⟨pickAccepted target.val, pickAccepted_sound target⟩
  certificates := fun b => ⟨(), pickAccepted_sound b⟩

def markedInput (marked : Bool) : uniqueBoolProblem.Input :=
  ⟨fun a => decide (a = marked),
    ⟨⟨marked, decide_eq_true rfl⟩,
      fun _ _ ha hb => (of_decide_eq_true ha).trans (of_decide_eq_true hb).symm⟩⟩

example : certifiedBoolSolution.rule (markedInput false) = false := rfl
example : certifiedBoolSolution.rule (markedInput true) = true := rfl

theorem swap_transports_marked_input :
    PreservesAcceptance swapEquiv (markedInput false) (markedInput true) := by
  intro a
  cases a <;> rfl

theorem swap_does_not_preserve_marked_input (marked : Bool) :
    ¬ PreservesAcceptance swapEquiv (markedInput marked) (markedInput marked) := by
  intro preserves
  have atMarked := preserves marked
  cases marked <;> cases atMarked

example :
    swapEquiv.toFun (certifiedBoolSolution.rule (markedInput false)) =
      certifiedBoolSolution.rule (markedInput true) :=
  certifiedBoolSolution.admissible _ _ swapEquiv swap_transports_marked_input

end AEC.Univalence

#print axioms AEC.Univalence.noNaturalBareSelector
#print axioms AEC.Univalence.native_transport_cannot_swap
#print axioms AEC.Univalence.uniqueWitness_transport
#print axioms AEC.Univalence.pickAccepted_sound
#print axioms AEC.Univalence.certifiedBoolSolution
#print axioms AEC.Univalence.swap_transports_marked_input
#print axioms AEC.Univalence.swap_does_not_preserve_marked_input

namespace AEC.Univalence.TypeEquiv

universe u v w
variable {A : Type u} {B : Type v} {C : Type w}

def refl (A : Type u) : TypeEquiv A A :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def symm (e : TypeEquiv A B) : TypeEquiv B A :=
  ⟨e.invFun, e.toFun, e.rightInv, e.leftInv⟩

def trans (e : TypeEquiv A B) (f : TypeEquiv B C) : TypeEquiv A C where
  toFun a := f.toFun (e.toFun a)
  invFun c := e.invFun (f.invFun c)
  leftInv a := (congrArg e.invFun (f.leftInv (e.toFun a))).trans (e.leftInv a)
  rightInv c := (congrArg f.toFun (e.rightInv (f.invFun c))).trans (f.rightInv c)

end AEC.Univalence.TypeEquiv

namespace AEC.Symmetry

open Univalence

universe u v w
variable {P : Problem.{u, v, w}}

abbrev Fiber (P : Problem.{u, v, w}) (b : P.Input) :=
  ZFCBoundary.LocalCertified P b

abbrev Selector (P : Problem.{u, v, w}) := (b : P.Input) → Fiber P b

/-- The equivalence acts on accepted witness–certificate pairs and projects
    to the specified equivalence on witnesses. -/
structure CertifiedEquiv (P : Problem.{u, v, w}) (b c : P.Input) where
  witness : TypeEquiv (P.Witness b) (P.Witness c)
  certified : TypeEquiv (Fiber P b) (Fiber P c)
  projects : ∀ x, (certified.toFun x).1 = witness.toFun x.1

namespace CertifiedEquiv

variable {b c d : P.Input}

def refl (b : P.Input) : CertifiedEquiv P b b :=
  ⟨TypeEquiv.refl _, TypeEquiv.refl _, fun _ => rfl⟩

def trans (e : CertifiedEquiv P b c) (f : CertifiedEquiv P c d) :
    CertifiedEquiv P b d where
  witness := e.witness.trans f.witness
  certified := e.certified.trans f.certified
  projects x :=
    (f.projects (e.certified.toFun x)).trans (congrArg f.witness.toFun (e.projects x))

def symm (e : CertifiedEquiv P b c) : CertifiedEquiv P c b where
  witness := e.witness.symm
  certified := e.certified.symm
  projects y := by
    have h : e.witness.toFun (e.certified.invFun y).1 = y.1 :=
      (e.projects (e.certified.invFun y)).symm.trans
        (congrArg (fun x : Fiber P c => x.1) (e.certified.rightInv y))
    exact (e.witness.leftInv _).symm.trans (congrArg e.witness.invFun h)

end CertifiedEquiv

/-- Admitted equivalences are closed under identity, inverse, and composition. -/
structure EquivalenceSystem (P : Problem.{u, v, w}) where
  admits : ∀ {b c : P.Input}, CertifiedEquiv P b c → Prop
  admitsRefl : ∀ b, admits (CertifiedEquiv.refl b)
  admitsSymm : ∀ {b c} (e : CertifiedEquiv P b c), admits e → admits e.symm
  admitsTrans : ∀ {b c d} (e : CertifiedEquiv P b c) (f : CertifiedEquiv P c d),
    admits e → admits f → admits (e.trans f)

def allEquivalences (P : Problem.{u, v, w}) : EquivalenceSystem P where
  admits _ := True
  admitsRefl _ := True.intro
  admitsSymm _ _ := True.intro
  admitsTrans _ _ _ _ := True.intro

def WitnessNatural (G : EquivalenceSystem P) (pick : Rule P) : Prop :=
  ∀ {b c} (e : CertifiedEquiv P b c), G.admits e →
    e.witness.toFun (pick b) = pick c

def CertificateNatural (G : EquivalenceSystem P) (pick : Selector P) : Prop :=
  ∀ {b c} (e : CertifiedEquiv P b c), G.admits e →
    e.certified.toFun (pick b) = pick c

def WitnessFixed (G : EquivalenceSystem P) (b : P.Input) (a : P.Witness b) : Prop :=
  ∀ (e : CertifiedEquiv P b b), G.admits e → e.witness.toFun a = a

def CertificateFixed (G : EquivalenceSystem P) (b : P.Input) (x : Fiber P b) : Prop :=
  ∀ (e : CertifiedEquiv P b b), G.admits e → e.certified.toFun x = x

/-- Full invariance implies invariance of the selected witness. -/
theorem witnessNatural_of_certificateNatural {G : EquivalenceSystem P} {pick : Selector P}
    (natural : CertificateNatural G pick) : WitnessNatural G (fun b => (pick b).1) :=
  fun e he => (e.projects (pick _)).symm.trans
    (congrArg (fun x => x.1) (natural e he))

/-- Each admitted automorphism fixes the witness selected at its input. -/
theorem witness_fixed_of_natural {G : EquivalenceSystem P} {pick : Rule P}
    (natural : WitnessNatural G pick) {b : P.Input}
    (e : CertifiedEquiv P b b) (allowed : G.admits e) :
    e.witness.toFun (pick b) = pick b :=
  natural e allowed

/-- The moving automorphism may depend on the proposed certified witness. -/
theorem no_natural_witness_of_no_common_fixed (G : EquivalenceSystem P) (b : P.Input)
    (moves : ∀ x : Fiber P b, ∃ (e : CertifiedEquiv P b b),
      G.admits e ∧ e.witness.toFun x.1 ≠ x.1) :
    ¬ Nonempty (Solution P (WitnessNatural G)) := by
  intro h
  obtain ⟨s⟩ := h
  obtain ⟨e, allowed, moved⟩ := moves ⟨s.rule b, s.certificates b⟩
  exact moved (witness_fixed_of_natural s.admissible e allowed)

/-- A certificate natural at all equivalences gives a common fixed pair at every input. -/
theorem no_natural_certificates_of_no_common_fixed
    (G : EquivalenceSystem P) (b : P.Input)
    (blocked : ∀ x : Fiber P b, ¬ CertificateFixed G b x) :
    ¬ Nonempty {pick : Selector P // CertificateNatural G pick} := by
  intro h
  obtain ⟨⟨pick, natural⟩⟩ := h
  exact blocked (pick b) (fun e he => natural e he)

/-- It is enough that all accepted pairs project to the same witness at each target. -/
theorem witnessNatural_of_unique_witness (G : EquivalenceSystem P)
    (unique : ∀ b (x y : Fiber P b), x.1 = y.1) (pick : Selector P) :
    WitnessNatural G (fun b => (pick b).1) := by
  intro b c e _
  exact (e.projects (pick b)).symm.trans (unique c (e.certified.toFun (pick b)) (pick c))

private theorem fiber_eq_of_unique_certificate {b : P.Input}
    (unique : ∀ a, Subsingleton (Certificate P b a))
    {x y : Fiber P b} (same : x.1 = y.1) : x = y := by
  obtain ⟨a, xCert⟩ := x
  obtain ⟨a', yCert⟩ := y
  change a = a' at same
  subst a'
  exact congrArg (Sigma.mk a) ((unique a).elim xCert yCert)

/-- Once the witness agrees, uniqueness of accepted certificates gives full invariance. -/
theorem certificateNatural_of_witnessNatural (G : EquivalenceSystem P) (pick : Selector P)
    (natural : WitnessNatural G (fun b => (pick b).1))
    (unique : ∀ b a, Subsingleton (Certificate P b a)) :
    CertificateNatural G pick := by
  intro b c e he
  exact fiber_eq_of_unique_certificate (unique c) ((e.projects (pick b)).trans (natural e he))

/-- Representatives and transports are given as data. Equivalences stay within
    the designated component. -/
structure OrbitCover (G : EquivalenceSystem P) where
  Index : Type u
  representative : Index → P.Input
  orbit : P.Input → Index
  sameOrbit : ∀ {b c} (e : CertifiedEquiv P b c), G.admits e → orbit b = orbit c
  toInput : ∀ b, CertifiedEquiv P (representative (orbit b)) b
  toInputAllowed : ∀ b, G.admits (toInput b)

private theorem compare_images {X : Type u} {Y : Type v} {Z : Type w}
    (a : TypeEquiv X Y) (d : TypeEquiv X Z) (e : TypeEquiv Y Z) (x : X)
    (fixed : d.invFun (e.toFun (a.toFun x)) = x) :
    e.toFun (a.toFun x) = d.toFun x :=
  (d.rightInv _).symm.trans (congrArg d.toFun fixed)

private theorem compare_witness_transports {G : EquivalenceSystem P} {I : Type u}
    (rep : I → P.Input)
    (fixed : ∀ i, {x : Fiber P (rep i) // WitnessFixed G (rep i) x.1})
    {b c : P.Input} {i j : I} (same : i = j)
    (a : CertifiedEquiv P (rep i) b) (ha : G.admits a)
    (d : CertifiedEquiv P (rep j) c) (hd : G.admits d)
    (e : CertifiedEquiv P b c) (he : G.admits e) :
    e.witness.toFun (a.witness.toFun (fixed i).val.1) =
      d.witness.toFun (fixed j).val.1 := by
  cases same
  let loop := (a.trans e).trans d.symm
  have fixedLoop := (fixed i).property loop
    (G.admitsTrans _ _ (G.admitsTrans a e ha he) (G.admitsSymm d hd))
  exact compare_images a.witness d.witness e.witness _ fixedLoop

/-- Given transports from representatives, invariant witnesses require exactly
    a family of certified witnesses fixed by the representative automorphisms. -/
theorem natural_witnesses_iff_representative_fixed (G : EquivalenceSystem P)
    (O : OrbitCover G) :
    Nonempty (Solution P (WitnessNatural G)) ↔
      Nonempty ((i : O.Index) →
        {x : Fiber P (O.representative i) // WitnessFixed G (O.representative i) x.1}) := by
  constructor
  · intro h
    obtain ⟨s⟩ := h
    exact ⟨fun i => ⟨⟨s.rule (O.representative i), s.certificates (O.representative i)⟩,
      fun e he => s.admissible e he⟩⟩
  · intro h
    obtain ⟨fixed⟩ := h
    let pick : Selector P :=
      fun b => (O.toInput b).certified.toFun (fixed (O.orbit b)).val
    refine ⟨⟨fun b => (pick b).1, ?_, fun b => (pick b).2⟩⟩
    intro b c e he
    change e.witness.toFun ((O.toInput b).certified.toFun (fixed (O.orbit b)).val).1 =
      ((O.toInput c).certified.toFun (fixed (O.orbit c)).val).1
    rw [(O.toInput b).projects, (O.toInput c).projects]
    exact compare_witness_transports O.representative fixed (O.sameOrbit e he)
      (O.toInput b) (O.toInputAllowed b) (O.toInput c) (O.toInputAllowed c) e he

private theorem compare_transports {G : EquivalenceSystem P} {I : Type u}
    (rep : I → P.Input)
    (fixed : ∀ i, {x : Fiber P (rep i) // CertificateFixed G (rep i) x})
    {b c : P.Input} {i j : I} (same : i = j)
    (a : CertifiedEquiv P (rep i) b) (ha : G.admits a)
    (d : CertifiedEquiv P (rep j) c) (hd : G.admits d)
    (e : CertifiedEquiv P b c) (he : G.admits e) :
    e.certified.toFun (a.certified.toFun (fixed i).val) =
      d.certified.toFun (fixed j).val := by
  cases same
  let loop := (a.trans e).trans d.symm
  have fixedLoop := (fixed i).property loop
    (G.admitsTrans _ _ (G.admitsTrans a e ha he) (G.admitsSymm d hd))
  exact compare_images a.certified d.certified e.certified _ fixedLoop

/-- With the cover supplied, natural certified selectors exist exactly when a
    family of common fixed certified pairs is supplied at the representatives. -/
theorem natural_certificates_iff_representative_fixed (G : EquivalenceSystem P)
    (O : OrbitCover G) :
    Nonempty {pick : Selector P // CertificateNatural G pick} ↔
      Nonempty ((i : O.Index) →
        {x : Fiber P (O.representative i) // CertificateFixed G (O.representative i) x}) := by
  constructor
  · intro h
    obtain ⟨⟨pick, natural⟩⟩ := h
    exact ⟨fun i => ⟨pick (O.representative i), fun e he => natural e he⟩⟩
  · intro h
    obtain ⟨fixed⟩ := h
    refine ⟨⟨fun b => (O.toInput b).certified.toFun (fixed (O.orbit b)).val, ?_⟩⟩
    intro b c e he
    exact compare_transports O.representative fixed (O.sameOrbit e he)
      (O.toInput b) (O.toInputAllowed b) (O.toInput c) (O.toInputAllowed c) e he

/- An invariant witness can carry certificates exchanged by a symmetry. -/
def boolEvidenceProblem : Problem.{0, 0, 0} where
  Code := Unit
  WF _ := True
  Witness _ := Unit
  Eligible _ _ := True
  Forbidden _ _ := False
  Evidence _ _ := Bool
  verify _ _ _ := true
  verify_sound _ _ _ _ := ⟨True.intro, id⟩

private def flipCertificate (b : boolEvidenceProblem.Input) (x : Fiber boolEvidenceProblem b) :
    Fiber boolEvidenceProblem b :=
  ⟨x.1, ⟨Benchmarks.swap x.2.evidence, rfl⟩⟩

private theorem flipCertificate_twice (b : boolEvidenceProblem.Input)
    (x : Fiber boolEvidenceProblem b) : flipCertificate b (flipCertificate b x) = x := by
  obtain ⟨a, ⟨evidence, accepted⟩⟩ := x
  cases evidence <;> rfl

def flipEvidenceEquiv (b : boolEvidenceProblem.Input) : CertifiedEquiv boolEvidenceProblem b b where
  witness := TypeEquiv.refl _
  certified := ⟨flipCertificate b, flipCertificate b,
    flipCertificate_twice b, flipCertificate_twice b⟩
  projects _ := rfl

theorem invariant_witness_without_invariant_certificate :
    Nonempty (Solution boolEvidenceProblem (WitnessNatural (allEquivalences boolEvidenceProblem))) ∧
      ¬ Nonempty {pick : Selector boolEvidenceProblem //
        CertificateNatural (allEquivalences boolEvidenceProblem) pick} := by
  constructor
  · refine ⟨⟨fun _ => (), ?_, fun _ => ⟨false, rfl⟩⟩⟩
    intro b c e _
    change (e.witness.toFun () : Unit) = ()
    exact @Subsingleton.elim Unit inferInstance _ _
  · let b : boolEvidenceProblem.Input := ⟨(), True.intro⟩
    apply no_natural_certificates_of_no_common_fixed (allEquivalences boolEvidenceProblem) b
    intro x fixed
    have same := congrArg
      (fun y : Fiber boolEvidenceProblem b => y.2.evidence)
      (fixed (flipEvidenceEquiv b) True.intro)
    exact Benchmarks.swap_has_no_fixed_point x.2.evidence same

end AEC.Symmetry

#print axioms AEC.Symmetry.CertifiedEquiv.symm
#print axioms AEC.Symmetry.CertifiedEquiv.trans
#print axioms AEC.Symmetry.witnessNatural_of_certificateNatural
#print axioms AEC.Symmetry.witness_fixed_of_natural
#print axioms AEC.Symmetry.no_natural_witness_of_no_common_fixed
#print axioms AEC.Symmetry.no_natural_certificates_of_no_common_fixed
#print axioms AEC.Symmetry.witnessNatural_of_unique_witness
#print axioms AEC.Symmetry.certificateNatural_of_witnessNatural
#print axioms AEC.Symmetry.natural_witnesses_iff_representative_fixed
#print axioms AEC.Symmetry.natural_certificates_iff_representative_fixed
#print axioms AEC.Symmetry.invariant_witness_without_invariant_certificate
