import SATPadding
import ComplexityResources

/-! An executable SAT checker on raw unary indices and linked lists. -/
set_option warningAsError true

namespace AEC.Complexity.SAT.Clock

open Symmetry

/-- Counts the local steps of the displayed constructor machine. Each step
inspects a fixed number of list or unary constructors or acts on bounded-size
data. Counter arithmetic is instrumentation. -/
structure Timed (α : Type) where
  output : α
  time : ℕ

/-- A raw formula may mention indices outside its declared variable count. -/
structure Raw where
  varCount : ℕ
  clauses : CNF Nat

def literalSize (l : Literal Nat) : ℕ := l.1 + 2

def listSize (weight : α → ℕ) : List α → ℕ
  | [] => 1
  | x :: xs => 1 + weight x + listSize weight xs

abbrev clauseSize := listSize literalSize
abbrev formulaSize := listSize clauseSize

def Raw.size (f : Raw) : ℕ := f.varCount + 1 + formulaSize f.clauses

def Raw.WellFormed (f : Raw) : Prop :=
  ∀ c ∈ f.clauses, ∀ l ∈ c, l.1 < f.varCount

theorem list_length_le_size (weight : α → ℕ) (xs : List α) :
    xs.length ≤ listSize weight xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih => simp only [List.length_cons, listSize]; omega

theorem listSize_append (weight : α → ℕ) (xs ys : List α) :
    listSize weight (xs ++ ys) + 1 = listSize weight xs + listSize weight ys := by
  induction xs with
  | nil => simp [listSize, Nat.add_comm]
  | cons x xs ih => simp only [List.cons_append, listSize]; omega

theorem listSize_le_of_each (weight : α → ℕ) (xs : List α) (maxWeight : ℕ)
    (h : ∀ x ∈ xs, weight x ≤ maxWeight) :
    listSize weight xs ≤ 1 + xs.length * (1 + maxWeight) := by
  induction xs with
  | nil => simp [listSize]
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self)
    have rest := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons, listSize, Nat.succ_mul]
    omega

/-- Scan every element, so the accounted traversal is independent of its truth value. -/
def scan (test : α → Timed Bool) (combine : Bool → Bool → Bool) (zero : Bool) :
    List α → Timed Bool
  | [] => ⟨zero, 1⟩
  | x :: xs =>
    let h := test x
    let t := scan test combine zero xs
    ⟨combine h.output t.output, 1 + h.time + t.time⟩

theorem scan_all (test : α → Timed Bool) (xs : List α) :
    (scan test (· && ·) true xs).output = xs.all (fun x => (test x).output) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [scan, ih]

theorem scan_any (test : α → Timed Bool) (xs : List α) :
    (scan test (· || ·) false xs).output = xs.any (fun x => (test x).output) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [scan, ih]

theorem scan_time (test : α → Timed Bool) (combine : Bool → Bool → Bool) (zero : Bool)
    (weight : α → ℕ) (xs : List α) (h : ∀ x ∈ xs, (test x).time ≤ weight x) :
    (scan test combine zero xs).time ≤ listSize weight xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self)
    have rest := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [scan, listSize]
    omega

def ltIndex : ℕ → ℕ → Timed Bool
  | 0, 0 => ⟨false, 1⟩
  | 0, _ + 1 => ⟨true, 1⟩
  | _ + 1, 0 => ⟨false, 1⟩
  | i + 1, n + 1 =>
    let t := ltIndex i n
    ⟨t.output, t.time + 1⟩

theorem ltIndex_output (i n : ℕ) : (ltIndex i n).output = true ↔ i < n := by
  induction i generalizing n <;> cases n <;> simp [ltIndex, *]

theorem ltIndex_time (i n : ℕ) : (ltIndex i n).time ≤ i + 1 := by
  induction i generalizing n with
  | zero => cases n <;> exact le_rfl
  | succ i ih =>
    cases n with
    | zero => simp [ltIndex]
    | succ n => simpa only [ltIndex, Nat.succ_eq_add_one] using Nat.add_le_add_right (ih n) 1

def validate (f : Raw) : Timed Bool :=
  scan (scan (fun l : Literal Nat => ltIndex l.1 f.varCount) (· && ·) true) (· && ·) true
    f.clauses

theorem validate_iff (f : Raw) : (validate f).output = true ↔ f.WellFormed := by
  simp [validate, scan_all, ltIndex_output, Raw.WellFormed, List.all_eq_true]

theorem validate_time (f : Raw) : (validate f).time ≤ formulaSize f.clauses := by
  apply scan_time
  intro c _
  apply scan_time
  intro l _
  exact (ltIndex_time l.1 f.varCount).trans (by unfold literalSize; omega)

/-- When the header is exhausted, inspect whether the certificate ends there. -/
def lengthMatches : ℕ → List Bool → Timed Bool
  | 0, [] => ⟨true, 1⟩
  | 0, _ :: _ => ⟨false, 1⟩
  | _ + 1, [] => ⟨false, 1⟩
  | n + 1, _ :: xs =>
    let t := lengthMatches n xs
    ⟨t.output, t.time + 1⟩

theorem lengthMatches_output (n : ℕ) (xs : List Bool) :
    (lengthMatches n xs).output = true ↔ xs.length = n := by
  induction n generalizing xs <;> cases xs <;> simp [lengthMatches, *]

theorem lengthMatches_time (n : ℕ) (xs : List Bool) :
    (lengthMatches n xs).time ≤ n + 1 := by
  induction n generalizing xs with
  | zero => cases xs <;> exact le_rfl
  | succ n ih =>
    cases xs with
    | nil => simp [lengthMatches]
    | cons x xs => simpa only [lengthMatches, Nat.succ_eq_add_one] using
        Nat.add_le_add_right (ih xs) 1

def seek : ℕ → List Bool → Timed (Option Bool)
  | _, [] => ⟨none, 1⟩
  | 0, x :: _ => ⟨some x, 1⟩
  | i + 1, _ :: xs =>
    let t := seek i xs
    ⟨t.output, t.time + 1⟩

theorem seek_output (i : ℕ) (xs : List Bool) : (seek i xs).output = xs[i]? := by
  induction i generalizing xs <;> cases xs <;> simp [seek, *]

theorem seek_time (i : ℕ) (xs : List Bool) : (seek i xs).time ≤ i + 1 := by
  induction i generalizing xs with
  | zero => cases xs <;> exact le_rfl
  | succ i ih =>
    cases xs with
    | nil => simp [seek]
    | cons x xs => simpa only [seek, Nat.succ_eq_add_one] using Nat.add_le_add_right (ih xs) 1

def valuation (a : List Bool) (i : ℕ) : Bool := a[i]?.getD false

def testLiteral (a : List Bool) (l : Literal Nat) : Timed Bool :=
  let look := seek l.1 a
  ⟨look.output == some l.2, look.time + 1⟩

theorem testLiteral_output (a : List Bool) (l : Literal Nat) (h : l.1 < a.length) :
    (testLiteral a l).output = true ↔ valuation a l.1 = l.2 := by
  simp [testLiteral, seek_output, valuation, List.getElem?_eq_getElem h]

def evaluate (f : Raw) (a : List Bool) : Timed Bool :=
  scan (scan (testLiteral a) (· || ·) false) (· && ·) true f.clauses

theorem evaluate_iff (f : Raw) (a : List Bool) (wf : f.WellFormed) (len : a.length = f.varCount) :
    (evaluate f a).output = true ↔ Satisfies f.clauses (valuation a) := by
  simp only [evaluate, scan_all, scan_any, List.all_eq_true, List.any_eq_true, Satisfies]
  exact forall₂_congr fun c hc => exists_congr fun l => and_congr_right fun hl =>
    testLiteral_output a l (by rw [len]; exact wf c hc l hl)

theorem evaluate_time (f : Raw) (a : List Bool) : (evaluate f a).time ≤ formulaSize f.clauses := by
  apply scan_time
  intro c _
  apply scan_time
  intro l _
  exact Nat.add_le_add_right (seek_time l.1 a) 1

def checkRaw (f : Raw) (a : List Bool) : Timed Bool :=
  let len := lengthMatches f.varCount a
  if len.output then
    let valid := validate f
    let truth := evaluate f a
    ⟨valid.output && truth.output, len.time + valid.time + truth.time + 3⟩
  else
    ⟨false, len.time + 1⟩

theorem checkRaw_iff (f : Raw) (a : List Bool) :
    (checkRaw f a).output = true ↔
      a.length = f.varCount ∧ f.WellFormed ∧ Satisfies f.clauses (valuation a) := by
  dsimp only [checkRaw]
  split
  next h =>
    have len := (lengthMatches_output f.varCount a).mp h
    simp only [Bool.and_eq_true, validate_iff, len, true_and]
    exact and_congr_right fun wf => evaluate_iff f a wf len
  next h =>
    simp [(lengthMatches_output f.varCount a).not.mp h]

/-- The clock also bounds unsatisfiable formulae, bad references and certificates
of any length, given the raw formula and the already-present certificate spine. -/
theorem checkRaw_time (f : Raw) (a : List Bool) : (checkRaw f a).time ≤ 2 * f.size + 3 := by
  have hl := lengthMatches_time f.varCount a
  have hv := validate_time f
  have he := evaluate_time f a
  dsimp only [checkRaw, Raw.size]
  split <;> dsimp <;> omega

def problem : Problem where
  Code := Raw
  WF := Raw.WellFormed
  Witness _ := List Bool
  Eligible f a := a.length = f.1.varCount ∧ Satisfies f.1.clauses (valuation a)
  Forbidden _ _ := False
  Evidence _ _ := Unit
  verify f a _ := (checkRaw f.1 a).output
  verify_sound f a _ h :=
    let h := (checkRaw_iff f.1 a).mp h
    ⟨⟨h.1, h.2.2⟩, id⟩

def encoding : Encoding problem where
  size f := f.1.size
  witnessLength _ a := a.length
  evidenceLength _ _ := 0
  verifyTime f z := (checkRaw f.1 z.1).time

def budget : EvidenceBudget := ⟨id, fun _ => 0, fun n => 2 * n + 3⟩

theorem certificate_budget (f : problem.Input) (z : Fiber problem f) :
    budget.accepts encoding f z := by
  have len := ((checkRaw_iff f.1 z.1).mp z.2.accepted).1
  exact ⟨len.le.trans (by change f.1.varCount ≤ f.1.size; unfold Raw.size; omega),
    Nat.le_refl _, checkRaw_time f.1 z.1⟩

end AEC.Complexity.SAT.Clock

#print axioms AEC.Complexity.SAT.Clock.Timed
#print axioms AEC.Complexity.SAT.Clock.Raw
#print axioms AEC.Complexity.SAT.Clock.literalSize
#print axioms AEC.Complexity.SAT.Clock.listSize
#print axioms AEC.Complexity.SAT.Clock.Raw.size
#print axioms AEC.Complexity.SAT.Clock.Raw.WellFormed
#print axioms AEC.Complexity.SAT.Clock.list_length_le_size
#print axioms AEC.Complexity.SAT.Clock.listSize_append
#print axioms AEC.Complexity.SAT.Clock.listSize_le_of_each
#print axioms AEC.Complexity.SAT.Clock.scan
#print axioms AEC.Complexity.SAT.Clock.scan_all
#print axioms AEC.Complexity.SAT.Clock.scan_any
#print axioms AEC.Complexity.SAT.Clock.scan_time
#print axioms AEC.Complexity.SAT.Clock.ltIndex
#print axioms AEC.Complexity.SAT.Clock.ltIndex_output
#print axioms AEC.Complexity.SAT.Clock.ltIndex_time
#print axioms AEC.Complexity.SAT.Clock.validate
#print axioms AEC.Complexity.SAT.Clock.validate_iff
#print axioms AEC.Complexity.SAT.Clock.validate_time
#print axioms AEC.Complexity.SAT.Clock.lengthMatches
#print axioms AEC.Complexity.SAT.Clock.lengthMatches_output
#print axioms AEC.Complexity.SAT.Clock.lengthMatches_time
#print axioms AEC.Complexity.SAT.Clock.seek
#print axioms AEC.Complexity.SAT.Clock.seek_output
#print axioms AEC.Complexity.SAT.Clock.seek_time
#print axioms AEC.Complexity.SAT.Clock.valuation
#print axioms AEC.Complexity.SAT.Clock.testLiteral
#print axioms AEC.Complexity.SAT.Clock.testLiteral_output
#print axioms AEC.Complexity.SAT.Clock.evaluate
#print axioms AEC.Complexity.SAT.Clock.evaluate_iff
#print axioms AEC.Complexity.SAT.Clock.evaluate_time
#print axioms AEC.Complexity.SAT.Clock.checkRaw
#print axioms AEC.Complexity.SAT.Clock.checkRaw_iff
#print axioms AEC.Complexity.SAT.Clock.checkRaw_time
#print axioms AEC.Complexity.SAT.Clock.problem
#print axioms AEC.Complexity.SAT.Clock.encoding
#print axioms AEC.Complexity.SAT.Clock.budget
#print axioms AEC.Complexity.SAT.Clock.certificate_budget
