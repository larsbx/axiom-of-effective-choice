import BinarySATChecker

/-! Compare each index against a shared copy of the count with high zeros removed. -/
set_option warningAsError true

namespace AEC.Complexity.SAT.Binary.Compact.Linear

open Clock (Timed scan listSize)

/-- One constructor step per bit, including the decision to retain it.
Only this private comparison word is shortened. -/
def trim : Bits → Timed Bits
  | [] => ⟨[], 1⟩
  | b :: bs =>
    let t := trim bs
    ⟨if b || !t.output.isEmpty then b :: t.output else [], t.time + 1⟩

theorem trim_time (bs : Bits) : (trim bs).time = bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [trim, ih, List.length_cons]

theorem trim_empty (bs : Bits) : (trim bs).output = [] ↔ value bs = 0 := by
  induction bs with
  | nil => exact iff_of_true rfl rfl
  | cons b bs ih =>
    cases b <;> cases h : (trim bs).output <;>
      simp [trim, h, value, Bool.toNat] at ih ⊢ <;> omega

theorem trim_value (bs : Bits) : value (trim bs).output = value bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> cases h : (trim bs).output <;>
      simp [trim, h, value, Bool.toNat] at ih ⊢ <;> omega

theorem trim_fixed (bs : Bits) : (trim (trim bs).output).output = (trim bs).output := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [trim]
    dsimp only
    split
    · rename_i h
      rw [trim]
      simp only [ih, h, ite_true]
    · rfl

/-- Any nonempty suffix of a trimmed count is positive. Once the index
ends it therefore takes just one step to resolve all remaining count bits. -/
def compareWith : Bits → Bits → Bool → Timed Bool
  | [], [], tie => ⟨tie, 1⟩
  | [], _ :: _, _ => ⟨true, 1⟩
  | a :: xs, [], tie =>
    let t := compareWith xs [] (tieBit a false tie)
    ⟨t.output, t.time + 1⟩
  | a :: xs, b :: bs, tie =>
    let t := compareWith xs bs (tieBit a b tie)
    ⟨t.output, t.time + 1⟩

theorem compare_time (xs bs : Bits) (tie : Bool) :
    (compareWith xs bs tie).time = xs.length + 1 := by
  induction xs generalizing bs tie with
  | nil => cases bs <;> rfl
  | cons a xs ih => cases bs <;> simp only [compareWith, ih, List.length_cons]

theorem compare_step (a b : Bool) (xs bs : Bits) (tie : Bool) :
    (compareWith (a :: xs) (trim (b :: bs)).output tie).output =
      (compareWith xs (trim bs).output (tieBit a b tie)).output := by
  rw [trim]
  cases b <;> cases h : (trim bs).output <;> rfl

/-- Exact agreement for both strict comparison and the inclusive cap test,
including arbitrary extensions by high zeros on either side. -/
theorem compare_eq (xs bs : Bits) (tie : Bool) :
    (compareWith xs (trim bs).output tie).output = (lessWith xs bs tie).output := by
  induction xs generalizing bs tie with
  | nil =>
    apply Bool.eq_iff_iff.mpr
    rw [lessWith_output]
    cases h : (trim bs).output with
    | nil =>
      rw [(trim_empty bs).mp h]
      simp [compareWith, value]
    | cons b tail =>
      have ne : value bs ≠ 0 := fun e => by
        have z := (trim_empty bs).mpr e
        rw [h] at z
        contradiction
      exact iff_of_true rfl (Or.inl (Nat.pos_of_ne_zero ne))
  | cons a xs ih =>
    cases bs with
    | nil =>
      rw [lessWith]
      exact ih [] (tieBit a false tie)
    | cons b bs =>
      rw [compare_step, lessWith]
      exact ih bs (tieBit a b tie)

def clause (count : Bits) (c : List (Literal Bits)) : Timed Bool :=
  scan (fun l => compareWith l.1 count false) (· && ·) true c

def body (count : Bits) (cs : CNF Bits) : Timed Bool :=
  scan (clause count) (· && ·) true cs

def validate (f : Formula) : Timed Bool :=
  let count := trim f.count
  let t := body count.output f.clauses
  ⟨t.output, count.time + t.time⟩

theorem validate_eq (f : Formula) : (validate f).output = (Binary.validate f).output := by
  apply Bool.eq_iff_iff.mpr
  simp only [validate, body, clause, Binary.validate, Clock.scan_all,
    List.all_eq_true, compare_eq]

theorem validate_correct (f : Formula) :
    (validate f).output = true ↔ f.denote.WellFormed := by
  rw [validate_eq, validate_output]

theorem clause_time (count : Bits) (c : List (Literal Bits)) :
    clauseSize c ≤ 2 * (clause count c).time ∧ (clause count c).time ≤ clauseSize c := by
  induction c with
  | nil => exact ⟨show 1 ≤ 2 by decide, Nat.le_refl _⟩
  | cons l c ih =>
    simp only [clause, scan, compare_time, clauseSize, listSize, literalSize, wordSize_eq] at ih ⊢
    omega

theorem body_time (count : Bits) (cs : CNF Bits) :
    cnfSize cs ≤ 2 * (body count cs).time ∧ (body count cs).time ≤ cnfSize cs := by
  induction cs with
  | nil => exact ⟨show 1 ≤ 2 by decide, Nat.le_refl _⟩
  | cons c cs ih =>
    have h := clause_time count c
    simp only [body, scan, cnfSize, listSize] at ih ⊢
    omega

theorem validate_linear (f : Formula) :
    f.size ≤ 2 * (validate f).time ∧ (validate f).time ≤ f.size := by
  have h := body_time (trim f.count).output f.clauses
  simp only [Formula.size, wordSize_eq, validate, trim_time]
  omega

/-- Validate a complete source, rejecting malformed framing and trailing bits. -/
def source (wire : Bits) : Timed (Option Formula) :=
  let p := parse wire
  match p.output with
  | none => ⟨none, p.time + 1⟩
  | some f =>
    let v := validate f
    ⟨if v.output then some f else none, p.time + v.time + 1⟩

theorem source_iff (wire : Bits) (f : Formula) :
    (source wire).output = some f ↔ (parse wire).output = some f ∧ f.denote.WellFormed := by
  cases hp : (parse wire).output with
  | none => simp [source, hp]
  | some g =>
    simp only [source, hp, Option.some.injEq]
    split
    · rename_i hv
      have := (validate_correct g).mp hv
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨rfl, this⟩
      · exact And.left
    · rename_i hv
      constructor
      · intro he; contradiction
      · rintro ⟨rfl, wf⟩
        exact False.elim (hv ((validate_correct _).mpr wf))

theorem source_time (wire : Bits) : (source wire).time ≤ 2 * wire.length + 3 := by
  have p := parse_time wire
  cases hp : (parse wire).output with
  | none => simp only [source, hp]; omega
  | some f =>
    have v := (validate_linear f).2
    rw [parse_size hp] at v
    simp only [source, hp]
    omega

end AEC.Complexity.SAT.Binary.Compact.Linear

#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.trim
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.trim_time
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.trim_empty
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.trim_value
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.trim_fixed
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.compareWith
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.compare_time
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.compare_step
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.compare_eq
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.clause
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.body
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.validate
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.validate_eq
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.validate_correct
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.clause_time
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.body_time
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.validate_linear
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.source
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.source_iff
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.source_time
