import BinarySATArithmetic

/-! Certificate checking uses binary scans and is total on arbitrary wire inputs. -/
set_option warningAsError true

namespace AEC.Complexity.SAT.Binary

open Clock (Timed scan scan_all scan_any scan_time listSize)

theorem scan_scaled (test : α → Timed Bool) (combine : Bool → Bool → Bool) (zero : Bool)
    (weight : α → ℕ) (xs : List α) (f : ℕ) (pos : 1 ≤ f)
    (h : ∀ x ∈ xs, (test x).time ≤ weight x * f) :
    (scan test combine zero xs).time ≤ listSize weight xs * f := by
  apply (scan_time test combine zero (fun x => weight x * f) xs h).trans
  clear h
  induction xs with
  | nil => simpa [listSize] using pos
  | cons x xs ih =>
    simp only [listSize, Nat.add_mul, Nat.one_mul]
    omega

def validate (f : Formula) : Timed Bool :=
  scan (scan (fun l : Literal Bits => lessWith l.1 f.count false) (· && ·) true)
    (· && ·) true f.clauses

theorem validate_output (f : Formula) : (validate f).output = true ↔ f.denote.WellFormed := by
  simp only [validate, scan_all, List.all_eq_true, lessWith_output, Bool.false_eq_true,
    and_false, or_false, Formula.denote, Clock.Raw.WellFormed, List.forall_mem_map]

theorem validate_time (f : Formula) : (validate f).time ≤ cnfSize f.clauses * (f.count.length + 2) := by
  apply scan_scaled _ _ _ clauseSize _ _ (by omega)
  intro c _
  apply scan_scaled _ _ _ literalSize _ _ (by omega)
  intro l _
  refine (lessWith_time l.1 f.count false).trans ?_
  let factor := f.count.length + 2
  have h : l.1.length ≤ l.1.length * factor := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left l.1.length (show 1 ≤ factor by dsimp [factor]; omega)
  calc
    l.1.length + f.count.length + 1 ≤ l.1.length + factor := by dsimp [factor]; omega
    _ ≤ l.1.length * factor + factor := Nat.add_le_add_right h _
    _ = (l.1.length + 1) * factor := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ literalSize l * factor := Nat.mul_le_mul_right _ (by simp only [literalSize, wordSize_eq]; omega)

def checkLiteral (a : List Bool) (l : Literal Bits) : Timed Bool :=
  let got := seek l.1 a
  ⟨got.output == some l.2, got.time + 1⟩

theorem checkLiteral_output (a : List Bool) (l : Literal Bits) (hi : value l.1 < a.length) :
    (checkLiteral a l).output = true ↔ Clock.valuation a (value l.1) = l.2 := by
  simp [checkLiteral, seek_output, Clock.valuation, List.getElem?_eq_getElem hi]

def evaluate (f : Formula) (a : List Bool) : Timed Bool :=
  scan (scan (checkLiteral a) (· || ·) false) (· && ·) true f.clauses

theorem evaluate_output (f : Formula) (a : List Bool)
    (wf : f.denote.WellFormed) (len : a.length = value f.count) :
    (evaluate f a).output = true ↔ Satisfies f.denote.clauses (Clock.valuation a) := by
  simp only [evaluate, scan_all, scan_any, List.all_eq_true, List.any_eq_true, Satisfies,
    Formula.denote, List.forall_mem_map]
  refine forall₂_congr fun c hc => ?_
  have hc' : c.map (fun q => (value q.1, q.2)) ∈ f.denote.clauses := List.mem_map_of_mem hc
  have literal_ok (l : Literal Bits) (hl : l ∈ c) :
      (checkLiteral a l).output = true ↔ Clock.valuation a (value l.1) = l.2 := by
    have hl' : (value l.1, l.2) ∈ c.map (fun q => (value q.1, q.2)) := List.mem_map_of_mem hl
    have bound := wf _ hc' _ hl'
    exact checkLiteral_output a l (by simpa [Formula.denote, len] using bound)
  constructor
  · rintro ⟨l, hl, truth⟩
    exact ⟨(value l.1, l.2), List.mem_map_of_mem hl, (literal_ok l hl).mp truth⟩
  · rintro ⟨l, hl, truth⟩
    obtain ⟨src, hm, rfl⟩ := List.mem_map.mp hl
    exact ⟨src, hm, (literal_ok src hm).mpr truth⟩

theorem evaluate_time (f : Formula) (a : List Bool) :
    (evaluate f a).time ≤ cnfSize f.clauses * (a.length + 2) := by
  apply scan_scaled _ _ _ clauseSize _ _ (by omega)
  intro c _
  apply scan_scaled _ _ _ literalSize _ _ (by omega)
  intro l _
  have len : l.1.length + 2 ≤ literalSize l := by simp only [literalSize, wordSize_eq]; omega
  have size : 1 ≤ literalSize l := by simp [literalSize]
  have work := (seek_time l.1 a).trans (Nat.mul_le_mul_left (a.length + 1) len)
  change (seek l.1 a).time + 1 ≤ literalSize l * (a.length + 2)
  rw [Nat.mul_comm (a.length + 1)] at work
  rw [show a.length + 2 = (a.length + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
  omega

def checkTree (f : Formula) (a : List Bool) : Timed Bool :=
  let n := exactLength f.count a
  if n.output then
    let well := validate f
    let sat := evaluate f a
    ⟨well.output && sat.output, n.time + well.time + sat.time + 3⟩
  else ⟨false, n.time + 1⟩

theorem checkTree_correct (f : Formula) (a : List Bool) :
    (checkTree f a).output = (Clock.checkRaw f.denote a).output := by
  apply Bool.eq_iff_iff.mpr
  rw [Clock.checkRaw_iff]
  dsimp only [checkTree, Formula.denote]
  split
  next h =>
    have len := (exactLength_output f.count a).mp h
    simp only [Bool.and_eq_true, validate_output, len, true_and]
    exact and_congr_right fun wf => evaluate_output f a wf len
  next h =>
    simp [(exactLength_output f.count a).not.mp h]

theorem count_width_le_size (f : Formula) : f.count.length ≤ f.size := by
  simp only [Formula.size, wordSize_eq]
  omega

theorem cnfSize_le_size (f : Formula) : cnfSize f.clauses ≤ f.size := by
  unfold Formula.size
  omega

theorem checkTree_time (f : Formula) (a : List Bool) :
    (checkTree f a).time ≤ (2 * f.size + a.length + 1) * (f.size + a.length + 2) + 3 := by
  let cap := f.size + a.length + 2
  have hn : (exactLength f.count a).time ≤ (a.length + 1) * cap :=
    (exactLength_time f.count a).trans (Nat.mul_le_mul_left _ (by
      have := count_width_le_size f
      dsimp [cap]
      omega))
  have hv : (validate f).time ≤ f.size * cap :=
    (validate_time f).trans (Nat.mul_le_mul (cnfSize_le_size f) (by
      have := count_width_le_size f
      dsimp [cap]
      omega))
  have he : (evaluate f a).time ≤ f.size * cap :=
    (evaluate_time f a).trans (Nat.mul_le_mul (cnfSize_le_size f) (by
      dsimp [cap]
      omega))
  change (checkTree f a).time ≤ (2 * f.size + (a.length + 1)) * cap + 3
  rw [Nat.add_mul, Nat.mul_assoc, Nat.two_mul]
  dsimp only [checkTree]
  split <;> dsimp only <;> omega

def check (input certificate : Bits) : Timed Bool :=
  let p := parse input
  match p.output with
  | none => ⟨false, p.time + 1⟩
  | some f =>
    let result := checkTree f certificate
    ⟨result.output, p.time + result.time + 1⟩

theorem check_correct (input a : Bits) :
    (check input a).output = true ↔ ∃ f, (parse input).output = some f ∧
      (Clock.checkRaw f.denote a).output = true := by
  cases h : (parse input).output with
  | none => simp [check, h]
  | some f => simp [check, h, checkTree_correct]

theorem parse_size {bs : Bits} {f : Formula} (h : (parse bs).output = some f) :
    f.size = bs.length := by
  have len := (writeFormula_spec f []).1
  rw [parse_sound bs f h, List.length_nil, Nat.add_zero] at len
  exact len.symm

/-- All bits of the SAT input may be malformed. The assignment is the suffix-free
bit vector supplied separately by the prover. -/
theorem check_time (input a : Bits) :
    (check input a).time ≤ input.length +
      (2 * input.length + a.length + 1) * (input.length + a.length + 2) + 6 := by
  have p := parse_time input
  dsimp only [check]
  split
  · dsimp only
    omega
  · rename_i f h
    have run := checkTree_time f a
    rw [parse_size h] at run
    dsimp only
    omega

end AEC.Complexity.SAT.Binary

#print axioms AEC.Complexity.SAT.Binary.scan_scaled
#print axioms AEC.Complexity.SAT.Binary.validate
#print axioms AEC.Complexity.SAT.Binary.validate_output
#print axioms AEC.Complexity.SAT.Binary.validate_time
#print axioms AEC.Complexity.SAT.Binary.checkLiteral
#print axioms AEC.Complexity.SAT.Binary.checkLiteral_output
#print axioms AEC.Complexity.SAT.Binary.evaluate
#print axioms AEC.Complexity.SAT.Binary.evaluate_output
#print axioms AEC.Complexity.SAT.Binary.evaluate_time
#print axioms AEC.Complexity.SAT.Binary.checkTree
#print axioms AEC.Complexity.SAT.Binary.checkTree_correct
#print axioms AEC.Complexity.SAT.Binary.count_width_le_size
#print axioms AEC.Complexity.SAT.Binary.cnfSize_le_size
#print axioms AEC.Complexity.SAT.Binary.checkTree_time
#print axioms AEC.Complexity.SAT.Binary.check
#print axioms AEC.Complexity.SAT.Binary.check_correct
#print axioms AEC.Complexity.SAT.Binary.parse_size
#print axioms AEC.Complexity.SAT.Binary.check_time
