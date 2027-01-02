import CompactSATSize
import CompactSATContracts

/-! Amortized binary arithmetic and the cost of validating the source wire. -/
set_option warningAsError true

namespace AEC.Complexity.SAT.Binary.Compact

open Clock (listSize scan)

def ones : Bits → Nat
  | [] => 0
  | b :: bs => b.toNat + ones bs

theorem ones_le (bs : Bits) : ones bs ≤ bs.length := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    cases b <;> simp only [ones, Bool.toNat_true, Bool.toNat_false, List.length_cons] <;> omega

theorem increment_cost (bs : Bits) :
    (increment bs).time + ones (increment bs).output = 2 + ones bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [increment, ones, Bool.toNat_true, Bool.toNat_false] <;> omega

theorem fresh_cost (bs : Bits) (rs : List Unit) :
    (fresh bs rs).time + ones (fresh bs rs).output.1 = 1 + 24 * rs.length + ones bs := by
  induction rs generalizing bs with
  | nil => rfl
  | cons u rs ih =>
    have a := increment_cost bs
    have b := increment_cost (increment bs).output
    specialize ih (increment (increment bs).output).output
    simp only [fresh, List.length_cons]
    omega

theorem borrow_cost (bs : Bits) :
    match (predecessor bs).output with
    | none => (predecessor bs).time = bs.length + 1 ∧ ones bs = 0
    | some q => (predecessor bs).time + ones bs = 2 + ones q ∧ q.length = bs.length := by
  induction bs with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    cases b with
    | true =>
      change 1 + (1 + ones bs) = 2 + (0 + ones bs) ∧ (false :: bs).length = (true :: bs).length
      exact ⟨by omega, rfl⟩
    | false =>
      cases h : (predecessor bs).output <;>
        simp only [predecessor, h, Option.map_none, Option.map_some, ones, Bool.toNat_true,
          Bool.toNat_false, List.length_cons] at ih ⊢ <;> omega

/-- The final zero test scans every bit, including high zeros. At the
cap the zero test has one extra branch charge. -/
theorem decode_cost (bs : Bits) (b : Nat) (ok : value bs ≤ b) :
    (decodeCapped bs b).time + ones bs =
      5 * value bs + bs.length + 2 + (if value bs = b then 1 else 0) := by
  induction b generalizing bs with
  | zero =>
    have z := (predecessor_spec bs).1.mpr (show value bs = 0 by omega)
    have t := borrow_cost bs
    simp only [decodeCapped, z] at t ⊢
    split <;> omega
  | succ b ih =>
    have t := borrow_cost bs
    cases h : (predecessor bs).output with
    | none =>
      have z := (predecessor_spec bs).1.mp h
      simp only [decodeCapped, h] at t ⊢
      split <;> omega
    | some q =>
      have eq := ((predecessor_spec bs).2.1 q h).1
      specialize ih q (by omega)
      simp only [decodeCapped, h, ← eq, Nat.succ.injEq] at t ⊢
      omega

/-- A refused request never scans more than cap + 1 predecessors. -/
theorem decode_overflow (bs : Bits) (b : Nat) (over : b < value bs) :
    (decodeCapped bs b).time + ones bs ≤ 5 * b + bs.length + 4 := by
  induction b generalizing bs with
  | zero =>
    have t := borrow_cost bs
    cases h : (predecessor bs).output with
    | none => have := (predecessor_spec bs).1.mp h; omega
    | some q =>
      have := ones_le q
      simp only [decodeCapped, h] at t ⊢
      omega
  | succ b ih =>
    have t := borrow_cost bs
    cases h : (predecessor bs).output with
    | none => have := (predecessor_spec bs).1.mp h; omega
    | some q =>
      have := ((predecessor_spec bs).2.1 q h).1
      specialize ih q (by omega)
      simp only [decodeCapped, h] at t ⊢
      omega

theorem refusal_linear {cap : Nat} {x : Request} (h : cap < value x.pairs) :
    (bounded cap x).time ≤ 5 * cap + x.pairs.length + 6 := by
  have out := (decodeCapped_spec x.pairs cap).1
  simp only [Nat.not_le_of_gt h, ite_false] at out
  have := decode_overflow x.pairs cap h
  simp only [bounded, out]
  omega

/-- Every literal comparison scans the entire count word. -/
theorem compare_floor (bs count : Bits) (tie : Bool) :
    count.length ≤ (lessWith bs count tie).time := by
  induction count generalizing bs tie with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    cases bs with
    | nil =>
      have := ih [] (tieBit false c tie)
      rw [lessWith]
      simp only [List.length_cons]
      omega
    | cons b bs =>
      have := ih bs (tieBit b c tie)
      rw [lessWith]
      simp only [List.length_cons]
      omega

def literals : CNF Bits → Nat
  | [] => 0
  | c :: cs => c.length + literals cs

theorem clause_cost (count : Bits) (c : List (Literal Bits)) :
    let t := (scan (fun l : Literal Bits => lessWith l.1 count false) (· && ·) true c).time
    c.length * count.length ≤ t ∧ t ≤ c.length * count.length + clauseSize c := by
  induction c with
  | nil => simp [scan, clauseSize, listSize]
  | cons l c ih =>
    have lo := compare_floor l.1 count false
    have hi := lessWith_time l.1 count false
    simp only [scan, clauseSize, listSize, literalSize, wordSize_eq, List.length_cons,
      Nat.succ_mul] at ih ⊢
    omega

theorem validation_cost (f : Formula) :
    literals f.clauses * f.count.length ≤ (validate f).time ∧
    (validate f).time ≤ literals f.clauses * f.count.length + cnfSize f.clauses := by
  cases f with
  | mk count cs =>
    simp only [validate]
    induction cs with
    | nil => simp [literals, scan, cnfSize, listSize]
    | cons c cs ih =>
      have h := clause_cost count c
      simp only [literals, Nat.add_mul, scan, cnfSize, listSize] at ih ⊢
      dsimp only at h
      omega

/-- Separate validation from generation and writing. This identity retains
the carry potential even if the count crosses several width boundaries. -/
theorem expand_cost {x : Request} {f : Formula} {out : Bits}
    (hp : (parse x.input).output = some f) (h : (expand x).output = some out) :
    let last := (fresh f.count (List.replicate (value x.pairs) ())).output.1
    (validate f).time + out.length ≤ (expand x).time ∧
    (expand x).time + ones last =
      (parse x.input).time + (validate f).time + out.length +
        f.clauses.length + 24 * value x.pairs + ones f.count + 6 := by
  cases hv : (validate f).output with
  | false => simp [expand, pad, hp, padTree, hv] at h
  | true =>
    simp only [expand, pad, hp, padTree, hv, ite_true, Option.some.injEq] at h
    rw [← h]
    have t := fresh_cost f.count (List.replicate (value x.pairs) ())
    rw [List.length_replicate] at t
    simp only [expand, pad, hp, padTree, hv, ite_true, (writeFormula_spec _ _).1,
      (writeFormula_spec _ _).2, List.length_nil, Nat.add_zero, construct,
      (Clock.appendTimed_spec _ _).2]
    omega

def comparisonWork (f : Formula) : Nat := literals f.clauses * f.count.length

theorem expand_tight {x : Request} {f : Formula} {out : Bits}
    (hp : (parse x.input).output = some f) (h : (expand x).output = some out) :
    comparisonWork f + out.length ≤ (expand x).time ∧
    (expand x).time + 8 * value x.pairs ≤ comparisonWork f + 4 * out.length + 8 := by
  obtain ⟨lo, eq⟩ := expand_cost hp h
  have p := parse_time x.input
  have w := ones_le f.count
  have len : f.clauses.length ≤ cnfSize f.clauses := Clock.list_length_le_size _ _
  have s := parse_size hp
  simp only [Formula.size, wordSize_eq] at s
  have floor := (explicit_floor h).1
  obtain ⟨v, u⟩ := validation_cost f
  unfold comparisonWork
  omega

theorem ones_value (bs : Bits) : ones bs ≤ value bs := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    simp only [ones, value]
    omega

theorem admitted_time {x : Request} {cap : Nat} (ok : value x.pairs ≤ cap) :
    (bounded cap x).time + ones x.pairs =
      (expand x).time + 5 * value x.pairs + x.pairs.length + 5 +
        (if value x.pairs = cap then 1 else 0) := by
  have h := decode_cost x.pairs cap ok
  simp only [bounded, (decodeCapped_spec _ _).1, ok, ite_true, expand]
  omega

/-- End-to-end clock for a successful capped run, including preparation
of all the pair markers. The cap itself need not be close to the request. -/
theorem bounded_tight {x : Request} {f : Formula} {out : Bits} {cap : Nat}
    (hp : (parse x.input).output = some f) (h : (expand x).output = some out)
    (ok : value x.pairs ≤ cap) :
    x.pairs.length + comparisonWork f + out.length ≤ (bounded cap x).time ∧
    (bounded cap x).time ≤ x.pairs.length + comparisonWork f + 4 * out.length + 14 := by
  have t := admitted_time (x := x) ok
  have w := ones_value x.pairs
  obtain ⟨lo, hi⟩ := expand_tight hp h
  split at t <;> omega

/-- If the source fails, the reference call pays no construction cost. -/
theorem invalid_time {x : Request} (h : (expand x).output = none) :
    (expand x).time ≤ x.input.length * (x.input.length + 2) + x.input.length + 5 := by
  have p := parse_time x.input
  cases hp : (parse x.input).output with
  | none =>
    simp only [expand, pad, hp]
    omega
  | some f =>
    cases hv : (validate f).output with
    | true => simp [expand, pad, hp, padTree, hv] at h
    | false =>
      have t := Nat.le_trans (validate_time f)
        (Nat.mul_le_mul (cnfSize_le_size f) (Nat.add_le_add_right (count_width_le_size f) 2))
      rw [parse_size hp] at t
      simp only [expand, pad, hp, padTree, hv, Bool.false_eq_true, ite_false]
      omega

end AEC.Complexity.SAT.Binary.Compact

#print axioms AEC.Complexity.SAT.Binary.Compact.ones
#print axioms AEC.Complexity.SAT.Binary.Compact.ones_le
#print axioms AEC.Complexity.SAT.Binary.Compact.increment_cost
#print axioms AEC.Complexity.SAT.Binary.Compact.fresh_cost
#print axioms AEC.Complexity.SAT.Binary.Compact.borrow_cost
#print axioms AEC.Complexity.SAT.Binary.Compact.decode_cost
#print axioms AEC.Complexity.SAT.Binary.Compact.decode_overflow
#print axioms AEC.Complexity.SAT.Binary.Compact.refusal_linear
#print axioms AEC.Complexity.SAT.Binary.Compact.compare_floor
#print axioms AEC.Complexity.SAT.Binary.Compact.literals
#print axioms AEC.Complexity.SAT.Binary.Compact.clause_cost
#print axioms AEC.Complexity.SAT.Binary.Compact.validation_cost
#print axioms AEC.Complexity.SAT.Binary.Compact.expand_cost
#print axioms AEC.Complexity.SAT.Binary.Compact.comparisonWork
#print axioms AEC.Complexity.SAT.Binary.Compact.expand_tight
#print axioms AEC.Complexity.SAT.Binary.Compact.ones_value
#print axioms AEC.Complexity.SAT.Binary.Compact.admitted_time
#print axioms AEC.Complexity.SAT.Binary.Compact.bounded_tight
#print axioms AEC.Complexity.SAT.Binary.Compact.invalid_time
