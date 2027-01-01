import BinarySATWire

/-! Scans and arithmetic operate on the binary words, never on their decoded values. -/
set_option warningAsError true

namespace AEC.Complexity.SAT.Binary

open Clock (Timed)

def tieBit (a b tie : Bool) : Bool := if a == b then tie else !a

/-- Higher bits take precedence over the comparison accumulated on lower bits. -/
def lessWith : Bits → Bits → Bool → Timed Bool
  | [], [], tie => ⟨tie, 1⟩
  | a :: xs, [], tie =>
    let t := lessWith xs [] (tieBit a false tie)
    ⟨t.output, t.time + 1⟩
  | [], b :: bs, tie =>
    let t := lessWith [] bs (tieBit false b tie)
    ⟨t.output, t.time + 1⟩
  | a :: xs, b :: bs, tie =>
    let t := lessWith xs bs (tieBit a b tie)
    ⟨t.output, t.time + 1⟩
termination_by a b _ => a.length + b.length

private theorem step_compare (a b tie : Bool) (hi hj : ℕ) :
    (hi < hj ∨ hi = hj ∧ tieBit a b tie = true) ↔
      (a.toNat + 2 * hi < b.toNat + 2 * hj ∨
        a.toNat + 2 * hi = b.toNat + 2 * hj ∧ tie = true) := by
  cases a <;> cases b <;> cases tie <;> simp [tieBit, Bool.toNat] <;> omega

theorem lessWith_output (a b : Bits) (tie : Bool) :
    (lessWith a b tie).output = true ↔ value a < value b ∨ value a = value b ∧ tie = true := by
  cases a with
  | nil =>
    cases b with
    | nil => simp [lessWith, value]
    | cons y ys =>
      rw [lessWith]
      exact (lessWith_output [] ys (tieBit false y tie)).trans
        (by simpa [value, Bool.toNat] using step_compare false y tie 0 (value ys))
  | cons x xs =>
    cases b with
    | nil =>
      rw [lessWith]
      exact (lessWith_output xs [] (tieBit x false tie)).trans
        (by simpa [value, Bool.toNat] using step_compare x false tie (value xs) 0)
    | cons y ys =>
      rw [lessWith]
      exact (lessWith_output xs ys (tieBit x y tie)).trans (step_compare x y tie (value xs) (value ys))
termination_by a.length + b.length

theorem lessWith_time (a b : Bits) (tie : Bool) :
    (lessWith a b tie).time ≤ a.length + b.length + 1 := by
  cases a with
  | nil =>
    cases b with
    | nil => simp [lessWith]
    | cons y ys =>
      have ih := lessWith_time [] ys (tieBit false y tie)
      simp only [List.length_nil] at ih
      simp only [lessWith, List.length_nil, List.length_cons]
      omega
  | cons x xs =>
    cases b with
    | nil =>
      have ih := lessWith_time xs [] (tieBit x false tie)
      simp only [List.length_nil] at ih
      simp only [lessWith, List.length_nil, List.length_cons]
      omega
    | cons y ys =>
      have ih := lessWith_time xs ys (tieBit x y tie)
      simp only [lessWith, List.length_cons]
      omega
termination_by a.length + b.length

def increment : Bits → Timed Bits
  | [] => ⟨[true], 1⟩
  | false :: bs => ⟨true :: bs, 1⟩
  | true :: bs =>
    let t := increment bs
    ⟨false :: t.output, t.time + 1⟩

theorem increment_spec (bs : Bits) :
    value (increment bs).output = value bs + 1 ∧
      (increment bs).output.length ≤ bs.length + 1 ∧ (increment bs).time ≤ bs.length + 1 := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b with
    | false => simp [increment, value, Bool.toNat]; omega
    | true =>
      obtain ⟨v, len, steps⟩ := ih
      simp only [increment, value, Bool.toNat_true, Bool.toNat_false, List.length_cons]
      exact ⟨by omega, by omega, by omega⟩

/-- A failed borrow means the entire word denotes zero. Width never grows. -/
def predecessor : Bits → Timed (Option Bits)
  | [] => ⟨none, 1⟩
  | true :: bs => ⟨some (false :: bs), 1⟩
  | false :: bs =>
    let t := predecessor bs
    ⟨t.output.map (true :: ·), t.time + 1⟩

theorem predecessor_spec (bs : Bits) :
    ((predecessor bs).output = none ↔ value bs = 0) ∧
    (∀ p, (predecessor bs).output = some p → value p + 1 = value bs ∧ p.length ≤ bs.length) ∧
      (predecessor bs).time ≤ bs.length + 1 := by
  induction bs with
  | nil => simp [predecessor, value]
  | cons b bs ih =>
    obtain ⟨zero, prev, steps⟩ := ih
    cases b with
    | false =>
      cases h : (predecessor bs).output with
      | none =>
        have zv := zero.mp h
        simp [predecessor, h, value, Bool.toNat, zv]
        omega
      | some p =>
        obtain ⟨val, len⟩ := prev p h
        have nz : value (false :: bs) ≠ 0 := by simp [value, Bool.toNat]; omega
        refine ⟨by simp [predecessor, h, nz], ?_, ?_⟩
        · intro q hq
          have eq : true :: p = q := by simpa [predecessor, h] using hq
          subst q
          simp only [value, Bool.toNat_true, Bool.toNat_false, List.length_cons]
          exact ⟨by omega, by omega⟩
        · simpa only [predecessor, List.length_cons] using Nat.add_le_add_right steps 1
    | true =>
      refine ⟨by simp [predecessor, value, Bool.toNat], ?_, by simp [predecessor]⟩
      intro p hp
      have eq : false :: bs = p := Option.some.inj hp
      subst p
      simp [value, Bool.toNat]
      omega

def seek (idx : Bits) : List Bool → Timed (Option Bool)
  | [] => ⟨none, 1⟩
  | b :: bs =>
    let p := predecessor idx
    match p.output with
    | none => ⟨some b, p.time + 1⟩
    | some prev =>
      let r := seek prev bs
      ⟨r.output, p.time + r.time + 1⟩

theorem seek_output (idx : Bits) (a : List Bool) : (seek idx a).output = a[value idx]? := by
  induction a generalizing idx with
  | nil => simp [seek]
  | cons b bs ih =>
    obtain ⟨zero, prev, _⟩ := predecessor_spec idx
    cases h : (predecessor idx).output with
    | none => simp [seek, h, zero.mp h]
    | some p =>
      have e : value idx = value p + 1 := (prev p h).1.symm
      simp [seek, h, ih, e]

theorem seek_time (idx : Bits) (a : List Bool) :
    (seek idx a).time ≤ (a.length + 1) * (idx.length + 2) := by
  induction a generalizing idx with
  | nil => simp [seek]
  | cons b bs ih =>
    obtain ⟨_, prev, steps⟩ := predecessor_spec idx
    cases h : (predecessor idx).output with
    | none =>
      simp only [seek, h, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    | some p =>
      have len := (prev p h).2
      have rest := (ih p).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right len 2))
      simp only [seek, h, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Check the header by consuming the certificate, with one binary borrow per bit. -/
def exactLength (count : Bits) : List Bool → Timed Bool
  | [] =>
    let p := predecessor count
    ⟨p.output.isNone, p.time + 1⟩
  | _ :: bs =>
    let p := predecessor count
    match p.output with
    | none => ⟨false, p.time + 1⟩
    | some prev =>
      let r := exactLength prev bs
      ⟨r.output, p.time + r.time + 1⟩

theorem exactLength_output (count : Bits) (a : List Bool) :
    (exactLength count a).output = true ↔ a.length = value count := by
  induction a generalizing count with
  | nil =>
    have zero := (predecessor_spec count).1
    simpa [exactLength, zero] using (eq_comm : value count = 0 ↔ 0 = value count)
  | cons b bs ih =>
    obtain ⟨zero, prev, _⟩ := predecessor_spec count
    cases h : (predecessor count).output with
    | none => simp [exactLength, h, zero.mp h]
    | some p =>
      have e : value count = value p + 1 := (prev p h).1.symm
      simp [exactLength, h, ih, e]

theorem exactLength_time (count : Bits) (a : List Bool) :
    (exactLength count a).time ≤ (a.length + 1) * (count.length + 2) := by
  induction a generalizing count with
  | nil =>
    have steps := (predecessor_spec count).2.2
    simp only [exactLength, List.length_nil, Nat.zero_add, Nat.one_mul]
    omega
  | cons b bs ih =>
    obtain ⟨_, prev, steps⟩ := predecessor_spec count
    cases h : (predecessor count).output with
    | none =>
      simp only [exactLength, h, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    | some p =>
      have len := (prev p h).2
      have rest := (ih p).trans
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right len 2))
      simp only [exactLength, h, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega

end AEC.Complexity.SAT.Binary

#print axioms AEC.Complexity.SAT.Binary.tieBit
#print axioms AEC.Complexity.SAT.Binary.lessWith
#print axioms AEC.Complexity.SAT.Binary.lessWith_output
#print axioms AEC.Complexity.SAT.Binary.lessWith_time
#print axioms AEC.Complexity.SAT.Binary.increment
#print axioms AEC.Complexity.SAT.Binary.increment_spec
#print axioms AEC.Complexity.SAT.Binary.predecessor
#print axioms AEC.Complexity.SAT.Binary.predecessor_spec
#print axioms AEC.Complexity.SAT.Binary.seek
#print axioms AEC.Complexity.SAT.Binary.seek_output
#print axioms AEC.Complexity.SAT.Binary.seek_time
#print axioms AEC.Complexity.SAT.Binary.exactLength
#print axioms AEC.Complexity.SAT.Binary.exactLength_output
#print axioms AEC.Complexity.SAT.Binary.exactLength_time
