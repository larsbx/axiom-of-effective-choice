import BinarySATPadding

/-! Compact pair requests and the cost of spelling out the padded SAT wire. -/
set_option warningAsError true

namespace AEC.Complexity.SAT.Binary.Compact

open Clock (Timed listSize)

/-- Two separately supplied bit strings. Zero extensions cost space like any other bit. -/
structure Request where
  input : Bits
  pairs : Bits

def Request.size (x : Request) : Nat := x.input.length + x.pairs.length

/-- Reference semantics only. Bounded consumers must check the request first. -/
def expand (x : Request) : Timed (Option Bits) :=
  pad x.input (List.replicate (value x.pairs) ())

theorem expand_correct (x : Request) :
    (∃ a, (check x.input a).output = true) ↔
      ∃ out a, (expand x).output = some out ∧ (check out a).output = true :=
  pad_correct _ _

theorem value_bound (bs : Bits) : value bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [value, Bool.toNat_false, Bool.toNat_true, List.length_cons,
      Nat.pow_succ] <;> omega

theorem increment_width (bs : Bits) : bs.length ≤ (increment bs).output.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [increment, List.length_cons] <;> omega

/-- Two clause markers, two terminators, four literal markers, four signs and
four word terminators per pair, before counting the reference digits. -/
theorem fresh_floor (bs : Bits) (rs : List Unit) :
    bs.length ≤ (fresh bs rs).output.1.length ∧
    1 + 16 * rs.length ≤ cnfSize (fresh bs rs).output.2 := by
  induction rs generalizing bs with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons u rs ih =>
    let i := (increment bs).output
    let j := (increment i).output
    obtain ⟨width, body⟩ := ih j
    refine ⟨Nat.le_trans (increment_width bs) (Nat.le_trans (increment_width i) width), ?_⟩
    change 1 + 16 * (rs.length + 1) ≤ cnfSize
      ([(bs, true), (i, true)] :: [(bs, false), (i, false)] :: (fresh j rs).output.2)
    simp only [cnfSize, clauseSize, listSize, literalSize, wordSize_eq] at body ⊢
    omega

theorem construct_floor (f : Formula) (rs : List Unit) :
    f.size + 16 * rs.length ≤ (construct f rs).output.size := by
  obtain ⟨width, body⟩ := fresh_floor f.count rs
  have joined : cnfSize (f.clauses ++ (fresh f.count rs).output.2) + 1 =
      cnfSize f.clauses + cnfSize (fresh f.count rs).output.2 :=
    Clock.listSize_append _ _ _
  simp only [construct, Formula.size, (Clock.appendTimed_spec _ _).1, wordSize_eq]
  omega

/-- This includes the original wire even when its fields are zero-extended. -/
theorem explicit_floor {x : Request} {out : Bits} (h : (expand x).output = some out) :
    x.input.length + 16 * value x.pairs ≤ out.length ∧ out.length ≤ (expand x).time := by
  let rs := List.replicate (value x.pairs) ()
  change (pad x.input rs).output = some out at h
  cases hp : (parse x.input).output with
  | none => simp [pad, hp] at h
  | some f =>
    cases hv : (validate f).output with
    | false => simp [pad, hp, padTree, hv] at h
    | true =>
      have eq : (writeFormula (construct f rs).output []).output = out := by
        simpa [pad, hp, padTree, hv] using h
      subst out
      obtain ⟨len, steps⟩ := writeFormula_spec (construct f rs).output []
      have lower := construct_floor f rs
      rw [parse_size hp, show rs.length = value x.pairs from List.length_replicate] at lower
      change _ ∧ _ ≤ (pad x.input rs).time
      simp only [pad, hp, padTree, hv, ite_true, len, steps, List.length_nil, Nat.add_zero]
      omega

def padBound (s k : Nat) : Nat :=
  s * (s + 2) + 3 * s + k * (2 * (s + 2 * k) + 23) + 4 * k +
    2 * k * (4 * (s + 2 * k) + 8) + 8

theorem padBound_mono {s k n b : Nat} (hs : s ≤ n) (hk : k ≤ b) :
    padBound s k ≤ padBound n b := by
  unfold padBound
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul hs (by omega)) (by omega))
    (Nat.mul_le_mul hk (by omega))) (by omega)) (Nat.mul_le_mul (by omega) (by omega)))
    (Nat.le_refl _)

theorem expand_time (x : Request) :
    (expand x).time ≤ padBound x.input.length (2 ^ x.pairs.length - 1) := by
  have h : (expand x).time ≤ padBound x.input.length (value x.pairs) := by
    simpa only [List.length_replicate, padBound, expand] using
      pad_time x.input (List.replicate (value x.pairs) ())
  exact Nat.le_trans h (padBound_mono (Nat.le_refl _) (by have := value_bound x.pairs; omega))

/-- The valid empty CNF with request 00...01 (least significant digit first). -/
def spike (m : Nat) : Request :=
  ⟨(writeFormula ⟨[], []⟩ []).output, List.replicate m false ++ [true]⟩

theorem spike_spec (m : Nat) :
    (spike m).size = m + 3 ∧ value (spike m).pairs = 2 ^ m ∧
    (check (spike m).input []).output = true := by
  refine ⟨?_, ?_, ?_⟩
  · change 2 + (List.replicate m false ++ [true]).length = m + 3
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  · induction m with
    | zero => rfl
    | succ m ih =>
      change 0 + 2 * value (spike m).pairs = _
      rw [ih, Nat.pow_succ, Nat.mul_comm, Nat.zero_add]
  · simp only [spike, check, parse_roundtrip, checkTree_correct]
    decide

theorem exponential (m : Nat) :
    ∃ out, (expand (spike m)).output = some out ∧
      2 + 16 * 2 ^ m ≤ out.length ∧ out.length ≤ (expand (spike m)).time := by
  obtain ⟨_, val, ok⟩ := spike_spec m
  obtain ⟨out, _, h, _⟩ := (expand_correct (spike m)).mp ⟨[], ok⟩
  refine ⟨out, h, ?_⟩
  rw [← val]
  exact explicit_floor h

/-- Arbitrarily far out, the compact request defeats any fixed polynomial envelope. -/
theorem beats_polynomial (c d cutoff : Nat) :
    ∃ m ≥ cutoff, c * (m + 3) ^ d < 2 ^ m := by
  let t := c + d + cutoff + 4
  let r := t + 2
  let m := 2 ^ (r + r)
  have ht : t < 2 ^ t := Nat.lt_two_pow_self
  have hr : 2 * r + 1 ≤ 2 ^ r := by
    dsimp only [r]
    rw [Nat.pow_succ, Nat.pow_succ]
    dsimp only [t] at *
    omega
  have large : r + r < m := Nat.lt_two_pow_self
  have side : m + 3 ≤ 2 ^ (r + r + 1) := by
    rw [Nat.pow_succ]
    change m + 3 ≤ m * 2
    dsimp only [r, t] at *
    omega
  have exponent : r + (r + r + 1) * d < m := by
    have rect := Nat.mul_le_mul (show r + r + 1 ≤ 2 ^ r by omega)
      (show d + 1 ≤ 2 ^ r by dsimp only [r, t] at *; omega)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_add] at rect
    unfold m
    omega
  refine ⟨m, by dsimp only [r, t] at *; omega, ?_⟩
  have hc : c ≤ 2 ^ r := by dsimp only [r, t] at *; omega
  have h := Nat.mul_le_mul hc (Nat.pow_le_pow_left side d)
  rw [← Nat.pow_mul, ← Nat.pow_add] at h
  exact Nat.lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide) exponent)

end AEC.Complexity.SAT.Binary.Compact

#print axioms AEC.Complexity.SAT.Binary.Compact.Request
#print axioms AEC.Complexity.SAT.Binary.Compact.Request.size
#print axioms AEC.Complexity.SAT.Binary.Compact.expand
#print axioms AEC.Complexity.SAT.Binary.Compact.expand_correct
#print axioms AEC.Complexity.SAT.Binary.Compact.value_bound
#print axioms AEC.Complexity.SAT.Binary.Compact.increment_width
#print axioms AEC.Complexity.SAT.Binary.Compact.fresh_floor
#print axioms AEC.Complexity.SAT.Binary.Compact.construct_floor
#print axioms AEC.Complexity.SAT.Binary.Compact.explicit_floor
#print axioms AEC.Complexity.SAT.Binary.Compact.padBound
#print axioms AEC.Complexity.SAT.Binary.Compact.padBound_mono
#print axioms AEC.Complexity.SAT.Binary.Compact.expand_time
#print axioms AEC.Complexity.SAT.Binary.Compact.spike
#print axioms AEC.Complexity.SAT.Binary.Compact.spike_spec
#print axioms AEC.Complexity.SAT.Binary.Compact.exponential
#print axioms AEC.Complexity.SAT.Binary.Compact.beats_polynomial
