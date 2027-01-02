import CompactSAT

/-! Exact accounting for the two references in each fresh pair. -/
set_option warningAsError true

namespace AEC.Complexity.SAT.Binary.Compact

open Clock (listSize)

/-- The empty word suffices for zero. -/
def digits (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

theorem digits_le (n w : Nat) : digits n ≤ w ↔ n < 2 ^ w := by
  by_cases h : n = 0
  · subst n
    simp only [digits, ite_true]
    exact iff_of_true (Nat.zero_le _) (Nat.pow_pos (by decide))
  · simp only [digits, h, ite_false]
    exact Nat.log2_lt h

/-- Increment widens a word only across a power of two. -/
theorem carry (bs : Bits) :
    (increment bs).output.length = bs.length ∨
      (increment bs).output.length = bs.length + 1 ∧ value bs + 1 = 2 ^ bs.length := by
  induction bs with
  | nil => right; exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    cases b with
    | false => left; rfl
    | true =>
      simp only [increment, List.length_cons, value, Bool.toNat_true, Nat.pow_succ]
      omega

theorem carry_balance (bs : Bits) :
    value (increment bs).output * (increment bs).output.length + 2 ^ bs.length =
      value bs * bs.length + 2 ^ (increment bs).output.length + bs.length := by
  rw [(increment_spec bs).1]
  rcases carry bs with h | ⟨h, e⟩
  · rw [h, Nat.succ_mul]; omega
  · rw [h, Nat.pow_succ, Nat.mul_succ, Nat.succ_mul]
    omega

/-- A closed telescoping identity. Each index digit appears twice and
takes two wire bits. The outer list terminator contributes one bit. -/
theorem fresh_balance (bs : Bits) (rs : List Unit) :
    let last := (fresh bs rs).output.1
    cnfSize (fresh bs rs).output.2 + 4 * (value bs * bs.length + 2 ^ last.length) =
      1 + 16 * rs.length + 4 * (value last * last.length + 2 ^ bs.length) := by
  induction rs generalizing bs with
  | nil => rfl
  | cons u rs ih =>
    let i := (increment bs).output
    let j := (increment i).output
    let last := (fresh j rs).output.1
    have a : value i * i.length + 2 ^ bs.length =
        value bs * bs.length + 2 ^ i.length + bs.length := carry_balance bs
    have b : value j * j.length + 2 ^ i.length =
        value i * i.length + 2 ^ j.length + i.length := carry_balance i
    specialize ih j
    change cnfSize ([(bs, true), (i, true)] :: [(bs, false), (i, false)] ::
      (fresh j rs).output.2) + 4 * (value bs * bs.length + 2 ^ last.length) =
      1 + 16 * (rs.length + 1) + 4 * (value last * last.length + 2 ^ bs.length)
    simp only [cnfSize, clauseSize, listSize, literalSize, wordSize_eq] at ih ⊢
    dsimp only [last]
    omega

theorem fresh_value (bs : Bits) (rs : List Unit) :
    value (fresh bs rs).output.1 = value bs + 2 * rs.length := by
  have h := congrArg Prod.fst (fresh_denote bs rs)
  exact h.trans (Clock.fresh_spec (value bs) rs.length).1

/-- The original width survives even if there are redundant high zeros. -/
def finalWidth (bs : Bits) (k : Nat) : Nat :=
  max bs.length (digits (value bs + 2 * k))

theorem increment_fits {bs : Bits} {w : Nat} (a : bs.length ≤ w)
    (b : value bs + 1 < 2 ^ w) : (increment bs).output.length ≤ w := by
  rcases carry bs with h | ⟨h, e⟩
  · omega
  · by_cases hw : bs.length = w
    · rw [hw] at e
      omega
    · omega

theorem fresh_fits (bs : Bits) (rs : List Unit) (w : Nat) (a : bs.length ≤ w)
    (b : value bs + 2 * rs.length < 2 ^ w) : (fresh bs rs).output.1.length ≤ w := by
  induction rs generalizing bs with
  | nil => exact a
  | cons u rs ih =>
    simp only [List.length_cons] at b
    have ha := (increment_spec bs).1
    have hb := (increment_spec (increment bs).output).1
    exact ih _ (increment_fits (increment_fits a (by omega)) (by omega)) (by omega)

theorem fresh_width_exact (bs : Bits) (rs : List Unit) :
    (fresh bs rs).output.1.length = finalWidth bs rs.length := by
  unfold finalWidth
  apply Nat.le_antisymm
  · exact fresh_fits bs rs _ (Nat.le_max_left _ _) ((digits_le _ _).mp (Nat.le_max_right _ _))
  · apply Nat.max_le.mpr
    refine ⟨(fresh_floor bs rs).1, (digits_le _ _).mpr ?_⟩
    rw [← fresh_value bs rs]
    exact value_bound _

/-- Total digits over the consecutive fresh indices, excluding the count field. -/
def indexDigits (bs : Bits) (k : Nat) : Nat :=
  let w := finalWidth bs k
  (value bs + 2 * k) * w + 2 ^ bs.length - (value bs * bs.length + 2 ^ w)

def wireLength (s : Nat) (bs : Bits) (k : Nat) : Nat :=
  s + 16 * k + 4 * indexDigits bs k + 2 * (finalWidth bs k - bs.length)

theorem fresh_exact (bs : Bits) (rs : List Unit) :
    cnfSize (fresh bs rs).output.2 = 1 + 16 * rs.length + 4 * indexDigits bs rs.length := by
  have h := fresh_balance bs rs
  dsimp only at h
  rw [fresh_value, fresh_width_exact] at h
  have floor := (fresh_floor bs rs).2
  unfold indexDigits
  dsimp only
  omega

theorem construct_exact (f : Formula) (rs : List Unit) :
    (construct f rs).output.size = wireLength f.size f.count rs.length := by
  have joined : cnfSize (f.clauses ++ (fresh f.count rs).output.2) + 1 =
      cnfSize f.clauses + cnfSize (fresh f.count rs).output.2 :=
    Clock.listSize_append _ _ _
  rw [fresh_exact] at joined
  have w : f.count.length ≤ finalWidth f.count rs.length := Nat.le_max_left _ _
  simp only [construct, Formula.size, (Clock.appendTimed_spec _ _).1, wordSize_eq,
    fresh_width_exact, wireLength]
  omega

theorem expand_exact {x : Request} {out : Bits} {f : Formula}
    (hp : (parse x.input).output = some f) (h : (expand x).output = some out) :
    out.length = wireLength x.input.length f.count (value x.pairs) := by
  cases hv : (validate f).output with
  | false => simp [expand, pad, hp, padTree, hv] at h
  | true =>
    simp only [expand, pad, hp, padTree, hv, ite_true, Option.some.injEq] at h
    rw [← h, (writeFormula_spec _ _).1, List.length_nil, Nat.add_zero,
      construct_exact, parse_size hp, List.length_replicate]

theorem pow_growth (bs : Bits) (d : Nat) :
    2 ^ bs.length + value bs * d ≤ 2 ^ (bs.length + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := value_bound bs
    rw [Nat.mul_succ, ← Nat.add_assoc bs.length d 1, Nat.pow_succ]
    omega

/-- The upper rectangle uses the final count width for every reference.
Its excess over the true digit count is at most four digits per pair. -/
theorem index_bounds (bs : Bits) (k : Nat) :
    indexDigits bs k ≤ 2 * k * finalWidth bs k ∧
    2 * k * finalWidth bs k ≤ indexDigits bs k + 4 * k := by
  let w := finalWidth bs k
  have hw : bs.length ≤ w := Nat.le_max_left _ _
  have low := pow_growth bs (w - bs.length)
  rw [Nat.add_sub_of_le hw, Nat.mul_sub] at low
  have high : 2 ^ w ≤ 2 ^ bs.length + (value bs * w - value bs * bs.length) + 4 * k := by
    by_cases eq : w = bs.length
    · rw [eq]; omega
    · have lt : bs.length < w := by omega
      have gap := Nat.mul_le_mul_left (value bs) lt
      rw [Nat.mul_succ] at gap
      have h := value_bound bs
      have e : w = digits (value bs + 2 * k) := by
        unfold w finalWidth at *
        omega
      have nz : value bs + 2 * k ≠ 0 := by
        intro hz
        simp only [hz, digits, ite_true] at e
        omega
      have bound : 2 ^ w ≤ 2 * (value bs + 2 * k) := by
        rw [e]
        simp only [digits, nz, ite_false, Nat.pow_succ]
        have := Nat.log2_self_le nz
        omega
      omega
  change ((value bs + 2 * k) * w + 2 ^ bs.length - (value bs * bs.length + 2 ^ w)) ≤
      2 * k * w ∧ 2 * k * w ≤
      ((value bs + 2 * k) * w + 2 ^ bs.length - (value bs * bs.length + 2 ^ w)) + 4 * k
  rw [Nat.add_mul]
  have := Nat.mul_le_mul_left (value bs) hw
  omega

theorem wire_bounds (s : Nat) (bs : Bits) (k : Nat) :
    let w := finalWidth bs k
    let base := s + 2 * (w - bs.length)
    base + max (16 * k) (8 * k * w) ≤ wireLength s bs k ∧
      wireLength s bs k ≤ base + 8 * k * w + 16 * k := by
  obtain ⟨lo, hi⟩ := index_bounds bs k
  simp only [wireLength, Nat.mul_assoc] at lo hi ⊢
  omega

/-- Exact size on the exponential family, including the new count field. -/
theorem spike_length (m : Nat) :
    ∃ out, (expand (spike m)).output = some out ∧
      out.length = 8 * 2 ^ m * (m + 2) + 2 * m + 10 := by
  obtain ⟨out, h, _⟩ := exponential m
  refine ⟨out, h, ?_⟩
  have hp : (parse (spike m).input).output = some ⟨[], []⟩ := parse_roundtrip _
  rw [expand_exact hp h, (spike_spec m).2.1]
  change wireLength 2 [] (2 ^ m) = _
  have width : finalWidth [] (2 ^ m) = m + 2 := by
    have nz : 2 ^ (m + 1) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
    simp only [finalWidth, List.length_nil, value, Nat.zero_add, Nat.mul_comm 2,
      ← Nat.pow_succ, digits, nz, ite_false, Nat.zero_max, Nat.log2_two_pow]
  simp only [wireLength, indexDigits, width, List.length_nil, value, Nat.zero_add,
    Nat.zero_mul, Nat.sub_zero, Nat.pow_zero, Nat.pow_succ, Nat.mul_assoc]
  have pos : 0 < 2 ^ m := Nat.pow_pos (by decide)
  rw [Nat.mul_add (2 ^ m) m 2]
  omega

theorem size_controls :
    wireLength 2 [] 0 = 2 ∧ wireLength 2 [] 1 = 26 ∧
    wireLength 2 [] 256 = 20506 ∧
    wireLength 8 [false, false, false] 1 = 48 ∧
    wireLength 8 [true, true, true] 1 = 54 := by decide

end AEC.Complexity.SAT.Binary.Compact

#print axioms AEC.Complexity.SAT.Binary.Compact.digits
#print axioms AEC.Complexity.SAT.Binary.Compact.digits_le
#print axioms AEC.Complexity.SAT.Binary.Compact.carry
#print axioms AEC.Complexity.SAT.Binary.Compact.carry_balance
#print axioms AEC.Complexity.SAT.Binary.Compact.fresh_balance
#print axioms AEC.Complexity.SAT.Binary.Compact.fresh_value
#print axioms AEC.Complexity.SAT.Binary.Compact.finalWidth
#print axioms AEC.Complexity.SAT.Binary.Compact.increment_fits
#print axioms AEC.Complexity.SAT.Binary.Compact.fresh_fits
#print axioms AEC.Complexity.SAT.Binary.Compact.fresh_width_exact
#print axioms AEC.Complexity.SAT.Binary.Compact.indexDigits
#print axioms AEC.Complexity.SAT.Binary.Compact.wireLength
#print axioms AEC.Complexity.SAT.Binary.Compact.fresh_exact
#print axioms AEC.Complexity.SAT.Binary.Compact.construct_exact
#print axioms AEC.Complexity.SAT.Binary.Compact.expand_exact
#print axioms AEC.Complexity.SAT.Binary.Compact.pow_growth
#print axioms AEC.Complexity.SAT.Binary.Compact.index_bounds
#print axioms AEC.Complexity.SAT.Binary.Compact.wire_bounds
#print axioms AEC.Complexity.SAT.Binary.Compact.spike_length
#print axioms AEC.Complexity.SAT.Binary.Compact.size_controls
