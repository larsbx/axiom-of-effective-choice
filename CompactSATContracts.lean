import CompactSAT

/-! Two ways to handle compact requests without unconditionally expanding them. -/
set_option warningAsError true

namespace AEC.Complexity.SAT.Binary.Compact

open Clock (Timed)

/-- Count down in binary, inspecting at most one more predecessor than the cap.
No decoded natural or unbounded list of requests is needed for the decision. -/
def decodeCapped (bs : Bits) : Nat → Timed (Option (List Unit))
  | 0 =>
    let p := predecessor bs
    ⟨if p.output.isNone then some [] else none, p.time + 2⟩
  | b + 1 =>
    let p := predecessor bs
    match p.output with
    | none => ⟨some [], p.time + 1⟩
    | some q =>
      let rest := decodeCapped q b
      ⟨rest.output.map (() :: ·), p.time + rest.time + 3⟩

theorem decodeCapped_spec (bs : Bits) (b : Nat) :
    (decodeCapped bs b).output = (if value bs ≤ b then some (List.replicate (value bs) ()) else none) ∧
    (decodeCapped bs b).time ≤ (b + 1) * (bs.length + 4) := by
  induction b generalizing bs with
  | zero =>
    obtain ⟨zero, prev, steps⟩ := predecessor_spec bs
    cases h : (predecessor bs).output with
    | none => simp [decodeCapped, h, zero.mp h]; omega
    | some q =>
      have v := (prev q h).1
      simp [decodeCapped, h, show value bs ≠ 0 by omega]
      omega
  | succ b ih =>
    obtain ⟨zero, prev, steps⟩ := predecessor_spec bs
    rw [Nat.succ_mul]
    cases h : (predecessor bs).output with
    | none => simp [decodeCapped, h, zero.mp h]; omega
    | some q =>
      obtain ⟨v, w⟩ := prev q h
      obtain ⟨out, t⟩ := ih q
      have cost := Nat.le_trans t (Nat.mul_le_mul_left (b + 1)
        (Nat.add_le_add_right w 4))
      simp only [decodeCapped, h, out, ← v, Nat.succ_le_succ_iff, List.replicate_succ]
      split <;> exact ⟨rfl, by omega⟩

/-- Prefix codes distinguish a cap refusal, an invalid SAT wire and a full result. -/
def reply : Option Bits → Bits
  | none => [true, false]
  | some out => true :: true :: out

def bounded (cap : Nat) (x : Request) : Timed Bits :=
  let r := decodeCapped x.pairs cap
  match r.output with
  | none => ⟨[false], r.time + 2⟩
  | some rs =>
    let p := pad x.input rs
    ⟨reply p.output, r.time + p.time + 3⟩

theorem bounded_spec (cap : Nat) (x : Request) :
    (bounded cap x).output =
      if value x.pairs ≤ cap then reply (expand x).output else [false] := by
  simp only [bounded, (decodeCapped_spec _ _).1]
  by_cases h : value x.pairs ≤ cap <;> simp only [h, ite_true, ite_false, expand]

theorem refused_iff (cap : Nat) (x : Request) :
    (bounded cap x).output = [false] ↔ cap < value x.pairs := by
  rw [bounded_spec]
  split
  · cases (expand x).output <;> simp [reply] <;> omega
  · exact iff_of_true rfl (by omega)

theorem refusal_time {cap : Nat} {x : Request} (h : cap < value x.pairs) :
    (bounded cap x).time ≤ (cap + 1) * (x.pairs.length + 4) + 2 := by
  obtain ⟨out, t⟩ := decodeCapped_spec x.pairs cap
  simp only [Nat.not_le_of_gt h, ite_false] at out
  simp only [bounded, out]
  exact Nat.add_le_add_right t 2

theorem bounded_correct (cap : Nat) (x : Request) :
    (∃ out a, (bounded cap x).output = true :: true :: out ∧ (check out a).output = true) ↔
      value x.pairs ≤ cap ∧ ∃ a, (check x.input a).output = true := by
  rw [bounded_spec, expand_correct]
  split
  · rename_i h
    cases (expand x).output <;> simp [reply, h]
  · rename_i h
    simp [h]

def boundedCost (cap n : Nat) : Nat := (cap + 1) * (n + 4) + padBound n cap + 3

theorem bounded_time (cap : Nat) (x : Request) :
    (bounded cap x).time ≤ boundedCost cap x.size := by
  obtain ⟨out, t⟩ := decodeCapped_spec x.pairs cap
  have small : x.pairs.length ≤ x.size := Nat.le_add_left _ _
  have work := Nat.le_trans t (Nat.mul_le_mul_left (cap + 1) (Nat.add_le_add_right small 4))
  simp only [bounded, out, boundedCost]
  by_cases h : value x.pairs ≤ cap
  · simp only [h, ite_true]
    have raw := pad_time x.input (List.replicate (value x.pairs) ())
    simp only [List.length_replicate] at raw
    have total := Nat.le_trans raw (padBound_mono
      (show x.input.length ≤ x.size from Nat.le_add_right _ _) h)
    omega
  · simp only [h, ite_false]; omega

theorem bounded_length (cap : Nat) (x : Request) :
    (bounded cap x).output.length ≤ (bounded cap x).time := by
  simp only [bounded]
  cases h : (decodeCapped x.pairs cap).output with
  | none => simp
  | some rs =>
    have eq := (decodeCapped_spec x.pairs cap).1
    rw [h] at eq
    split at eq
    · have e := Option.some.inj eq
      subst rs
      change (reply (expand x).output).length ≤ _ + (expand x).time + 3
      cases he : (expand x).output with
      | none => simp [reply]
      | some out =>
        have := (explicit_floor he).2
        simp only [reply, List.length_cons]
        omega
    · contradiction

/-- A standalone descriptor copies the entire source after a framed request.
Its decoder leaves validation of that source to the consumer. -/
def pack (x : Request) : Timed Bits :=
  let w := wordWriter x.pairs x.input
  ⟨w.output, w.time + x.input.length⟩

def unpack (wire : Bits) : Option Request :=
  let r := readWord wire
  r.value.map (fun bs => ⟨r.rest, bs⟩)

theorem pack_size (x : Request) :
    (pack x).output.length = 2 * x.pairs.length + 1 + x.input.length ∧
    (pack x).time = (pack x).output.length ∧ (pack x).time ≤ 2 * x.size + 1 := by
  obtain ⟨len, time⟩ := wordWriter_spec x.pairs x.input
  change (wordWriter x.pairs x.input).output.length = _ ∧
    (wordWriter x.pairs x.input).time + x.input.length = (wordWriter x.pairs x.input).output.length ∧
    (wordWriter x.pairs x.input).time + x.input.length ≤ _
  rw [len, time, wordSize_eq]
  unfold Request.size
  omega

theorem unpack_pack (x : Request) : unpack (pack x).output = some x := by
  have bit : Reads readBit bitWriter := fun _ _ => ⟨rfl, rfl⟩
  have word : Reads readWord wordWriter := readList_reads bit
  obtain ⟨val, rest⟩ := word x.pairs x.input
  simp only [unpack, pack, val, rest, Option.map_some]

theorem unpack_sound {wire : Bits} {x : Request} (h : unpack wire = some x) :
    (pack x).output = wire := by
  have bit : Decodes readBit bitWriter := by
    intro src a ha
    cases src with
    | nil => contradiction
    | cons b bs =>
      have e : b = a := Option.some.inj ha
      subst b
      rfl
  have word : Decodes readWord wordWriter := readList_decodes bit
  unfold unpack at h
  cases hv : (readWord wire).value with
  | none => simp [hv] at h
  | some bs =>
    simp only [hv, Option.map_some, Option.some.injEq] at h
    subst x
    exact word wire bs hv

/-- A succinct consumer can check the original certificate directly.
The equivalence is existential on the expanded side (the assignments differ). -/
def succinctCheck (wire a : Bits) : Timed Bool :=
  let r := readWord wire
  match r.value with
  | none => ⟨false, r.steps + 1⟩
  | some _ =>
    let t := check r.rest a
    ⟨t.output, r.steps + t.time + 1⟩

theorem succinctCheck_spec (wire a : Bits) :
    (succinctCheck wire a).output = true ↔
      ∃ x, unpack wire = some x ∧ (check x.input a).output = true := by
  cases h : (readWord wire).value <;> simp [succinctCheck, unpack, h]

theorem succinct_correct (wire : Bits) :
    (∃ a, (succinctCheck wire a).output = true) ↔
      ∃ x out b, unpack wire = some x ∧ (expand x).output = some out ∧
        (check out b).output = true := by
  constructor
  · rintro ⟨a, h⟩
    obtain ⟨x, hx, ha⟩ := (succinctCheck_spec wire a).mp h
    obtain ⟨out, b, he, hb⟩ := (expand_correct x).mp ⟨a, ha⟩
    exact ⟨x, out, b, hx, he, hb⟩
  · rintro ⟨x, out, b, hx, he, hb⟩
    obtain ⟨a, ha⟩ := (expand_correct x).mpr ⟨out, b, he, hb⟩
    exact ⟨a, (succinctCheck_spec wire a).mpr ⟨x, hx, ha⟩⟩

theorem succinctCheck_time (wire a : Bits) :
    (succinctCheck wire a).time ≤ wire.length +
      (2 * wire.length + a.length + 1) * (wire.length + a.length + 2) + 8 := by
  have h : ReadClock readWord := readList_clock readBit_clock
  have t := h wire
  have w := (readWord wire).left
  have c := check_time (readWord wire).rest a
  have p := Nat.mul_le_mul
    (show 2 * (readWord wire).rest.length + a.length + 1 ≤ 2 * wire.length + a.length + 1 by omega)
    (Nat.add_le_add_right (Nat.add_le_add_right w a.length) 2)
  cases hv : (readWord wire).value <;>
    simp only [succinctCheck, hv, Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true, ite_false, ite_true] at * <;> omega

end AEC.Complexity.SAT.Binary.Compact

#print axioms AEC.Complexity.SAT.Binary.Compact.decodeCapped
#print axioms AEC.Complexity.SAT.Binary.Compact.decodeCapped_spec
#print axioms AEC.Complexity.SAT.Binary.Compact.reply
#print axioms AEC.Complexity.SAT.Binary.Compact.bounded
#print axioms AEC.Complexity.SAT.Binary.Compact.bounded_spec
#print axioms AEC.Complexity.SAT.Binary.Compact.refused_iff
#print axioms AEC.Complexity.SAT.Binary.Compact.refusal_time
#print axioms AEC.Complexity.SAT.Binary.Compact.bounded_correct
#print axioms AEC.Complexity.SAT.Binary.Compact.boundedCost
#print axioms AEC.Complexity.SAT.Binary.Compact.bounded_time
#print axioms AEC.Complexity.SAT.Binary.Compact.bounded_length
#print axioms AEC.Complexity.SAT.Binary.Compact.pack
#print axioms AEC.Complexity.SAT.Binary.Compact.unpack
#print axioms AEC.Complexity.SAT.Binary.Compact.pack_size
#print axioms AEC.Complexity.SAT.Binary.Compact.unpack_pack
#print axioms AEC.Complexity.SAT.Binary.Compact.unpack_sound
#print axioms AEC.Complexity.SAT.Binary.Compact.succinctCheck
#print axioms AEC.Complexity.SAT.Binary.Compact.succinctCheck_spec
#print axioms AEC.Complexity.SAT.Binary.Compact.succinct_correct
#print axioms AEC.Complexity.SAT.Binary.Compact.succinctCheck_time
