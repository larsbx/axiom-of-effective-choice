import SATCheckerClock

/-! Total validation and padding, with a separate clock for writing the unary output. -/
set_option warningAsError true

namespace AEC.Complexity.SAT.Clock

def appendTimed : List α → List α → Timed (List α)
  | [], ys => ⟨ys, 1⟩
  | x :: xs, ys =>
    let t := appendTimed xs ys
    ⟨x :: t.output, t.time + 1⟩

theorem appendTimed_spec (xs ys : List α) :
    (appendTimed xs ys).output = xs ++ ys ∧ (appendTimed xs ys).time = xs.length + 1 := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih => simp [appendTimed, ih.1, ih.2]

def pair (n : ℕ) (sign : Bool) : List (Literal Nat) := [(n, sign), (n + 1, sign)]

/-- Charge twenty local steps for a pair, covering its successor indices,
literal records, list cells and control. Indices share unary tails. -/
def fresh (next : ℕ) : ℕ → Timed (ℕ × CNF Nat)
  | 0 => ⟨(next, []), 1⟩
  | k + 1 =>
    let t := fresh (next + 2) k
    ⟨(t.output.1, pair next true :: pair next false :: t.output.2), t.time + 20⟩

theorem fresh_spec (next k : ℕ) :
    (fresh next k).output.1 = next + 2 * k ∧
      (fresh next k).output.2.length = 2 * k ∧ (fresh next k).time = 20 * k + 1 := by
  induction k generalizing next with
  | zero => simp [fresh]
  | succ k ih =>
    obtain ⟨header, len, time⟩ := ih (next + 2)
    simp only [fresh, List.length_cons, header, len, time]
    omega

theorem fresh_clause (next k : ℕ) {c : List (Literal Nat)}
    (hc : c ∈ (fresh next k).output.2) :
    c.length = 2 ∧ ∀ l ∈ c, l.1 < next + 2 * k := by
  induction k generalizing next with
  | zero => simp [fresh] at hc
  | succ k ih =>
    simp only [fresh, List.mem_cons] at hc
    rcases hc with rfl | rfl | h
    · simp [pair]; omega
    · simp [pair]; omega
    · obtain ⟨len, bounds⟩ := ih (next + 2) h
      exact ⟨len, fun l hl => by have := bounds l hl; omega⟩

theorem fresh_size (next k : ℕ) :
    formulaSize (fresh next k).output.2 ≤ 1 + 2 * k * (2 * (next + 2 * k) + 8) := by
  have bound := listSize_le_of_each clauseSize (fresh next k).output.2
    (2 * (next + 2 * k) + 7) (by
      intro c hc
      obtain ⟨len, bounds⟩ := fresh_clause next k hc
      have h : clauseSize c ≤ 1 + c.length * (1 + (next + 2 * k + 2)) :=
        listSize_le_of_each literalSize c _ (fun l hl => by
          have := bounds l hl
          unfold literalSize
          omega)
      rw [len] at h
      omega)
  have coeff : 1 + (2 * (next + 2 * k) + 7) = 2 * (next + 2 * k) + 8 := by omega
  rwa [(fresh_spec next k).2.1, coeff] at bound

def constructPadding (f : Raw) (k : ℕ) : Timed Raw :=
  let extra := fresh f.varCount k
  let clauses := appendTimed f.clauses extra.output.2
  ⟨⟨extra.output.1, clauses.output⟩, extra.time + clauses.time + 1⟩

theorem constructPadding_spec (f : Raw) (k : ℕ) :
    (constructPadding f k).output.varCount = f.varCount + 2 * k ∧
    (constructPadding f k).output.clauses = f.clauses ++ (fresh f.varCount k).output.2 ∧
    (constructPadding f k).time = 20 * k + f.clauses.length + 3 := by
  obtain ⟨header, _, time⟩ := fresh_spec f.varCount k
  obtain ⟨clauses, appendTime⟩ := appendTimed_spec f.clauses (fresh f.varCount k).output.2
  refine ⟨header, clauses, ?_⟩
  change (fresh f.varCount k).time + (appendTimed f.clauses (fresh f.varCount k).output.2).time + 1 = _
  rw [time, appendTime]
  omega

def padRaw (f : Raw) (k : ℕ) : Timed (Option Raw) :=
  let v := validate f
  if v.output then
    let out := constructPadding f k
    ⟨some out.output, v.time + out.time + 1⟩
  else
    ⟨none, v.time + 1⟩

theorem padRaw_output (f : Raw) (k : ℕ) (out : Raw) :
    (padRaw f k).output = some out ↔ f.WellFormed ∧ out = (constructPadding f k).output := by
  by_cases hv : (validate f).output = true
  · have wf := (validate_iff f).mp hv
    have output : (padRaw f k).output = some (constructPadding f k).output := by
      simp [padRaw, hv]
    rw [output, Option.some.injEq]
    exact ⟨fun he => ⟨wf, he.symm⟩, fun he => he.2.symm⟩
  · have invalid := (validate_iff f).not.mp hv
    simp [padRaw, hv, invalid]

theorem padRaw_rejects (f : Raw) (k : ℕ) :
    (padRaw f k).output = none ↔ ¬ f.WellFormed := by
  dsimp only [padRaw]
  split <;> simp_all [validate_iff]

theorem padRaw_time (f : Raw) (k : ℕ) : (padRaw f k).time ≤ 2 * f.size + 20 * k + 4 := by
  have hv := validate_time f
  have ht := (constructPadding_spec f k).2.2
  have hl : f.clauses.length ≤ formulaSize f.clauses := list_length_le_size clauseSize f.clauses
  dsimp only [padRaw, Raw.size]
  split
  · change (validate f).time + (constructPadding f k).time + 1 ≤ _
    rw [ht]
    omega
  · change (validate f).time + 1 ≤ _
    omega

theorem padding_count (f : Raw) (k : ℕ) (out : Raw) (h : (padRaw f k).output = some out) :
    out.varCount = f.varCount + 2 * k ∧ out.clauses.length = f.clauses.length + 2 * k := by
  obtain ⟨_, rfl⟩ := (padRaw_output f k out).mp h
  obtain ⟨header, clauses, _⟩ := constructPadding_spec f k
  simp [header, clauses, (fresh_spec f.varCount k).2.1]

theorem padding_wellFormed (f : Raw) (k : ℕ) (out : Raw) (h : (padRaw f k).output = some out) :
    out.WellFormed := by
  obtain ⟨wf, rfl⟩ := (padRaw_output f k out).mp h
  obtain ⟨header, clauses, _⟩ := constructPadding_spec f k
  intro c hc l hl
  rw [clauses, List.mem_append] at hc
  rw [header]
  rcases hc with hc | hc
  · have := wf c hc l hl
    omega
  · exact (fresh_clause f.varCount k hc).2 l hl

private theorem satisfies_append (F G : CNF Nat) (a : Nat → Bool) :
    Satisfies (F ++ G) a ↔ Satisfies F a ∧ Satisfies G a := by
  simp [Satisfies, List.mem_append, or_imp, forall_and]

private theorem satisfies_cons (c : List (Literal Nat)) (F : CNF Nat) (a : Nat → Bool) :
    Satisfies (c :: F) a ↔ (∃ l ∈ c, a l.1 = l.2) ∧ Satisfies F a := by
  constructor
  · intro h
    exact ⟨h c List.mem_cons_self, fun _ hm => h _ (List.mem_cons_of_mem _ hm)⟩
  · rintro ⟨first, rest⟩ d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact first
    · exact rest d hd

private theorem pair_satisfies (n : ℕ) (a : Nat → Bool) :
    ((∃ l ∈ pair n true, a l.1 = l.2) ∧ (∃ l ∈ pair n false, a l.1 = l.2)) ↔
      a (n + 1) = !(a n) := by
  cases h₀ : a n <;> cases h₁ : a (n + 1) <;> simp [pair, h₀, h₁]

theorem fresh_satisfies (n k : ℕ) (a : Nat → Bool) :
    Satisfies (fresh n k).output.2 a ↔
      ∀ i < k, a (n + 2 * i + 1) = !(a (n + 2 * i)) := by
  induction k generalizing n with
  | zero => simp [fresh, Satisfies]
  | succ k ih =>
    simp only [fresh, satisfies_cons, ← and_assoc, pair_satisfies, ih]
    constructor
    · rintro ⟨first, rest⟩ i hi
      cases i with
      | zero => simpa using first
      | succ i =>
        have h := rest i (by omega)
        have eq : n + 2 + 2 * i = n + 2 * (i + 1) := by omega
        simpa only [eq] using h
    · intro all
      refine ⟨by simpa using all 0 (by omega), fun i hi => ?_⟩
      have h := all (i + 1) (by omega)
      have eq : n + 2 * (i + 1) = n + 2 + 2 * i := by omega
      simpa only [eq] using h

/-- The interleaved concrete clauses impose exactly the abstract padding constraints. -/
theorem padding_transport (f : Raw) (k : ℕ) (out : Raw)
    (h : (padRaw f k).output = some out) (a : Nat → Bool) :
    Satisfies out.clauses a ↔
      Satisfies (pad f.clauses k)
        (Sum.elim a (fun (i, side) => a (f.varCount + 2 * i.val + if side then 1 else 0))) := by
  obtain ⟨_, rfl⟩ := (padRaw_output f k out).mp h
  rw [(constructPadding_spec f k).2.1, satisfies_append, fresh_satisfies, satisfies_pad_iff]
  refine and_congr_right' ?_
  constructor
  · intro e i
    simpa using e i.val i.isLt
  · intro e i hi
    simpa using e ⟨i, hi⟩

/-- Preserve old values and give the first position in each fresh pair value true. -/
def extend (n : ℕ) (a : Nat → Bool) (i : Nat) : Bool :=
  if i < n then a i else (i - n) % 2 == 0

theorem padding_models (f : Raw) (k : ℕ) (out : Raw) (h : (padRaw f k).output = some out) :
    Nonempty (Model out.clauses) ↔ Nonempty (Model f.clauses) := by
  obtain ⟨wf, rfl⟩ := (padRaw_output f k out).mp h
  rw [(constructPadding_spec f k).2.1]
  constructor
  · rintro ⟨⟨a, ht⟩⟩
    exact ⟨⟨a, ((satisfies_append _ _ a).mp ht).1⟩⟩
  · rintro ⟨⟨a, ht⟩⟩
    refine ⟨⟨extend f.varCount a, (satisfies_append _ _ _).mpr ⟨?_, ?_⟩⟩⟩
    · intro c hc
      obtain ⟨l, hl, he⟩ := ht c hc
      exact ⟨l, hl, by simp [extend, wf c hc l hl, he]⟩
    · apply (fresh_satisfies f.varCount k _).mpr
      intro i _
      have h₀ : ¬ f.varCount + 2 * i < f.varCount := by omega
      have h₁ : ¬ f.varCount + 2 * i + 1 < f.varCount := by omega
      have odd : (f.varCount + 2 * i + 1 - f.varCount) % 2 = 1 := by omega
      simp [extend, h₀, h₁, odd]

/-- A satisfying interpretation restricts to a certificate of the declared length. -/
theorem exists_certificate_iff (f : Raw) (wf : f.WellFormed) :
    (∃ a, (checkRaw f a).output = true) ↔ Nonempty (Model f.clauses) := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨⟨valuation a, ((checkRaw_iff f a).mp h).2.2⟩⟩
  · rintro ⟨⟨v, hv⟩⟩
    let a := List.ofFn (fun i : Fin f.varCount => v i)
    have len : a.length = f.varCount := List.length_ofFn
    refine ⟨a, (checkRaw_iff f a).mpr ⟨len, wf, ?_⟩⟩
    intro c hc
    obtain ⟨l, hl, h⟩ := hv c hc
    have bound : l.1 < a.length := len.symm ▸ wf c hc l hl
    exact ⟨l, hl, by simpa [valuation, List.getElem?_eq_getElem bound, a] using h⟩

theorem padding_certificates (f : Raw) (k : ℕ) (out : Raw)
    (h : (padRaw f k).output = some out) :
    (∃ a, (checkRaw out a).output = true) ↔ (∃ a, (checkRaw f a).output = true) :=
  (exists_certificate_iff out (padding_wellFormed f k out h)).trans
    ((padding_models f k out h).trans ((exists_certificate_iff f ((padRaw_output f k out).mp h).1).symm))

theorem padding_preserves_on_all_inputs (f : Raw) (k : ℕ) :
    (∃ a, (checkRaw f a).output = true) ↔
      ∃ out a, (padRaw f k).output = some out ∧ (checkRaw out a).output = true := by
  constructor
  · rintro ⟨a, ha⟩
    have wf := ((checkRaw_iff f a).mp ha).2.1
    let out := (constructPadding f k).output
    have emits := (padRaw_output f k out).mpr ⟨wf, rfl⟩
    obtain ⟨b, hb⟩ := (padding_certificates f k out emits).mpr ⟨a, ha⟩
    exact ⟨out, b, emits, hb⟩
  · rintro ⟨out, a, emits, ha⟩
    exact (padding_certificates f k out emits).mp ⟨a, ha⟩

/-- Prefix coding uses true for a successor or list cell, false for the end,
and emits literal signs as individual bits. Each emission takes one step. -/
def writeNat : ℕ → List Bool → Timed (List Bool)
  | 0, tail => ⟨false :: tail, 1⟩
  | n + 1, tail =>
    let r := writeNat n tail
    ⟨true :: r.output, r.time + 1⟩

theorem writeNat_spec (n : ℕ) (tail : List Bool) :
    (writeNat n tail).output.length = n + 1 + tail.length ∧ (writeNat n tail).time = n + 1 := by
  induction n with
  | zero => simp [writeNat, Nat.add_comm]
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · change (writeNat n tail).output.length + 1 = _
      rw [ih.1]
      omega
    · exact congrArg (· + 1) ih.2

def writeLiteral (l : Literal Nat) (tail : List Bool) : Timed (List Bool) :=
  let r := writeNat l.1 (l.2 :: tail)
  ⟨r.output, r.time + 1⟩

theorem writeLiteral_spec (l : Literal Nat) (tail : List Bool) :
    (writeLiteral l tail).output.length = literalSize l + tail.length ∧
    (writeLiteral l tail).time = literalSize l := by
  obtain ⟨len, time⟩ := writeNat_spec l.1 (l.2 :: tail)
  refine ⟨?_, congrArg (· + 1) time⟩
  change (writeNat l.1 (l.2 :: tail)).output.length = _
  rw [len]
  simp only [literalSize, List.length_cons]
  omega

def writeList (write : α → List Bool → Timed (List Bool)) :
    List α → List Bool → Timed (List Bool)
  | [], tail => ⟨false :: tail, 1⟩
  | x :: xs, tail =>
    let rest := writeList write xs tail
    let first := write x rest.output
    ⟨true :: first.output, 1 + first.time + rest.time⟩

theorem writeList_spec (write : α → List Bool → Timed (List Bool)) (weight : α → ℕ)
    (h : ∀ x tail, (write x tail).output.length = weight x + tail.length ∧
      (write x tail).time = weight x) (xs : List α) (tail : List Bool) :
    (writeList write xs tail).output.length = listSize weight xs + tail.length ∧
      (writeList write xs tail).time = listSize weight xs := by
  induction xs with
  | nil => simp [writeList, listSize, Nat.add_comm]
  | cons x xs ih =>
    obtain ⟨len, time⟩ := h x (writeList write xs tail).output
    refine ⟨?_, ?_⟩
    · change (write x (writeList write xs tail).output).output.length + 1 = _
      rw [len, ih.1]
      simp only [listSize]
      omega
    · change 1 + (write x (writeList write xs tail).output).time +
        (writeList write xs tail).time = 1 + weight x + listSize weight xs
      rw [time, ih.2]

def serialize (f : Raw) : Timed (List Bool) :=
  let body := writeList (writeList writeLiteral) f.clauses []
  let header := writeNat f.varCount body.output
  ⟨header.output, header.time + body.time⟩

theorem serialize_spec (f : Raw) :
    (serialize f).output.length = f.size ∧ (serialize f).time = f.size := by
  have body := writeList_spec (writeList writeLiteral) clauseSize
    (writeList_spec writeLiteral literalSize writeLiteral_spec) f.clauses []
  have header := writeNat_spec f.varCount (writeList (writeList writeLiteral) f.clauses []).output
  simp [serialize, Raw.size, body.1, body.2, header.1, header.2]

theorem padding_size (f : Raw) (k : ℕ) (out : Raw) (h : (padRaw f k).output = some out) :
    out.size ≤ f.size + 2 * k + 2 * k * (2 * (f.varCount + 2 * k) + 8) := by
  obtain ⟨_, rfl⟩ := (padRaw_output f k out).mp h
  obtain ⟨header, clauses, _⟩ := constructPadding_spec f k
  have combine : formulaSize (f.clauses ++ (fresh f.varCount k).output.2) + 1 =
      formulaSize f.clauses + formulaSize (fresh f.varCount k).output.2 :=
    listSize_append clauseSize f.clauses (fresh f.varCount k).output.2
  have bound := fresh_size f.varCount k
  unfold Raw.size
  rw [header, clauses]
  omega

def padWire (f : Raw) (k : ℕ) : Timed (Option (List Bool)) :=
  let pad := padRaw f k
  match pad.output with
  | none => ⟨none, pad.time + 1⟩
  | some out =>
    let wire := serialize out
    ⟨some wire.output, pad.time + wire.time + 1⟩

theorem padWire_output (f : Raw) (k : ℕ) :
    (padWire f k).output = (padRaw f k).output.map (fun out => (serialize out).output) := by
  cases h : (padRaw f k).output <;> simp [padWire, h]

/-- The full reduction clock includes serialization, with no well-formedness premise. -/
theorem padWire_time (f : Raw) (k : ℕ) :
    (padWire f k).time ≤ 3 * f.size + 22 * k + 2 * k * (2 * (f.varCount + 2 * k) + 8) + 5 := by
  have t := padRaw_time f k
  dsimp only [padWire]
  split
  · dsimp
    omega
  · rename_i out h
    have s := padding_size f k out h
    dsimp
    rw [(serialize_spec out).2]
    omega

theorem clock_controls :
    (checkRaw ⟨1, [[(0, true)]]⟩ [true]).output = true ∧
    (checkRaw ⟨1, [[(0, true), (1, false)]]⟩ [true]).output = false ∧
    (checkRaw ⟨1, [[(0, true)]]⟩ [true, false]).output = false ∧
    (padWire ⟨1, [[(0, true)]]⟩ 1).output.isSome = true ∧
    (padWire ⟨1, [[(1, true)]]⟩ 2).output = none := by decide

end AEC.Complexity.SAT.Clock

#print axioms AEC.Complexity.SAT.Clock.appendTimed
#print axioms AEC.Complexity.SAT.Clock.appendTimed_spec
#print axioms AEC.Complexity.SAT.Clock.pair
#print axioms AEC.Complexity.SAT.Clock.fresh
#print axioms AEC.Complexity.SAT.Clock.fresh_spec
#print axioms AEC.Complexity.SAT.Clock.fresh_clause
#print axioms AEC.Complexity.SAT.Clock.fresh_size
#print axioms AEC.Complexity.SAT.Clock.constructPadding
#print axioms AEC.Complexity.SAT.Clock.constructPadding_spec
#print axioms AEC.Complexity.SAT.Clock.padRaw
#print axioms AEC.Complexity.SAT.Clock.padRaw_output
#print axioms AEC.Complexity.SAT.Clock.padRaw_rejects
#print axioms AEC.Complexity.SAT.Clock.padRaw_time
#print axioms AEC.Complexity.SAT.Clock.padding_count
#print axioms AEC.Complexity.SAT.Clock.padding_wellFormed
#print axioms AEC.Complexity.SAT.Clock.fresh_satisfies
#print axioms AEC.Complexity.SAT.Clock.padding_transport
#print axioms AEC.Complexity.SAT.Clock.extend
#print axioms AEC.Complexity.SAT.Clock.padding_models
#print axioms AEC.Complexity.SAT.Clock.exists_certificate_iff
#print axioms AEC.Complexity.SAT.Clock.padding_certificates
#print axioms AEC.Complexity.SAT.Clock.padding_preserves_on_all_inputs
#print axioms AEC.Complexity.SAT.Clock.writeNat
#print axioms AEC.Complexity.SAT.Clock.writeNat_spec
#print axioms AEC.Complexity.SAT.Clock.writeLiteral
#print axioms AEC.Complexity.SAT.Clock.writeLiteral_spec
#print axioms AEC.Complexity.SAT.Clock.writeList
#print axioms AEC.Complexity.SAT.Clock.writeList_spec
#print axioms AEC.Complexity.SAT.Clock.serialize
#print axioms AEC.Complexity.SAT.Clock.serialize_spec
#print axioms AEC.Complexity.SAT.Clock.padding_size
#print axioms AEC.Complexity.SAT.Clock.padWire
#print axioms AEC.Complexity.SAT.Clock.padWire_output
#print axioms AEC.Complexity.SAT.Clock.padWire_time
#print axioms AEC.Complexity.SAT.Clock.clock_controls
