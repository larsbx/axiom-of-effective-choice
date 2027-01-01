import SATPaddingClock

/-! A binary wire format for SAT. All integer fields are little-endian bit lists. -/
set_option warningAsError true

namespace AEC.Complexity.SAT.Binary

open Clock (Timed listSize writeList writeList_spec)

abbrev Bits := List Bool

/-- A zero-extended binary word is admitted; both empty and all-zero words denote zero. -/
def value : Bits → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * value bs

structure Formula where
  count : Bits
  clauses : CNF Bits

def Formula.denote (f : Formula) : Clock.Raw :=
  ⟨value f.count, f.clauses.map (List.map fun l => (value l.1, l.2))⟩

def bitWriter (b : Bool) (tail : Bits) : Timed Bits := ⟨b :: tail, 1⟩
abbrev wordWriter := writeList bitWriter
abbrev wordSize := listSize (fun _ : Bool => 1)

def literalWriter (l : Literal Bits) (tail : Bits) : Timed Bits :=
  let r := wordWriter l.1 (l.2 :: tail)
  ⟨r.output, r.time + 1⟩

def literalSize (l : Literal Bits) : ℕ := wordSize l.1 + 1
abbrev clauseSize := listSize literalSize
abbrev cnfSize := listSize clauseSize

theorem wordSize_eq (bs : Bits) : wordSize bs = 2 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [wordSize, listSize, List.length_cons] at *; omega

theorem wordWriter_spec (bs tail : Bits) :
    (wordWriter bs tail).output.length = wordSize bs + tail.length ∧
    (wordWriter bs tail).time = wordSize bs :=
  writeList_spec bitWriter (fun _ => 1) (by intro b t; simp [bitWriter, Nat.add_comm]) bs tail

theorem literalWriter_spec (l : Literal Bits) (tail : Bits) :
    (literalWriter l tail).output.length = literalSize l + tail.length ∧
    (literalWriter l tail).time = literalSize l := by
  obtain ⟨len, time⟩ := wordWriter_spec l.1 (l.2 :: tail)
  refine ⟨?_, congrArg (· + 1) time⟩
  change (wordWriter l.1 (l.2 :: tail)).output.length = _
  rw [len]
  simp only [literalSize, List.length_cons]
  omega

def Formula.size (f : Formula) : ℕ := wordSize f.count + cnfSize f.clauses

def writeFormula (f : Formula) (tail : Bits) : Timed Bits :=
  let body := writeList (writeList literalWriter) f.clauses tail
  let count := wordWriter f.count body.output
  ⟨count.output, count.time + body.time⟩

theorem writeFormula_spec (f : Formula) (tail : Bits) :
    (writeFormula f tail).output.length = f.size + tail.length ∧
    (writeFormula f tail).time = f.size := by
  have body := writeList_spec (writeList literalWriter) clauseSize
    (writeList_spec literalWriter literalSize literalWriter_spec) f.clauses tail
  have count := wordWriter_spec f.count (writeList (writeList literalWriter) f.clauses tail).output
  simp [writeFormula, Formula.size, body.1, body.2, count.1, count.2, Nat.add_assoc]

/-- `steps` charges a bit inspection, including one failed inspection at EOF. -/
structure Parsed (α : Type) (src : Bits) where
  value : Option α
  rest : Bits
  steps : ℕ
  left : rest.length ≤ src.length

abbrev Reader (α : Type) := (bs : Bits) → Parsed α bs
abbrev Writer (α : Type) := α → Bits → Timed Bits

def readBit : Reader Bool
  | [] => ⟨none, [], 1, le_rfl⟩
  | b :: tail => ⟨some b, tail, 1, by simp⟩

def readPair (p : Reader α) (q : Reader β) : Reader (α × β) := fun src =>
  let x := p src
  match x.value with
  | none => ⟨none, x.rest, x.steps, x.left⟩
  | some a =>
    let y := q x.rest
    ⟨y.value.map (a, ·), y.rest, x.steps + y.steps, y.left.trans x.left⟩

def readList (p : Reader α) (src : Bits) : Parsed (List α) src :=
  match src with
  | [] => ⟨none, [], 1, le_rfl⟩
  | false :: tail => ⟨some [], tail, 1, by simp⟩
  | true :: tail =>
    let x := p tail
    have short : x.rest.length < (true :: tail).length := by
      simpa only [List.length_cons] using Nat.lt_succ_of_le x.left
    match x.value with
    | none => ⟨none, x.rest, x.steps + 1, short.le⟩
    | some a =>
      let rest := readList p x.rest
      ⟨rest.value.map (a :: ·), rest.rest, x.steps + rest.steps + 1, rest.left.trans short.le⟩
termination_by src.length
decreasing_by exact short

def Reads (p : Reader α) (w : Writer α) : Prop :=
  ∀ a tail, (p (w a tail).output).value = some a ∧ (p (w a tail).output).rest = tail

def Decodes (p : Reader α) (w : Writer α) : Prop :=
  ∀ src a, (p src).value = some a → (w a (p src).rest).output = src

def writePair (p : Writer α) (q : Writer β) (ab : α × β) (tail : Bits) : Timed Bits :=
  let right := q ab.2 tail
  let left := p ab.1 right.output
  ⟨left.output, left.time + right.time⟩

theorem readPair_reads {p : Reader α} {q : Reader β} {u : Writer α} {v : Writer β}
    (left : Reads p u) (right : Reads q v) : Reads (readPair p q) (writePair u v) := by
  rintro ⟨a, b⟩ tail
  obtain ⟨ha, ra⟩ := left a (v b tail).output
  obtain ⟨hb, rb⟩ := right b tail
  simp [readPair, writePair, ha]
  rw [ra]
  exact ⟨hb, rb⟩

theorem readPair_decodes {p : Reader α} {q : Reader β} {u : Writer α} {v : Writer β}
    (left : Decodes p u) (right : Decodes q v) : Decodes (readPair p q) (writePair u v) := by
  intro src ab h
  cases hp : (p src).value with
  | none => simp [readPair, hp] at h
  | some a =>
    cases hq : (q (p src).rest).value with
    | none => simp [readPair, hp, hq] at h
    | some b =>
      have e : (a, b) = ab := by simpa [readPair, hp, hq] using h
      subst ab
      simp [readPair, writePair, hp, right _ _ hq, left _ _ hp]

theorem readList_reads {p : Reader α} {w : Writer α} (h : Reads p w) :
    Reads (readList p) (writeList w) := by
  intro xs tail
  induction xs with
  | nil => simp [writeList, readList]
  | cons x xs ih =>
    obtain ⟨hx, rx⟩ := h x (writeList w xs tail).output
    simp [writeList, readList, hx]
    rw [rx]
    exact ih

theorem readList_decodes {p : Reader α} {w : Writer α} (h : Decodes p w)
    (src : Bits) (a : List α) (ha : (readList p src).value = some a) :
    (writeList w a (readList p src).rest).output = src := by
  suffices aux : ∀ n (s : Bits) (a : List α), s.length = n →
      (readList p s).value = some a → (writeList w a (readList p s).rest).output = s from
    aux src.length src a rfl ha
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s a hs hv
    cases s with
    | nil => simp [readList] at hv
    | cons b tail =>
      cases b with
      | false => simp [readList] at hv; subst a; simp [readList, writeList]
      | true =>
        cases hx : (p tail).value with
        | none => simp [readList, hx] at hv
        | some x =>
          cases hy : (readList p (p tail).rest).value with
          | none => simp [readList, hx, hy] at hv
          | some y =>
            have e : x :: y = a := by simpa [readList, hx, hy] using hv
            subst a
            have short : (p tail).rest.length < n := by
              rw [← hs]
              exact Nat.lt_succ_of_le (p tail).left
            have hr := ih _ short _ y rfl hy
            simp [readList, hx, writeList, hr, h tail x hx]

def ReadClock (p : Reader α) : Prop :=
  ∀ src, (p src).steps + (p src).rest.length =
    src.length + if (p src).value.isSome then 0 else 1

theorem readBit_clock : ReadClock readBit := by
  intro bs
  cases bs <;> simp [readBit, Nat.add_comm]

theorem readPair_clock {p : Reader α} {q : Reader β} (hp : ReadClock p) (hq : ReadClock q) :
    ReadClock (readPair p q) := by
  intro src
  have first := hp src
  have second := hq (p src).rest
  cases ha : (p src).value with
  | none => simpa [readPair, ha] using first
  | some a =>
    cases hb : (q (p src).rest).value <;>
      simp only [ha, hb, Option.isSome_some, Option.isSome_none, ite_true, Bool.false_eq_true,
        ite_false, Nat.add_zero] at first second <;>
      simp only [readPair, ha, hb, Option.map_some, Option.map_none, Option.isSome_some,
        Option.isSome_none, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero] <;> omega

theorem readList_clock {p : Reader α} (h : ReadClock p) (src : Bits) :
    (readList p src).steps + (readList p src).rest.length =
      src.length + if (readList p src).value.isSome then 0 else 1 := by
  cases src with
  | nil => simp [readList]
  | cons b tail =>
    cases b with
    | false => simp [readList, Nat.add_comm]
    | true =>
      have first := h tail
      cases ha : (p tail).value with
      | none =>
        simp only [ha, Option.isSome_none, Bool.false_eq_true, ite_false] at first
        simp [readList, ha]
        omega
      | some a =>
        have rest := readList_clock h (p tail).rest
        cases hb : (readList p (p tail).rest).value <;>
          simp only [ha, hb, Option.isSome_some, Option.isSome_none, ite_true, Bool.false_eq_true,
            ite_false, Nat.add_zero] at first rest <;>
          simp only [readList, ha, hb, Option.map_some, Option.map_none, Option.isSome_some,
            Option.isSome_none, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero,
            List.length_cons] <;> omega
termination_by src.length
decreasing_by simpa only [List.length_cons] using Nat.lt_succ_of_le (p tail).left

abbrev readWord := readList readBit
abbrev readLiteral := readPair readWord readBit
abbrev readClauses := readList (readList readLiteral)

def readFormula (bs : Bits) : Parsed Formula bs :=
  let r := readPair readWord readClauses bs
  ⟨r.value.map (fun (n, c) => ⟨n, c⟩), r.rest, r.steps, r.left⟩

def parse (bs : Bits) : Timed (Option Formula) :=
  let r := readFormula bs
  ⟨if r.rest.isEmpty then r.value else none, r.steps + 1⟩

theorem parse_time (bs : Bits) : (parse bs).time ≤ bs.length + 2 := by
  have clock : ReadClock (readPair readWord readClauses) :=
    readPair_clock (readList_clock readBit_clock)
      (readList_clock (readList_clock (readPair_clock (readList_clock readBit_clock) readBit_clock)))
  have time := clock bs
  change (readPair readWord readClauses bs).steps + 1 ≤ _
  split at time <;> omega

theorem parse_roundtrip (f : Formula) : (parse (writeFormula f []).output).output = some f := by
  have bit : Reads readBit bitWriter := fun _ _ => ⟨rfl, rfl⟩
  have lit : Reads readLiteral literalWriter :=
    readPair_reads (readList_reads bit) bit
  obtain ⟨hv, hr⟩ := readPair_reads (readList_reads bit)
    (readList_reads (readList_reads lit)) (f.count, f.clauses) []
  change (readPair readWord readClauses (writeFormula f []).output).value = _ at hv
  change (readPair readWord readClauses (writeFormula f []).output).rest = _ at hr
  cases f
  simp [parse, readFormula, hr, hv]

theorem parse_sound (bs : Bits) (f : Formula) (h : (parse bs).output = some f) :
    (writeFormula f []).output = bs := by
  have bit : Decodes readBit bitWriter := by
    intro src v hv
    cases src with
    | nil => simp [readBit] at hv
    | cons b bs => simp [readBit] at hv; subst v; rfl
  have word : Decodes readWord wordWriter := readList_decodes bit
  have lit : Decodes readLiteral literalWriter := readPair_decodes word bit
  have all := readPair_decodes word (readList_decodes (readList_decodes lit))
  let r := readPair readWord readClauses bs
  have h' : (if r.rest.isEmpty then r.value.map (fun (n, c) => Formula.mk n c) else none) = some f := h
  split at h'
  next hempty =>
    have empty : r.rest = [] := List.isEmpty_iff.mp hempty
    cases hv : r.value with
    | none => simp [hv] at h'
    | some ab =>
      obtain ⟨n, c⟩ := ab
      have eq : Formula.mk n c = f := by simpa [hv] using h'
      subst f
      exact empty ▸ all bs (n, c) hv
  next => contradiction

end AEC.Complexity.SAT.Binary

#print axioms AEC.Complexity.SAT.Binary.value
#print axioms AEC.Complexity.SAT.Binary.Formula
#print axioms AEC.Complexity.SAT.Binary.Formula.denote
#print axioms AEC.Complexity.SAT.Binary.bitWriter
#print axioms AEC.Complexity.SAT.Binary.wordSize_eq
#print axioms AEC.Complexity.SAT.Binary.wordWriter_spec
#print axioms AEC.Complexity.SAT.Binary.literalWriter
#print axioms AEC.Complexity.SAT.Binary.literalSize
#print axioms AEC.Complexity.SAT.Binary.literalWriter_spec
#print axioms AEC.Complexity.SAT.Binary.Formula.size
#print axioms AEC.Complexity.SAT.Binary.writeFormula
#print axioms AEC.Complexity.SAT.Binary.writeFormula_spec
#print axioms AEC.Complexity.SAT.Binary.Parsed
#print axioms AEC.Complexity.SAT.Binary.readBit
#print axioms AEC.Complexity.SAT.Binary.readPair
#print axioms AEC.Complexity.SAT.Binary.readList
#print axioms AEC.Complexity.SAT.Binary.Reads
#print axioms AEC.Complexity.SAT.Binary.Decodes
#print axioms AEC.Complexity.SAT.Binary.writePair
#print axioms AEC.Complexity.SAT.Binary.readPair_reads
#print axioms AEC.Complexity.SAT.Binary.readPair_decodes
#print axioms AEC.Complexity.SAT.Binary.readList_reads
#print axioms AEC.Complexity.SAT.Binary.readList_decodes
#print axioms AEC.Complexity.SAT.Binary.ReadClock
#print axioms AEC.Complexity.SAT.Binary.readBit_clock
#print axioms AEC.Complexity.SAT.Binary.readPair_clock
#print axioms AEC.Complexity.SAT.Binary.readList_clock
#print axioms AEC.Complexity.SAT.Binary.readFormula
#print axioms AEC.Complexity.SAT.Binary.parse
#print axioms AEC.Complexity.SAT.Binary.parse_time
#print axioms AEC.Complexity.SAT.Binary.parse_roundtrip
#print axioms AEC.Complexity.SAT.Binary.parse_sound
