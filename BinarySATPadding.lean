import BinarySATChecker

/-! A total, output-sized binary padding reduction. Requests are one cell per new pair. -/
set_option warningAsError true

namespace AEC.Complexity.SAT.Binary

open Clock (Timed listSize writeList appendTimed appendTimed_spec)

def fresh (next : Bits) : List Unit → Timed (Bits × CNF Bits)
  | [] => ⟨(next, []), 1⟩
  | _ :: rs =>
    let i := increment next
    let j := increment i.output
    let rest := fresh j.output rs
    let pair := fun bit => [(next, bit), (i.output, bit)]
    ⟨(rest.output.1, pair true :: pair false :: rest.output.2), rest.time + i.time + j.time + 20⟩

def decodeClauses (F : CNF Bits) : CNF Nat :=
  F.map (List.map fun l => (value l.1, l.2))

theorem fresh_denote (next : Bits) (rs : List Unit) :
    (value (fresh next rs).output.1, decodeClauses (fresh next rs).output.2) =
      (Clock.fresh (value next) rs.length).output := by
  induction rs generalizing next with
  | nil => rfl
  | cons mark rs ih =>
    let i := (increment next).output
    let j := (increment i).output
    have v : value i = value next + 1 := (increment_spec next).1
    have w : value j = value next + 2 := by
      have h := (increment_spec i).1
      change value j = value i + 1 at h
      omega
    have rest := ih j
    rw [w] at rest
    change (value (fresh j rs).output.1,
        [(value next, true), (value i, true)] :: [(value next, false), (value i, false)] ::
          decodeClauses (fresh j rs).output.2) =
      ((Clock.fresh (value next + 2) rs.length).output.1,
        Clock.pair (value next) true :: Clock.pair (value next) false ::
          (Clock.fresh (value next + 2) rs.length).output.2)
    rw [v]
    exact congrArg (fun (n, cs) =>
      (n, Clock.pair (value next) true :: Clock.pair (value next) false :: cs)) rest

theorem fresh_width (next : Bits) (rs : List Unit) :
    (fresh next rs).output.1.length ≤ next.length + 2 * rs.length ∧
      ∀ c ∈ (fresh next rs).output.2, c.length = 2 ∧
        ∀ l ∈ c, l.1.length ≤ next.length + 2 * rs.length := by
  induction rs generalizing next with
  | nil => simp [fresh]
  | cons mark rs ih =>
    let i := (increment next).output
    let j := (increment i).output
    have wa : i.length ≤ next.length + 1 := (increment_spec next).2.1
    have wb : j.length ≤ i.length + 1 := (increment_spec i).2.1
    obtain ⟨width, each⟩ := ih j
    refine ⟨?_, ?_⟩
    · change (fresh j rs).output.1.length ≤ _
      simp only [List.length_cons]
      omega
    · intro c hc
      change c ∈ [(next, true), (i, true)] :: [(next, false), (i, false)] :: (fresh j rs).output.2 at hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · simp [List.length_cons]; omega
      · simp [List.length_cons]; omega
      · obtain ⟨len, widths⟩ := each c hc
        exact ⟨len, fun l hl => by have := widths l hl; simp only [List.length_cons]; omega⟩

theorem fresh_time (next : Bits) (rs : List Unit) :
    (fresh next rs).time ≤ 1 + rs.length * (2 * (next.length + 2 * rs.length) + 23) := by
  induction rs generalizing next with
  | nil => simp [fresh]
  | cons mark rs ih =>
    let i := (increment next).output
    let j := (increment i).output
    obtain ⟨_, wa, ta⟩ := increment_spec next
    obtain ⟨_, wb, tb⟩ := increment_spec i
    change i.length ≤ next.length + 1 at wa
    change j.length ≤ i.length + 1 at wb
    have bound : 2 * (j.length + 2 * rs.length) + 23 ≤
        2 * (next.length + 2 * (rs.length + 1)) + 23 := by omega
    have tail := (ih j).trans (Nat.add_le_add_left (Nat.mul_le_mul_left rs.length bound) 1)
    change (fresh j rs).time + (increment next).time + (increment i).time + 20 ≤ _
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem fresh_size (next : Bits) (rs : List Unit) :
    cnfSize (fresh next rs).output.2 ≤ 1 + 2 * rs.length * (4 * (next.length + 2 * rs.length) + 8) := by
  have len := congrArg (fun x : Nat × CNF Nat => x.2.length) (fresh_denote next rs)
  have eq : (fresh next rs).output.2.length = 2 * rs.length := by
    simpa [decodeClauses, (Clock.fresh_spec (value next) rs.length).2.1] using len
  have h := Clock.listSize_le_of_each clauseSize (fresh next rs).output.2
    (4 * (next.length + 2 * rs.length) + 7) (by
      intro c hc
      obtain ⟨width, widths⟩ := (fresh_width next rs).2 c hc
      have size : clauseSize c ≤ 1 + c.length * (1 + (2 * (next.length + 2 * rs.length) + 2)) :=
        Clock.listSize_le_of_each literalSize c _ (by
          intro l hl
          have := widths l hl
          simp only [literalSize, wordSize_eq]
          omega)
      rw [width] at size
      omega)
  have coeff : 1 + (4 * (next.length + 2 * rs.length) + 7) =
      4 * (next.length + 2 * rs.length) + 8 := by omega
  rwa [eq, coeff] at h

def construct (f : Formula) (rs : List Unit) : Timed Formula :=
  let extra := fresh f.count rs
  let cs := appendTimed f.clauses extra.output.2
  ⟨⟨extra.output.1, cs.output⟩, extra.time + cs.time + 1⟩

theorem construct_denote (f : Formula) (rs : List Unit) :
    (construct f rs).output.denote = (Clock.constructPadding f.denote rs.length).output := by
  have count := congrArg Prod.fst (fresh_denote f.count rs)
  have body := congrArg Prod.snd (fresh_denote f.count rs)
  change Clock.Raw.mk (value (fresh f.count rs).output.1)
      (decodeClauses (appendTimed f.clauses (fresh f.count rs).output.2).output) =
    Clock.Raw.mk (Clock.fresh (value f.count) rs.length).output.1
      (appendTimed (decodeClauses f.clauses) (Clock.fresh (value f.count) rs.length).output.2).output
  rw [(appendTimed_spec _ _).1, (appendTimed_spec _ _).1]
  change Clock.Raw.mk (value (fresh f.count rs).output.1)
      ((f.clauses ++ (fresh f.count rs).output.2).map (List.map fun l => (value l.1, l.2))) = _
  rw [List.map_append]
  exact congrArg₂ Clock.Raw.mk count
    (congrArg (decodeClauses f.clauses ++ ·) body)

theorem construct_size (f : Formula) (rs : List Unit) :
    (construct f rs).output.size ≤
      f.size + 4 * rs.length + 2 * rs.length * (4 * (f.count.length + 2 * rs.length) + 8) := by
  have width := (fresh_width f.count rs).1
  have h : cnfSize (f.clauses ++ (fresh f.count rs).output.2) + 1 =
      cnfSize f.clauses + cnfSize (fresh f.count rs).output.2 :=
    Clock.listSize_append clauseSize f.clauses (fresh f.count rs).output.2
  have extra := fresh_size f.count rs
  simp only [construct, Formula.size, (appendTimed_spec _ _).1, wordSize_eq]
  omega

def padTree (f : Formula) (rs : List Unit) : Timed (Option Formula) :=
  let well := validate f
  if well.output then
    let r := construct f rs
    ⟨some r.output, well.time + r.time + 1⟩
  else ⟨none, well.time + 1⟩

theorem padTree_denote (f : Formula) (rs : List Unit) :
    (padTree f rs).output.map Formula.denote = (Clock.padRaw f.denote rs.length).output := by
  have well : (validate f).output = (Clock.validate f.denote).output := Bool.eq_iff_iff.mpr
    ((validate_output f).trans (Clock.validate_iff f.denote).symm)
  simp only [padTree, Clock.padRaw, well]
  split
  · exact congrArg some (construct_denote f rs)
  · rfl

theorem padTree_time (f : Formula) (rs : List Unit) :
    (padTree f rs).time ≤
      f.size * (f.size + 2) + f.size + rs.length * (2 * (f.size + 2 * rs.length) + 23) + 4 := by
  have cw := count_width_le_size f
  have size := cnfSize_le_size f
  have check := (validate_time f).trans (Nat.mul_le_mul size (Nat.add_le_add_right cw 2))
  have freshWork := (fresh_time f.count rs).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left rs.length (show 2 * (f.count.length + 2 * rs.length) + 23 ≤
        2 * (f.size + 2 * rs.length) + 23 by omega)) 1)
  have length : f.clauses.length ≤ f.size :=
    (Clock.list_length_le_size clauseSize f.clauses).trans size
  dsimp only [padTree]
  split
  · simp only [construct, (appendTimed_spec _ _).2]
    omega
  · dsimp only
    omega

def pad (input : Bits) (rs : List Unit) : Timed (Option Bits) :=
  let tree := parse input
  match tree.output with
  | none => ⟨none, tree.time + 1⟩
  | some f =>
    let changed := padTree f rs
    match changed.output with
    | none => ⟨none, tree.time + changed.time + 2⟩
    | some g =>
      let wire := writeFormula g []
      ⟨some wire.output, tree.time + changed.time + wire.time + 2⟩

theorem pad_correct (input : Bits) (rs : List Unit) :
    (∃ a, (check input a).output = true) ↔
      ∃ output a, (pad input rs).output = some output ∧ (check output a).output = true := by
  cases h : (parse input).output with
  | none =>
    simp [check, pad, h]
  | some f =>
    have orig (a : Bits) :
        (check input a).output = (Clock.checkRaw f.denote a).output := by
      simp [check, h, checkTree_correct]
    have semantics := Clock.padding_preserves_on_all_inputs f.denote rs.length
    have padEq := padTree_denote f rs
    cases p : (padTree f rs).output with
    | none =>
      simp only [p, Option.map_none] at padEq
      simp [orig, pad, h, p, semantics, ← padEq]
    | some g =>
      simp only [p, Option.map_some] at padEq
      have wire (a : Bits) :
          (check (writeFormula g []).output a).output = (Clock.checkRaw g.denote a).output := by
        simp [check, parse_roundtrip, checkTree_correct]
      simp [orig, pad, h, p, wire, semantics, ← padEq]

/-- `s` is the wire length and `k` counts the explicit pair requests. The bound
includes parsing, validation, generation and every emitted output bit. -/
theorem pad_time (input : Bits) (rs : List Unit) :
    (pad input rs).time ≤
      input.length * (input.length + 2) + 3 * input.length +
      rs.length * (2 * (input.length + 2 * rs.length) + 23) + 4 * rs.length +
      2 * rs.length * (4 * (input.length + 2 * rs.length) + 8) + 8 := by
  have parseBound := parse_time input
  dsimp only [pad]
  split
  · dsimp only
    omega
  · rename_i f h
    have fs := parse_size h
    have tree := padTree_time f rs
    rw [fs] at tree
    split
    · dsimp only
      omega
    · rename_i g hg
      have shape : g = (construct f rs).output := by
        dsimp only [padTree] at hg
        split at hg
        · exact (Option.some.inj hg).symm
        · contradiction
      have wire := (writeFormula_spec g []).2
      have size := construct_size f rs
      rw [← shape, fs] at size
      have width : f.count.length ≤ input.length := fs ▸ count_width_le_size f
      have scaled := Nat.mul_le_mul_left (2 * rs.length)
        (show 4 * (f.count.length + 2 * rs.length) + 8 ≤
          4 * (input.length + 2 * rs.length) + 8 by omega)
      dsimp only
      omega

theorem binary_controls :
    (parse [true]).output.isNone = true ∧
    (parse [false, false, true]).output.isNone = true ∧
    (check (writeFormula ⟨[true], [[([], true)]]⟩ []).output [true]).output = true ∧
    (check (writeFormula ⟨[true], [[([true], true)]]⟩ []).output [true]).output = false ∧
    (pad (writeFormula ⟨[true], [[([], true)]]⟩ []).output [()]).output.isSome = true ∧
    (pad [false, false, true] [()]).output = none := by
  have truncated : (parse [true]).output = none := by
    simp [parse, readFormula, readPair, readList, readBit]
  have bit : Reads readBit bitWriter := fun _ _ => ⟨rfl, rfl⟩
  have wirePrefix : Reads (readPair readWord readClauses)
      (writePair wordWriter (writeList (writeList literalWriter))) :=
    readPair_reads (readList_reads bit)
      (readList_reads (readList_reads (readPair_reads (readList_reads bit) bit)))
  have suffix : (readFormula [false, false, true]).rest = [true] :=
    (wirePrefix ([], []) [true]).2
  have trailing : (parse [false, false, true]).output = none := by
    simp [parse, suffix]
  have written (f : Formula) (a : Bits) :
      (check (writeFormula f []).output a).output = (Clock.checkRaw f.denote a).output := by
    simp [check, parse_roundtrip, checkTree_correct]
  have good : (check (writeFormula ⟨[true], [[([], true)]]⟩ []).output [true]).output = true := by
    rw [written]
    decide
  have bad : (check (writeFormula ⟨[true], [[([true], true)]]⟩ []).output [true]).output = false := by
    rw [written]
    decide
  obtain ⟨out, _, emits, _⟩ := (pad_correct (writeFormula ⟨[true], [[([], true)]]⟩ []).output [()]).mp
    ⟨[true], good⟩
  exact ⟨by simp [truncated], by simp [trailing], good, bad, by simp [emits], by simp [pad, trailing]⟩

end AEC.Complexity.SAT.Binary

#print axioms AEC.Complexity.SAT.Binary.fresh
#print axioms AEC.Complexity.SAT.Binary.decodeClauses
#print axioms AEC.Complexity.SAT.Binary.fresh_denote
#print axioms AEC.Complexity.SAT.Binary.fresh_width
#print axioms AEC.Complexity.SAT.Binary.fresh_time
#print axioms AEC.Complexity.SAT.Binary.fresh_size
#print axioms AEC.Complexity.SAT.Binary.construct
#print axioms AEC.Complexity.SAT.Binary.construct_denote
#print axioms AEC.Complexity.SAT.Binary.construct_size
#print axioms AEC.Complexity.SAT.Binary.padTree
#print axioms AEC.Complexity.SAT.Binary.padTree_denote
#print axioms AEC.Complexity.SAT.Binary.padTree_time
#print axioms AEC.Complexity.SAT.Binary.pad
#print axioms AEC.Complexity.SAT.Binary.pad_correct
#print axioms AEC.Complexity.SAT.Binary.pad_time
#print axioms AEC.Complexity.SAT.Binary.binary_controls
