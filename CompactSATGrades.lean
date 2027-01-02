import CompactSATContracts

/-! Resource grades for producing an exact response to a compact request. -/
set_option warningAsError true

namespace AEC.Complexity.SAT.Binary.Compact

open Clock (Timed)
open Symmetry

abbrev Producer := Request → Timed Bits

/-- Replay binds every bit, including any zero extension. The comparison stops
at the end of the expected output even for a longer, untrusted proposal. -/
def same : Bits → Bits → Timed Bool
  | [], [] => ⟨true, 1⟩
  | [], _ :: _ | _ :: _, [] => ⟨false, 1⟩
  | b :: bs, c :: cs =>
    let t := same bs cs
    ⟨(b == c) && t.output, t.time + 1⟩

theorem same_spec (bs cs : Bits) :
    ((same bs cs).output = true ↔ bs = cs) ∧ (same bs cs).time ≤ bs.length + 1 := by
  induction bs generalizing cs with
  | nil => cases cs <;> simp [same]
  | cons b bs ih =>
    cases cs with
    | nil => simp [same]
    | cons c cs =>
      obtain ⟨eq, t⟩ := ih cs
      simp only [same, Bool.and_eq_true, beq_iff_eq, eq, List.cons.injEq, List.length_cons]
      exact ⟨trivial, Nat.add_le_add_right t 1⟩

/-- The local witness is the response wire, not a SAT assignment.
The operation-specific semantic theorems identify what replay certifies. -/
def task (p : Producer) : Problem where
  Code := Request
  WF _ := True
  Witness _ := Bits
  Eligible x w := (p x.val).output = w
  Forbidden _ _ := False
  Evidence _ _ := Unit
  verify x w _ := (same (p x.val).output w).output
  verify_sound _ _ _ h := ⟨(same_spec _ _).1.mp h, id⟩

def encoding (p : Producer) : Encoding (task p) where
  size x := x.val.size
  witnessLength _ w := w.length
  evidenceLength _ _ := 0
  verifyTime x z := (p x.val).time + (same (p x.val).output z.1).time

/-- Charge one workspace cell per step as an allocation allowance and one
per buffered output bit. This is a logical charge, not a runtime heap profile. -/
def machine (p : Producer) : Machine (task p) where
  Program := Unit
  run _ x :=
    let t := p x.val
    ⟨some ⟨t.output, ()⟩, t.time, t.time + t.output.length⟩

def evidence (cost : Nat → Nat) : EvidenceBudget :=
  ⟨cost, fun _ => 0, fun n => cost n + (cost n + 1)⟩

def production (cost : Nat → Nat) : ProductionBudget :=
  ⟨cost, fun n => cost n + cost n⟩

theorem replay_time (p : Producer) (cost : Nat → Nat)
    (clock : ∀ x, (p x).time ≤ cost x.size) (writes : ∀ x, (p x).output.length ≤ (p x).time)
    (x : (task p).Input) (z : Proposal (task p) x) :
    (encoding p).verifyTime x z ≤ (evidence cost).verify ((encoding p).size x) :=
  Nat.add_le_add (clock x.val) (Nat.le_trans (same_spec (p x.val).output z.1).2
    (Nat.add_le_add_right (Nat.le_trans (writes x.val) (clock x.val)) 1))

def certified (p : Producer) (cost : Nat → Nat)
    (clock : ∀ x, (p x).time ≤ cost x.size) (writes : ∀ x, (p x).output.length ≤ (p x).time) :
    Uniform (encoding p) (machine p) (evidence cost) (production cost) where
  program := ()
  pair x := ⟨(p x.val).output, (), (same_spec _ _).1.mpr rfl⟩
  emits _ := rfl
  production x := ⟨clock x.val,
    Nat.add_le_add (clock x.val) (Nat.le_trans (writes x.val) (clock x.val))⟩
  evidence x := ⟨Nat.le_trans (writes x.val) (clock x.val), Nat.le_refl _,
    replay_time p cost clock writes x _⟩

def boundedUniform (cap : Nat) :=
  certified (bounded cap) (boundedCost cap) (bounded_time cap) (bounded_length cap)

def succinctUniform :=
  certified pack (fun n => 2 * n + 1) (fun x => (pack_size x).2.2)
    (fun x => Nat.le_of_eq (pack_size x).2.1.symm)

/-- Total explicit response, including the two-bit invalid tag. The reference
clock counts the old pad call and tags, omitting request preparation. -/
def explicit (x : Request) : Timed Bits :=
  ⟨reply (expand x).output, (expand x).time + 2⟩

/-- The length obstruction applies even before a producing program is chosen. -/
theorem explicit_witness (m : Nat) (x : (task explicit).Input) (hx : x.val = spike m)
    (z : Fiber (task explicit) x) :
    4 + 16 * 2 ^ m ≤ (encoding explicit).witnessLength x z.1 := by
  have eq : (explicit x.val).output = z.1 := z.2.sound.1
  obtain ⟨out, h, len, _⟩ := exponential m
  change _ ≤ List.length z.1
  rw [← eq, hx]
  simp only [explicit, h, reply, List.length_cons]
  omega

theorem no_polynomial_witness (B : EvidenceBudget) (c d cutoff : Nat)
    (limit : ∀ n ≥ cutoff, B.witness n ≤ c * n ^ d) :
    ¬ Pointwise (encoding explicit) B := by
  intro all
  obtain ⟨m, far, big⟩ := beats_polynomial c d cutoff
  let x : (task explicit).Input := ⟨spike m, trivial⟩
  obtain ⟨z, cost⟩ := all x
  have small := Nat.le_trans (explicit_witness m x rfl z) cost.1
  change _ ≤ B.witness (spike m).size at small
  rw [(spike_spec m).1] at small
  have := limit (m + 3) (by omega)
  omega

/-- Abstract machines need an output charge. No restriction on their program
representations, advice or evidence budgets is used to obtain the floor. -/
def ChargesWrites (M : Machine (task explicit)) : Prop :=
  ∀ p x (z : Fiber (task explicit) x), (M.run p x).output = some (proposal z) →
    (encoding explicit).witnessLength x z.1 ≤ (M.run p x).time

theorem explicit_charges : ChargesWrites (machine explicit) := by
  intro p x z _
  have eq : (explicit x.val).output = z.1 := z.2.sound.1
  change List.length z.1 ≤ (explicit x.val).time
  rw [← eq]
  unfold explicit
  cases h : (expand x.val).output with
  | none => simp [reply]
  | some out =>
    have := (explicit_floor h).2
    simp only [reply, List.length_cons]
    omega

theorem no_polynomial_production (M : Machine (task explicit)) (writes : ChargesWrites M)
    (B : EvidenceBudget) (T : ProductionBudget) (c d cutoff : Nat)
    (limit : ∀ n ≥ cutoff, T.time n ≤ c * n ^ d) :
    ¬ Nonempty (Uniform (encoding explicit) M B T) := by
  rintro ⟨s⟩
  obtain ⟨m, far, big⟩ := beats_polynomial c d cutoff
  let x : (task explicit).Input := ⟨spike m, trivial⟩
  have small := Nat.le_trans (explicit_witness m x rfl (s.pair x))
    (Nat.le_trans (writes s.program x (s.pair x) (s.emits x)) (s.production x).1)
  change _ ≤ T.time (spike m).size at small
  rw [(spike_spec m).1] at small
  have := limit (m + 3) (by omega)
  omega

theorem no_polynomial_advice (M : Machine (task explicit)) (writes : ChargesWrites M)
    (B : EvidenceBudget) (T : ProductionBudget) (c d cutoff : Nat)
    (limit : ∀ n ≥ cutoff, T.time n ≤ c * n ^ d)
    (length : M.Program → Nat) (allowance : Nat → Nat) :
    ¬ Nonempty (ByLength (encoding explicit) M B T length allowance) := by
  rintro ⟨s⟩
  obtain ⟨m, far, big⟩ := beats_polynomial c d cutoff
  let x : (task explicit).Input := ⟨spike m, trivial⟩
  have small := Nat.le_trans (explicit_witness m x rfl (s.pair x))
    (Nat.le_trans (writes _ x (s.pair x) (s.emits x)) (s.production x).1)
  change _ ≤ T.time (spike m).size at small
  rw [(spike_spec m).1] at small
  have := limit (m + 3) (by omega)
  omega

/-- Zero extension, exact cap, one short, a large refusal and an invalid source. -/
theorem boundary_controls :
    (decodeCapped [false, false] 0).output = some [] ∧
    (decodeCapped [false, true, false] 2).output = some [(), ()] ∧
    (bounded 1 (spike 1)).output = [false] ∧
    (bounded 3 (spike 128)).output = [false] ∧
    (bounded 0 ⟨[true], []⟩).output = [true, false] ∧
    (bounded 0 ⟨[false, false], []⟩).output = [true, true, false, false] := by
  have large : (bounded 3 (spike 128)).output = [false] := by
    rw [refused_iff, (spike_spec 128).2.1]
    decide
  have bad : (parse [true]).output = none := by
    simp [parse, readFormula, readPair, readList, readBit]
  have good := parse_roundtrip (Formula.mk [] [])
  change (parse [false, false]).output = _ at good
  refine ⟨rfl, rfl, rfl, large, ?_, ?_⟩
  · rw [bounded_spec]
    simp only [show value [] ≤ 0 by decide, ite_true]
    simp [expand, pad, bad, reply]
  · rw [bounded_spec]
    simp only [show value [] ≤ 0 by decide, ite_true]
    simp only [expand, pad, good]
    rfl

theorem descriptor_controls :
    unpack [true] = none ∧
    (succinctCheck (pack (spike 128)).output []).output = true ∧
    (task pack).verify ⟨spike 1, trivial⟩ (pack (spike 2)).output () = false := by
  refine ⟨?_, (succinctCheck_spec _ _).mpr
    ⟨_, unpack_pack (spike 128), (spike_spec 128).2.2⟩, ?_⟩
  · simp [unpack, readWord, readList, readBit]
  · rfl

end AEC.Complexity.SAT.Binary.Compact

#print axioms AEC.Complexity.SAT.Binary.Compact.Producer
#print axioms AEC.Complexity.SAT.Binary.Compact.same
#print axioms AEC.Complexity.SAT.Binary.Compact.same_spec
#print axioms AEC.Complexity.SAT.Binary.Compact.task
#print axioms AEC.Complexity.SAT.Binary.Compact.encoding
#print axioms AEC.Complexity.SAT.Binary.Compact.machine
#print axioms AEC.Complexity.SAT.Binary.Compact.evidence
#print axioms AEC.Complexity.SAT.Binary.Compact.production
#print axioms AEC.Complexity.SAT.Binary.Compact.replay_time
#print axioms AEC.Complexity.SAT.Binary.Compact.certified
#print axioms AEC.Complexity.SAT.Binary.Compact.boundedUniform
#print axioms AEC.Complexity.SAT.Binary.Compact.succinctUniform
#print axioms AEC.Complexity.SAT.Binary.Compact.explicit
#print axioms AEC.Complexity.SAT.Binary.Compact.explicit_witness
#print axioms AEC.Complexity.SAT.Binary.Compact.no_polynomial_witness
#print axioms AEC.Complexity.SAT.Binary.Compact.ChargesWrites
#print axioms AEC.Complexity.SAT.Binary.Compact.explicit_charges
#print axioms AEC.Complexity.SAT.Binary.Compact.no_polynomial_production
#print axioms AEC.Complexity.SAT.Binary.Compact.no_polynomial_advice
#print axioms AEC.Complexity.SAT.Binary.Compact.boundary_controls
#print axioms AEC.Complexity.SAT.Binary.Compact.descriptor_controls
