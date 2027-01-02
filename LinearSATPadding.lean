import LinearSATValidation
import CompactSATBudget

/-! Validate before materializing a compact request. Preserve the original wire and tags. -/
set_option warningAsError true

namespace AEC.Complexity.SAT.Binary.Compact.Linear

open Clock (Timed appendTimed appendTimed_spec)

/-- Build the request spine by doubling from the most significant end.
The count is never converted to a natural for execution. -/
def markers : Bits → Timed (List Unit)
  | [] => ⟨[], 1⟩
  | b :: bs =>
    let r := markers bs
    let t := appendTimed r.output r.output
    ⟨if b then () :: t.output else t.output, r.time + t.time + 1⟩

theorem markers_spec (bs : Bits) :
    (markers bs).output = List.replicate (value bs) () ∧
      (markers bs).time + ones bs = 2 * bs.length + value bs + 1 := by
  induction bs with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    obtain ⟨eq, t⟩ := ih
    simp only [markers, (appendTimed_spec _ _).1, (appendTimed_spec _ _).2,
      eq, List.length_replicate, ones, value, List.length_cons]
    refine ⟨?_, by omega⟩
    cases b <;> simp [Bool.toNat, Nat.two_mul, Nat.add_comm 1,
      List.replicate_succ]

def build (f : Formula) (bs : Bits) : Timed Bits :=
  let rs := markers bs
  let g := construct f rs.output
  let w := writeFormula g.output []
  ⟨w.output, rs.time + g.time + w.time + 1⟩

theorem build_time (f : Formula) (bs : Bits) :
    let t := build f bs
    2 * bs.length + t.output.length ≤ t.time ∧
      t.time ≤ t.output.length + 2 * bs.length + 25 * value bs + f.size + 5 := by
  obtain ⟨eq, cost⟩ := markers_spec bs
  have k : (markers bs).output.length = value bs := by rw [eq, List.length_replicate]
  have t := fresh_cost f.count (markers bs).output
  rw [k] at t
  have w := ones_le f.count
  have b := ones_value bs
  have len : f.clauses.length ≤ cnfSize f.clauses := Clock.list_length_le_size _ _
  have bound : f.clauses.length + ones f.count ≤ f.size := by
    simp only [Formula.size, wordSize_eq]
    omega
  simp only [build, (writeFormula_spec _ _).1, (writeFormula_spec _ _).2,
    List.length_nil, Nat.add_zero, construct, (appendTimed_spec _ _).2]
  omega

/-- Uncapped run, including marker generation. Failure never evaluates 'build'. -/
def expand (x : Request) : Timed (Option Bits) :=
  let p := source x.input
  match p.output with
  | none => ⟨none, p.time + 1⟩
  | some f =>
    let w := build f x.pairs
    ⟨some w.output, p.time + w.time + 1⟩

theorem expand_eq (x : Request) : (expand x).output = (Compact.expand x).output := by
  cases hp : (parse x.input).output with
  | none => simp [expand, source, hp, Compact.expand, pad]
  | some f =>
    cases hv : (Binary.validate f).output <;>
      simp [expand, source, hp, validate_eq, hv, Compact.expand, pad, padTree,
        build, (markers_spec _).1]

theorem expand_correct (x : Request) :
    (∃ a, (check x.input a).output = true) ↔
      ∃ out a, (expand x).output = some out ∧ (check out a).output = true := by
  simp only [expand_eq]
  exact Compact.expand_correct x

theorem invalid_time {x : Request} (h : (expand x).output = none) :
    (expand x).time ≤ 2 * x.input.length + 4 := by
  have t := source_time x.input
  cases hp : (source x.input).output with
  | none => simp only [expand, hp]; omega
  | some f => simp [expand, hp] at h

theorem expand_cost {x : Request} {out : Bits} (h : (expand x).output = some out) :
    2 * x.pairs.length + out.length ≤ (expand x).time ∧
      (expand x).time ≤ out.length + 2 * x.pairs.length + 25 * value x.pairs +
        3 * x.input.length + 9 := by
  cases hp : (source x.input).output with
  | none => simp [expand, hp] at h
  | some f =>
    have p := source_time x.input
    have sz := parse_size ((source_iff _ _).mp hp).1
    obtain ⟨lo, hi⟩ := build_time f x.pairs
    rw [sz] at hi
    simp only [expand, hp, Option.some.injEq] at h ⊢
    rw [← h]
    omega

theorem expand_tight {x : Request} {out : Bits} (h : (expand x).output = some out) :
    2 * x.pairs.length + out.length ≤ (expand x).time ∧
      (expand x).time ≤ 2 * x.pairs.length + 4 * out.length + 9 := by
  have floor := (explicit_floor ((expand_eq x).symm.trans h)).1
  have := expand_cost h
  omega

/-- Like the old numeric cap, this word is a fixed program parameter.
Preparing a cap from a separately supplied word is charged once. -/
structure Limit where
  bits : Bits
  ready : (trim bits).output = bits

def prepare (bs : Bits) : Timed Limit :=
  let t := trim bs
  ⟨⟨t.output, trim_fixed bs⟩, t.time⟩

theorem prepare_spec (bs : Bits) :
    value (prepare bs).output.bits = value bs ∧ (prepare bs).time = bs.length + 1 :=
  ⟨trim_value bs, trim_time bs⟩

def fits (cap : Limit) (bs : Bits) : Timed Bool := compareWith bs cap.bits true

theorem fits_spec (cap : Limit) (bs : Bits) :
    ((fits cap bs).output = true ↔ value bs ≤ value cap.bits) ∧
      (fits cap bs).time = bs.length + 1 := by
  refine ⟨?_, compare_time _ _ _⟩
  have eq := compare_eq bs cap.bits true
  rw [cap.ready] at eq
  rw [fits, eq, lessWith_output]
  simp only [and_true]
  omega

/-- Overflow takes precedence over invalid input. No source access on overflow. -/
def bounded (cap : Limit) (x : Request) : Timed Bits :=
  let a := fits cap x.pairs
  if a.output then
    let r := expand x
    ⟨reply r.output, a.time + r.time + 3⟩
  else ⟨[false], a.time + 2⟩

theorem bounded_eq (cap : Limit) (x : Request) :
    (bounded cap x).output = (Compact.bounded (value cap.bits) x).output := by
  rw [bounded_spec]
  simp only [bounded, (fits_spec _ _).1, expand_eq]
  split <;> rfl

theorem bounded_correct (cap : Limit) (x : Request) :
    (∃ out a, (bounded cap x).output = true :: true :: out ∧ (check out a).output = true) ↔
      value x.pairs ≤ value cap.bits ∧ ∃ a, (check x.input a).output = true := by
  rw [bounded_eq]
  exact Compact.bounded_correct _ _

theorem refusal_exact {cap : Limit} {x : Request} (h : value cap.bits < value x.pairs) :
    (bounded cap x).output = [false] ∧ (bounded cap x).time = x.pairs.length + 3 := by
  simp only [bounded, (fits_spec _ _).1, Nat.not_le_of_gt h, ite_false, (fits_spec _ _).2]
  exact ⟨trivial, trivial⟩

theorem admitted {cap : Limit} {x : Request} (ok : value x.pairs ≤ value cap.bits) :
    (bounded cap x).output = reply (expand x).output ∧
      (bounded cap x).time = x.pairs.length + (expand x).time + 4 := by
  simp only [bounded, (fits_spec _ _).1, ok, ite_true, (fits_spec _ _).2]
  exact ⟨trivial, by omega⟩

theorem invalid_linear {cap : Limit} {x : Request} (ok : value x.pairs ≤ value cap.bits)
    (h : (expand x).output = none) :
    (bounded cap x).output = [true, false] ∧
      (bounded cap x).time ≤ x.pairs.length + 2 * x.input.length + 8 := by
  rw [(admitted ok).1, (admitted ok).2, h]
  exact ⟨rfl, by have := invalid_time h; omega⟩

theorem bounded_tight {cap : Limit} {x : Request} {out : Bits}
    (ok : value x.pairs ≤ value cap.bits) (h : (expand x).output = some out) :
    3 * x.pairs.length + out.length + 4 ≤ (bounded cap x).time ∧
      (bounded cap x).time ≤ 3 * x.pairs.length + 4 * out.length + 13 := by
  rw [(admitted ok).2]
  have := expand_tight h
  omega

end AEC.Complexity.SAT.Binary.Compact.Linear

#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.markers
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.markers_spec
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.build
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.build_time
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.expand
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.expand_eq
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.expand_correct
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.invalid_time
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.expand_cost
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.expand_tight
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.Limit
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.prepare
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.prepare_spec
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.fits
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.fits_spec
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.bounded
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.bounded_eq
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.bounded_correct
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.refusal_exact
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.admitted
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.invalid_linear
#print axioms AEC.Complexity.SAT.Binary.Compact.Linear.bounded_tight
