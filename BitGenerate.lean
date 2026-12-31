import BitFraction
import CoverageKernel
import Mathlib.RingTheory.Coprime.Lemmas

set_option warningAsError true
namespace AEC.RootCert.Bit

def pairPower (b : Bool) (x y : ℤ) (d k : ℕ) : ℤ × ℕ :=
  let p := power b x d
  let q := power b y k
  (p.1*q.1, p.2 + q.2 + mulCost b p.1 q.1)

theorem pair_val (b x y d k) : (pairPower b x y d k).1 = x^d * y^k := by
  simp [pairPower, power_val]

def testNorm (b : Bool) (a m : ℚ) (d k t : ℕ) : Bool × ℕ :=
  let u := pairPower b a.num m.num d k
  let v := pairPower b a.den m.den d k
  let r := fraction b u.1 v.1 t
  (r.1.isSome, u.2 + v.2 + r.2)

theorem testNorm_spec (b a m d k t) :
    (testNorm b a m d k t).1 = false ↔ ¬ ∃ q : ℚ, q^(t+1) = a^d * m^k := by
  have av : (a.den : ℤ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have mv : (m.den : ℤ) ≠ 0 := by exact_mod_cast m.den_ne_zero
  simp only [testNorm, pair_val, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
    fraction_none (mul_ne_zero (pow_ne_zero _ av) (pow_ne_zero _ mv)),
    Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← div_mul_div_comm, ← div_pow,
    Rat.num_div_den]

/-- The dense target is Y^(t+1) - a X^k. -/
structure Shape where
  a : ℚ
  k : ℕ
  t : ℕ
  deriving Repr, DecidableEq

def mono (a : ℚ) (k : ℕ) : Code := List.replicate k 0 ++ [a]
def target (s : Shape) : Equation := mono (-s.a) s.k :: List.replicate s.t [] ++ [[1]]

def signed (low : Code) : ℚ :=
  let c := low.headD 1
  if low.length % 2 = 0 then c else -c

def normValue (low : Code) (s : Shape) := s.a^low.length * signed low ^ s.k

/-- Raw numerator, existing denominator and exponent of X. -/
structure Witness where
  y : ℤ
  v : ℕ
  j : ℕ
  deriving Repr, DecidableEq

def decode (w : Witness) : ProofCode := (mono ((w.y : ℚ) / w.v) w.j, [])

inductive Verdict where
  | found (w : Witness)
  | absent
  | unknown
  deriving Repr, DecidableEq

def propose (b : Bool) (s : Shape) : Option Witness × ℕ :=
  let r := fraction b s.a.num s.a.den s.t
  (if s.k % (s.t+1) = 0 then r.1.map (fun y => ⟨y,s.a.den,s.k/(s.t+1)⟩) else none, r.2)

theorem propose_ok {b s w} (hit : (propose b s).1 = some w) :
    ((w.y : ℚ) / w.v)^(s.t+1) = s.a ∧ w.j * (s.t+1) = s.k := by
  simp only [propose] at hit
  split at hit
  · rename_i h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hit
    have nz : (s.a.den : ℤ) ≠ 0 := by exact_mod_cast s.a.den_ne_zero
    exact ⟨by simpa [Rat.num_div_den] using fraction_ok nz hy, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)⟩
  contradiction

theorem propose_none (b s) :
    (propose b s).1 = none ↔ ¬ (s.t+1 ∣ s.k ∧ ∃ q : ℚ, q^(s.t+1) = s.a) := by
  have nz : (s.a.den : ℤ) ≠ 0 := by exact_mod_cast s.a.den_ne_zero
  simp only [propose, Nat.dvd_iff_mod_eq_zero]
  split <;> simp_all [fraction_none nz, Rat.num_div_den]

/-- No inference of absence from a failed proposal alone. -/
def generate (b : Bool) (low : Code) (s : Shape) : Verdict × ℕ :=
  let p := propose b s
  match p.1 with
  | some w => (.found w, p.2)
  | none =>
    let r := testNorm b s.a (signed low) low.length s.k s.t
    (if r.1 then .unknown else .absent, p.2 + r.2)

theorem found_iff (b low s w) : (generate b low s).1 = .found w ↔ (propose b s).1 = some w := by
  unfold generate
  dsimp only
  split <;> simp [*]; split <;> simp

theorem absent_iff (b low s) :
    (generate b low s).1 = .absent ↔
      (propose b s).1 = none ∧ ¬ ∃ q : ℚ, q^(s.t+1) = normValue low s := by
  unfold normValue
  rw [← testNorm_spec b]
  unfold generate
  dsimp only
  split <;> simp [*]

/-- Bézout descent from a power of a rational to the rational itself. -/
theorem descend {a y : ℚ} {n d : ℕ} (hn : n ≠ 0) (co : Nat.Coprime d n)
    (e : y^n = a^d) : ∃ q : ℚ, q^n = a := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [hn,ha]⟩
  obtain ⟨u,v,h⟩ := co.isCoprime
  refine ⟨y^u * a^v, ?_⟩
  rw [mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm u, zpow_mul, zpow_natCast, e,
    ← zpow_natCast a d, ← zpow_mul, mul_comm _ u, ← zpow_natCast (a^v), ← zpow_mul,
    ← zpow_add₀ ha, h, zpow_one]

def Regular (low : Code) (s : Shape) : Prop :=
  s.t+1 ∣ s.k ∧ Nat.Coprime low.length (s.t+1) ∧ (s.k = 0 ∨ signed low ≠ 0)

theorem regular_decides (b low s) (h : Regular low s) : (generate b low s).1 ≠ .unknown := by
  obtain ⟨div,co,nz⟩ := h
  unfold generate
  dsimp only
  split
  · simp
  rename_i miss
  have no : ¬ ∃ q : ℚ, q^(s.t+1) = normValue low s := by
    rintro ⟨q,hq⟩
    apply (propose_none _ _).mp miss
    refine ⟨div, ?_⟩
    obtain ⟨j,ej⟩ := div
    have nv : signed low ^ s.k ≠ 0 := by
      rcases nz with z|z
      · simp [z]
      exact pow_ne_zero _ z
    apply descend (y := q / signed low ^ j) (Nat.succ_ne_zero _) co
    rw [div_pow, ← pow_mul, mul_comm j, ← ej, hq, normValue, mul_div_cancel_right₀ _ nv]
  simp only [(testNorm_spec b _ _ _ _ _).mpr no]
  decide

end AEC.RootCert.Bit

#print axioms AEC.RootCert.Bit.pairPower
#print axioms AEC.RootCert.Bit.pair_val
#print axioms AEC.RootCert.Bit.testNorm
#print axioms AEC.RootCert.Bit.testNorm_spec
#print axioms AEC.RootCert.Bit.Shape
#print axioms AEC.RootCert.Bit.mono
#print axioms AEC.RootCert.Bit.target
#print axioms AEC.RootCert.Bit.signed
#print axioms AEC.RootCert.Bit.normValue
#print axioms AEC.RootCert.Bit.Witness
#print axioms AEC.RootCert.Bit.decode
#print axioms AEC.RootCert.Bit.Verdict
#print axioms AEC.RootCert.Bit.propose
#print axioms AEC.RootCert.Bit.propose_ok
#print axioms AEC.RootCert.Bit.propose_none
#print axioms AEC.RootCert.Bit.generate
#print axioms AEC.RootCert.Bit.found_iff
#print axioms AEC.RootCert.Bit.absent_iff
#print axioms AEC.RootCert.Bit.descend
#print axioms AEC.RootCert.Bit.Regular
#print axioms AEC.RootCert.Bit.regular_decides
