import Mathlib.Data.Nat.Size
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option warningAsError true
namespace AEC.RootCert.Bit

/-- Signed magnitudes. The extra bit also covers zero. -/
def width (x : ℤ) := x.natAbs.size + 1

theorem size_mul (x y : ℕ) : (x*y).size ≤ x.size + y.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

theorem width_mul (x y : ℤ) : width (x*y) ≤ width x + width y := by
  unfold width
  rw [Int.natAbs_mul]
  have := size_mul x.natAbs y.natAbs
  omega

theorem width_pow (x : ℤ) (n : ℕ) : width (x^n) ≤ n * width x + 2 := by
  induction n with
  | zero => simp [width]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    have := width_mul (x^n) x
    omega

/-- Schoolbook product with room for signs, copies and loop control.
    The flag suppresses instrumentation in the ordinary executable. -/
def mulCost (bill : Bool) (x y : ℤ) :=
  if bill then 8 * (width x + width y + 2)^2 else 0

def power (bill : Bool) (x : ℤ) : ℕ → ℤ × ℕ
  | 0 => (1,1)
  | n+1 =>
    let p := power bill x n
    (p.1 * x, p.2 + mulCost bill p.1 x)

theorem power_val (b x n) : (power b x n).1 = x^n := by
  induction n <;> simp [power, *, pow_succ]

def powBudget (w n : ℕ) := 1 + n * (8 * (n*w + 4)^2)

theorem power_cost (b x n) : (power b x n).2 ≤ powBudget (width x) n := by
  induction n with
  | zero => simp [power, powBudget]
  | succ n ih =>
    simp only [power, power_val]
    have h : mulCost b (x^n) x ≤ 8 * ((n+1)*width x + 4)^2 := by
      unfold mulCost
      split
      · have := width_pow x n
        rw [Nat.succ_mul n]
        gcongr 8 * ?_ ^ 2
        omega
      exact Nat.zero_le _
    unfold powBudget at *
    rw [Nat.succ_mul n (8 * _), ← add_assoc]
    apply Nat.add_le_add _ h
    apply ih.trans
    gcongr
    omega

/-- Try one bit, from most significant to least. A shift of 1 builds the mask. -/
def walk (b : Bool) (a n : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, lo => (lo,1)
  | j+1, lo =>
    let m := lo + (1 <<< j)
    let p := power b m n
    let r := walk b a n j (if p.1 ≤ (a : ℤ) then m else lo)
    (r.1, r.2 + p.2 + (if b then 16 * (m.size + a.size + width p.1 + 4)^2 else 0))

theorem walk_interval (b : Bool) (a n : ℕ) (j lo : ℕ)
    (hl : lo^n ≤ a) (hu : a < (lo+2^j)^n) :
    (walk b a n j lo).1 ^ n ≤ a ∧ a < ((walk b a n j lo).1 + 1)^n := by
  induction j generalizing lo with
  | zero => simpa [walk] using And.intro hl hu
  | succ j ih =>
    simp only [walk, power_val, ← Int.natCast_pow, Int.ofNat_le, Nat.shiftLeft_eq,
      one_mul]
    rw [pow_succ 2 j, show lo+2^j*2 = lo+2^j+2^j by omega] at hu
    split
    · exact ih _ (by assumption) hu
    · exact ih _ hl (by omega)

/-- One more bit than the quotient of the magnitude length by n. -/
def steps (a n : ℕ) := a.size / n + 1

theorem steps_bounds (a n : ℕ) : steps a n ≤ a.size + 1 ∧ steps a n * n ≤ a.size + n := by
  unfold steps
  rw [Nat.succ_mul]
  exact ⟨Nat.add_le_add_right (Nat.div_le_self _ _) _, Nat.add_le_add_right (Nat.div_mul_le_self _ _) _⟩

theorem steps_cover (a : ℕ) {n : ℕ} (hn : n ≠ 0) : a < (2 ^ steps a n)^n := by
  rw [← pow_mul]
  apply (Nat.lt_size_self _).trans_le
  apply Nat.pow_le_pow_right (by decide)
  unfold steps
  rw [Nat.succ_mul, Nat.mul_comm (a.size/n)]
  have := Nat.mod_add_div a.size n
  have := Nat.mod_lt a.size (Nat.pos_of_ne_zero hn)
  omega

def trialBudget (w n : ℕ) := 8 * (w+2*n+4)^2
def compareBudget (w n : ℕ) := 1 + 16 * (w+w+(w+2*n+2)+4)^2

theorem walk_cost (b : Bool) (a n j lo : ℕ) (h : lo + 2^j ≤ 2^(steps a n)) :
    (walk b a n j lo).2 ≤ 1 + j * (n * trialBudget (a.size+1) n + compareBudget (a.size+1) n) := by
  induction j generalizing lo with
  | zero => simp [walk]
  | succ j ih =>
    simp only [walk, Nat.shiftLeft_eq, one_mul]
    rw [pow_succ 2 j] at h
    let m := lo+2^j
    have sm : m.size ≤ steps a n := Nat.size_le.mpr (by
      unfold m
      have : 0 < 2^j := by positivity
      omega)
    have ms := sm.trans (steps_bounds a n).1
    have sw : n * width (m : ℤ) ≤ a.size+1+2*n := by
      simp only [width,Int.natAbs_natCast, Nat.mul_succ, Nat.mul_comm n m.size]
      have := (Nat.mul_le_mul_right n sm).trans (steps_bounds a n).2
      omega
    rw [Nat.succ_mul j, ← add_assoc, add_assoc _ (power b _ n).2]
    apply Nat.add_le_add (ih _ (by split <;> omega))
    unfold compareBudget
    rw [← add_assoc, add_comm (n * _)]
    apply Nat.add_le_add
    · apply (power_cost _ _ _).trans
      unfold powBudget trialBudget
      gcongr
    split
    · rw [power_val]
      have wp := width_pow (m : ℤ) n
      change 16 * (m.size + _ + width ((m : ℤ)^n) + 4)^2 ≤ _
      gcongr <;> omega
    exact Nat.zero_le _

def candidate (b : Bool) (x : ℤ) (n : ℕ) :=
  let r := walk b x.natAbs n (steps x.natAbs n) 0
  if x < 0 then -(r.1 : ℤ) else (r.1 : ℤ)

theorem magnitude (b : Bool) (x : ℤ) {n : ℕ} (hn : n ≠ 0) :
    (walk b x.natAbs n (steps x.natAbs n) 0).1^n ≤ x.natAbs ∧
    x.natAbs < ((walk b x.natAbs n (steps x.natAbs n) 0).1+1)^n :=
  walk_interval _ _ _ _ _ (by simp [hn])
    (by rw [zero_add]; exact steps_cover _ hn)

theorem candidate_width (b x) {n : ℕ} (hn : n ≠ 0) : width (candidate b x n) ≤ width x := by
  have h := Nat.size_le_size ((Nat.le_self_pow hn _).trans (magnitude b x hn).1)
  unfold candidate
  dsimp only
  split <;> simpa [width] using h

theorem exact_candidate (b : Bool) (y : ℤ) {n : ℕ} (hn : n ≠ 0) :
    candidate b (y^n) n ^ n = y^n := by
  have ⟨l,u⟩ := magnitude b (y^n) hn
  rw [Int.natAbs_pow, Nat.pow_lt_pow_iff_left hn] at u
  rw [Int.natAbs_pow, ← Nat.not_lt, Nat.pow_lt_pow_iff_left hn] at l
  have eq : (walk b (y^n).natAbs n (steps (y^n).natAbs n) 0).1 = y.natAbs := by rw [Int.natAbs_pow]; omega
  have ap : |y|^n = |y^n| := by rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, Int.natAbs_pow, Int.natCast_pow]
  simp only [candidate, eq, Int.natCast_natAbs]
  split
  · rename_i lt
    have odd : Odd n := Nat.not_even_iff_odd.mp fun h => (lt.not_ge (h.pow_nonneg y))
    rw [odd.neg_pow, ap, abs_of_neg lt, neg_neg]
  · rename_i ge
    rw [ap, abs_of_nonneg (le_of_not_gt ge)]

/-- Exact signed root. Charge the scan, final equality and return separately. -/
def extract (b : Bool) (x : ℤ) (n : ℕ) : Option ℤ × ℕ :=
  let r := walk b x.natAbs n (steps x.natAbs n) 0
  let y := if x < 0 then -(r.1 : ℤ) else (r.1 : ℤ)
  let p := power b y n
  (if p.1 = x then some y else none,
    r.2 + p.2 + if b then 32 * (width x + width p.1 + 2)^2 else 0)

theorem extract_eq (b x n) :
    (extract b x n).1 = if candidate b x n ^ n = x then some (candidate b x n) else none := by
  simp only [extract, candidate, power_val]
  rfl

theorem extract_ok {b x n y} (h : (extract b x n).1 = some y) : y^n = x := by
  rw [extract_eq] at h
  split at h <;> simp_all

theorem extract_none {b x n} (hn : n ≠ 0) :
    (extract b x n).1 = none ↔ ¬ ∃ y : ℤ, y^n = x := by
  constructor
  · rintro h ⟨y,rfl⟩
    rw [extract_eq, ite_eq_left (exact_candidate _ _ hn)] at h
    contradiction
  · intro h
    rw [extract_eq, ite_eq_right fun he => h ⟨_,he⟩]

def rootBudget (w n : ℕ) :=
  1 + ((w+n) * trialBudget w n + w * compareBudget w n) + powBudget w n + 32 * (w + (n*w+2) + 2)^2

theorem extract_cost (b x) {n w : ℕ} (hn : n ≠ 0) (hw : width x ≤ w) :
    (extract b x n).2 ≤ rootBudget w n := by
  have hs : x.natAbs.size ≤ w := by unfold width at hw; omega
  have hc := (candidate_width b x hn).trans hw
  change (walk b x.natAbs n (steps x.natAbs n) 0).2 + (power b (candidate b x n) n).2 +
    (if b then 32 * (width x + width (power b (candidate b x n) n).1 + 2)^2 else 0) ≤ _
  unfold rootBudget
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · apply (walk_cost _ _ _ _ _ (by simp)).trans
      rw [mul_add, ← mul_assoc]
      have h := steps_bounds x.natAbs n
      unfold trialBudget compareBudget
      unfold width at hw
      gcongr <;> omega
    apply (power_cost _ _ _).trans
    unfold powBudget
    gcongr
  split
  · rw [power_val]
    have h := width_pow (candidate b x n) n
    gcongr
    exact h.trans (by gcongr)
  exact Nat.zero_le _

end AEC.RootCert.Bit

#print axioms AEC.RootCert.Bit.width
#print axioms AEC.RootCert.Bit.size_mul
#print axioms AEC.RootCert.Bit.width_mul
#print axioms AEC.RootCert.Bit.width_pow
#print axioms AEC.RootCert.Bit.mulCost
#print axioms AEC.RootCert.Bit.power
#print axioms AEC.RootCert.Bit.power_val
#print axioms AEC.RootCert.Bit.powBudget
#print axioms AEC.RootCert.Bit.power_cost
#print axioms AEC.RootCert.Bit.walk
#print axioms AEC.RootCert.Bit.walk_interval
#print axioms AEC.RootCert.Bit.steps
#print axioms AEC.RootCert.Bit.steps_bounds
#print axioms AEC.RootCert.Bit.steps_cover
#print axioms AEC.RootCert.Bit.trialBudget
#print axioms AEC.RootCert.Bit.compareBudget
#print axioms AEC.RootCert.Bit.walk_cost
#print axioms AEC.RootCert.Bit.candidate
#print axioms AEC.RootCert.Bit.magnitude
#print axioms AEC.RootCert.Bit.candidate_width
#print axioms AEC.RootCert.Bit.exact_candidate
#print axioms AEC.RootCert.Bit.extract
#print axioms AEC.RootCert.Bit.extract_eq
#print axioms AEC.RootCert.Bit.extract_ok
#print axioms AEC.RootCert.Bit.extract_none
#print axioms AEC.RootCert.Bit.rootBudget
#print axioms AEC.RootCert.Bit.extract_cost
