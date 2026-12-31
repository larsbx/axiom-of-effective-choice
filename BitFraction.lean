import BitRoot
import Mathlib.Data.Rat.Cast.Lemmas

set_option warningAsError true
namespace AEC.RootCert.Bit

theorem integral_power {q : ℚ} {x : ℤ} {n : ℕ} (hn : n ≠ 0) (h : q^n = x) :
    ∃ y : ℤ, y^n = x := by
  have hd := congrArg Rat.den h
  rw [Rat.den_pow, Rat.den_intCast, Nat.pow_eq_one] at hd
  have e := Rat.num_div_den q
  rw [hd.resolve_right hn, Nat.cast_one, div_one] at e
  exact ⟨q.num, Int.cast_injective (α := ℚ) (by rw [Int.cast_pow, e, h])⟩

/-- For a possibly unreduced fraction u/v, extract the integer root of u v^t.
    The returned integer is interpreted over v, with no normalization required. -/
def fraction (b : Bool) (u v : ℤ) (t : ℕ) : Option ℤ × ℕ :=
  let p := power b v t
  let r := extract b (u * p.1) (t+1)
  (r.1, p.2 + mulCost b u p.1 + r.2)

theorem fraction_val (b u v t) :
    (fraction b u v t).1 = (extract b (u*v^t) (t+1)).1 := by
  simp [fraction, power_val]

theorem fraction_ok {b u v t y} (hv : v ≠ 0) (h : (fraction b u v t).1 = some y) :
    ((y : ℚ) / v)^(t+1) = (u : ℚ) / v := by
  rw [fraction_val] at h
  have e := extract_ok h
  have nz : (v : ℚ) ≠ 0 := by exact_mod_cast hv
  rw [div_pow, ← Int.cast_pow, e, Int.cast_mul, Int.cast_pow, pow_succ, mul_comm _ (v : ℚ),
    mul_div_mul_right _ _ (pow_ne_zero _ nz)]

theorem fraction_none {b u v t} (hv : v ≠ 0) :
    (fraction b u v t).1 = none ↔ ¬ ∃ q : ℚ, q^(t+1) = (u : ℚ) / v := by
  constructor
  · rintro h ⟨q,hq⟩
    rw [fraction_val, extract_none (Nat.succ_ne_zero _)] at h
    have nz : (v : ℚ) ≠ 0 := by exact_mod_cast hv
    apply h
    apply integral_power (q := q*v) (Nat.succ_ne_zero t)
    rw [mul_pow,hq,Int.cast_mul,Int.cast_pow,pow_succ, mul_comm _ (v : ℚ),
      ← mul_assoc, div_mul_cancel₀ _ nz]
  · intro h
    cases he : (fraction b u v t).1 with
    | none => rfl
    | some y => exact (h ⟨_,fraction_ok hv he⟩).elim

theorem power_bound {x : ℤ} {w n l : ℕ} (b) (hw : width x ≤ w) (hn : n ≤ l) :
    (power b x n).2 ≤ powBudget w l := by
  apply (power_cost _ _ _).trans
  unfold powBudget
  gcongr

def productBudget (w : ℕ) := 8 * (w + 2)^2

theorem mul_bound {x y : ℤ} {w : ℕ} (b) (hw : width x + width y ≤ w) :
    mulCost b x y ≤ productBudget w := by
  unfold mulCost productBudget
  split
  · gcongr
  exact Nat.zero_le _

def scaledWidth (w l : ℕ) := w + (l*w + 2)

def fractionBudget (w l : ℕ) :=
  powBudget w l + productBudget (scaledWidth w l) + rootBudget (scaledWidth w l) (l+1)

theorem scaled_bound {u v : ℤ} {w t l : ℕ}
    (hu : width u ≤ w) (hv : width v ≤ w) (ht : t ≤ l) :
    width u + width (v^t) ≤ scaledWidth w l :=
  Nat.add_le_add hu ((width_pow v t).trans (by gcongr))

theorem fraction_cost {u v : ℤ} {w t l : ℕ} (b)
    (hu : width u ≤ w) (hv : width v ≤ w) (ht : t ≤ l) :
    (fraction b u v t).2 ≤ fractionBudget w l := by
  have hw := scaled_bound hu hv ht
  simp only [fraction, power_val, fractionBudget]
  apply Nat.add_le_add (Nat.add_le_add (power_bound b hv ht) (mul_bound b hw))
  apply (extract_cost b _ (Nat.succ_ne_zero _) ((width_mul _ _).trans hw)).trans
  unfold rootBudget trialBudget compareBudget powBudget
  gcongr <;> omega

theorem fraction_width {b u v t y} (h : (fraction b u v t).1 = some y) :
    width y ≤ scaledWidth (width u + width v) t := by
  rw [fraction_val, extract_eq] at h
  split at h
  · cases h
    exact (candidate_width _ _ (Nat.succ_ne_zero _)).trans
      ((width_mul _ _).trans (scaled_bound (by omega) (by omega) (le_refl _)))
  contradiction

end AEC.RootCert.Bit

#print axioms AEC.RootCert.Bit.integral_power
#print axioms AEC.RootCert.Bit.fraction
#print axioms AEC.RootCert.Bit.fraction_val
#print axioms AEC.RootCert.Bit.fraction_ok
#print axioms AEC.RootCert.Bit.fraction_none
#print axioms AEC.RootCert.Bit.power_bound
#print axioms AEC.RootCert.Bit.productBudget
#print axioms AEC.RootCert.Bit.mul_bound
#print axioms AEC.RootCert.Bit.scaledWidth
#print axioms AEC.RootCert.Bit.fractionBudget
#print axioms AEC.RootCert.Bit.scaled_bound
#print axioms AEC.RootCert.Bit.fraction_cost
#print axioms AEC.RootCert.Bit.fraction_width
