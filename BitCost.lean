import BitGenerate

set_option warningAsError true
namespace AEC.RootCert.Bit

/-- Count both signed binary components. A length prefix for each component
    uses one marker per bit plus a stop bit. Lists use cons/nil tags. -/
def weight (a : ℚ) := 2 * (width a.num + width a.den) + 2
def rowBits : Code → ℕ
  | [] => 1
  | a :: r => 1 + weight a + rowBits r

def rowsBits : Equation → ℕ
  | [] => 1
  | r :: p => 1 + rowBits r + rowsBits p

def inputBits (low : Code) (p : Equation) := rowBits low + rowsBits p

theorem row_length (r : Code) : r.length < rowBits r := by
  induction r with
  | nil => decide
  | cons a r ih => rw [List.length_cons,rowBits]; omega

theorem rows_length (p : Equation) : p.length < rowsBits p := by
  induction p with
  | nil => decide
  | cons r p ih => rw [List.length_cons,rowsBits]; omega

theorem weight_neg (a) : weight (-a) = weight a := by
  simp [weight, width]

theorem components {a : ℚ} {l : ℕ} (h : weight a ≤ l) :
    width a.num ≤ l ∧ width a.den ≤ l := by unfold weight at h; omega

theorem weight_mono (a k) : weight a ≤ rowBits (mono a k) := by
  unfold mono
  induction k with
  | zero => simp [rowBits]; omega
  | succ k ih => rw [List.replicate_succ,List.cons_append,rowBits]; omega

theorem weight_signed (low p) : weight (signed low) ≤ inputBits low (target p) := by
  have h : weight (low.headD 1) ≤ inputBits low (target p) := by
    have le : weight 1 ≤ rowsBits (target p) := by
      unfold target
      generalize mono (-p.a) p.k :: List.replicate p.t ([] : Code) = r
      induction r with
      | nil => simp [rowsBits,rowBits]; omega
      | cons x r ih => rw [List.cons_append, rowsBits]; omega
    cases low <;> simp only [inputBits,List.headD_cons,List.headD_nil,rowBits] <;> omega
  unfold signed
  dsimp only
  split
  · exact h
  rwa [weight_neg]

theorem input_bounds (low s) :
    let l := inputBits low (target s)
    low.length ≤ l ∧ s.k ≤ l ∧ s.t ≤ l ∧ weight s.a ≤ l ∧ weight (signed low) ≤ l := by
  have hd := row_length low
  have hk := row_length (mono (-s.a) s.k)
  simp only [mono,List.length_append,List.length_replicate,List.length_cons,List.length_nil] at hk
  have ht := rows_length (target s)
  have ha := weight_mono (-s.a) s.k
  rw [weight_neg] at ha
  have hm := weight_signed low s
  simp only [inputBits,target,List.length_append,List.length_cons,List.length_replicate,
    List.length_nil, List.cons_append,rowsBits,mono] at *
  omega

def pairWidth (l : ℕ) := (l*l+2) + (l*l+2)
def pairBudget (l : ℕ) := powBudget l l + powBudget l l + productBudget (pairWidth l)

theorem pair_bound {x y : ℤ} {l d k : ℕ} (b)
    (hx : width x ≤ l) (hy : width y ≤ l) (hd : d ≤ l) (hk : k ≤ l) :
    width (pairPower b x y d k).1 ≤ pairWidth l ∧ (pairPower b x y d k).2 ≤ pairBudget l := by
  have h : width (x^d) + width (y^k) ≤ pairWidth l :=
    Nat.add_le_add ((width_pow x d).trans (by gcongr)) ((width_pow y k).trans (by gcongr))
  simp only [pairPower,power_val]
  exact ⟨(width_mul _ _).trans h,
    Nat.add_le_add (Nat.add_le_add (power_bound b hx hd) (power_bound b hy hk)) (mul_bound b h)⟩

def normBudget (l : ℕ) := pairBudget l + pairBudget l + fractionBudget (pairWidth l) l

theorem norm_cost {a m : ℚ} {l d k t : ℕ} (b)
    (ha : weight a ≤ l) (hm : weight m ≤ l) (hd : d ≤ l) (hk : k ≤ l) (ht : t ≤ l) :
    (testNorm b a m d k t).2 ≤ normBudget l := by
  have u := pair_bound b (components ha).1 (components hm).1 hd hk
  have v := pair_bound b (components ha).2 (components hm).2 hd hk
  exact Nat.add_le_add (Nat.add_le_add u.2 v.2) (fraction_cost b u.1 v.1 ht)

/-- Recover the indices from the dense lists. Compare the entire target,
    including all intervening zeros and the leading coefficient. -/
def parse (p : Equation) : Option Shape :=
  let r := p.headD []
  let s : Shape := ⟨-(r.reverse.headD 0), r.length-1, p.length-2⟩
  if p = target s then some s else none

theorem parse_target (s) : parse (target s) = some s := by
  simp [parse, target, mono]

theorem parse_iff (p s) : parse p = some s ↔ p = target s := by
  constructor
  · unfold parse
    dsimp only
    split
    · intro h; cases h; assumption
    simp
  rintro rfl
  exact parse_target _

/-- A fixed allowance per original input bit for list handling, sign,
    comparison, index arithmetic (including div/rem) and raw output copies.
    The arithmetic component below is metered on the traversed branch. -/
def overhead (l : ℕ) := 128 * (l+1) * (l+1)^2

def budget (l : ℕ) := overhead l + (fractionBudget l l + normBudget l)

def run (b : Bool) (low : Code) (p : Equation) : Verdict × ℕ :=
  let cost := if b then overhead (inputBits low p) else 0
  match parse p with
  | none => (.unknown, cost)
  | some s =>
    let r := generate b low s
    (r.1, cost + r.2)

theorem generate_cost (b low s) :
    let l := inputBits low (target s)
    (generate b low s).2 ≤ fractionBudget l l + normBudget l := by
  obtain ⟨hd,hk,ht,ha,hm⟩ := input_bounds low s
  have hp := fraction_cost b (components ha).1 (components ha).2 ht
  have hr := norm_cost b ha hm hd hk ht
  unfold generate
  dsimp only
  split
  · exact hp.trans (Nat.le_add_right _ _)
  exact Nat.add_le_add hp hr

theorem input_polynomial (low p) : (run true low p).2 ≤ budget (inputBits low p) := by
  unfold run budget
  simp only [↓reduceIte]
  split
  · exact Nat.le_add_right _ _
  rename_i s hs
  rw [(parse_iff _ _).mp hs]
  exact Nat.add_le_add_left (generate_cost _ _ _) _

theorem run_val (b low p) : (run b low p).1 =
    (match parse p with
    | some s => (generate b low s).1
    | none => .unknown) := by
  unfold run
  cases parse p <;> rfl

theorem output_size {b low p w} (hit : (run b low p).1 = .found w) :
    let l := inputBits low p
    width w.y ≤ scaledWidth l l ∧ width w.v ≤ l ∧ w.j ≤ l := by
  rw [run_val] at hit
  cases hs : parse p with
  | none => rw [hs] at hit; contradiction
  | some s =>
    rw [hs] at hit
    rw [(parse_iff _ _).mp hs]
    obtain ⟨_,hk,ht,ha,_⟩ := input_bounds low s
    have h := (found_iff b low s w).mp hit
    simp only [propose] at h
    split at h
    · obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨(fraction_width hy).trans ?_, (components ha).2, (Nat.div_le_self _ _).trans hk⟩
      have e : width s.a.num + width s.a.den ≤ inputBits low (target s) := by unfold weight at ha; omega
      unfold scaledWidth
      gcongr
    contradiction

set_option maxHeartbeats 800000 in
theorem budget_expanded (l : ℕ) : budget l =
    1248*l^9 + 3936*l^8 + 13128*l^7 + 35552*l^6 + 63688*l^5 +
    114280*l^4 + 160778*l^3 + 162411*l^2 + 157861*l + 93458 := by
  unfold budget overhead normBudget pairBudget pairWidth fractionBudget scaledWidth
    rootBudget trialBudget compareBudget productBudget powBudget
  ring

theorem walk_erased (a n j lo) : (walk false a n j lo).1 = (walk true a n j lo).1 := by
  induction j generalizing lo with
  | zero => rfl
  | succ j ih => simp only [walk,power_val,ih]

theorem fraction_erased (u v t) :
    (fraction false u v t).1 = (fraction true u v t).1 := by
  simp only [fraction_val,extract_eq,candidate,walk_erased]
  rfl

theorem generate_erased (low s) :
    (generate false low s).1 = (generate true low s).1 := by
  have p : (propose false s).1 = (propose true s).1 := by simp only [propose,fraction_erased]
  have n : (testNorm false s.a (signed low) low.length s.k s.t).1 =
      (testNorm true s.a (signed low) low.length s.k s.t).1 := by
    simp only [testNorm,pair_val,fraction_erased]
  unfold generate
  dsimp only
  rw [p,n]
  cases (propose true s).1 <;> rfl

theorem run_erased (low p) : (run false low p).1 = (run true low p).1 := by
  rw [run_val,run_val]
  cases parse p <;> simp [generate_erased]

end AEC.RootCert.Bit

#print axioms AEC.RootCert.Bit.weight
#print axioms AEC.RootCert.Bit.rowBits
#print axioms AEC.RootCert.Bit.rowsBits
#print axioms AEC.RootCert.Bit.inputBits
#print axioms AEC.RootCert.Bit.row_length
#print axioms AEC.RootCert.Bit.rows_length
#print axioms AEC.RootCert.Bit.weight_neg
#print axioms AEC.RootCert.Bit.components
#print axioms AEC.RootCert.Bit.weight_mono
#print axioms AEC.RootCert.Bit.weight_signed
#print axioms AEC.RootCert.Bit.input_bounds
#print axioms AEC.RootCert.Bit.pairWidth
#print axioms AEC.RootCert.Bit.pairBudget
#print axioms AEC.RootCert.Bit.pair_bound
#print axioms AEC.RootCert.Bit.normBudget
#print axioms AEC.RootCert.Bit.norm_cost
#print axioms AEC.RootCert.Bit.parse
#print axioms AEC.RootCert.Bit.parse_target
#print axioms AEC.RootCert.Bit.parse_iff
#print axioms AEC.RootCert.Bit.overhead
#print axioms AEC.RootCert.Bit.budget
#print axioms AEC.RootCert.Bit.run
#print axioms AEC.RootCert.Bit.generate_cost
#print axioms AEC.RootCert.Bit.input_polynomial
#print axioms AEC.RootCert.Bit.run_val
#print axioms AEC.RootCert.Bit.output_size
#print axioms AEC.RootCert.Bit.budget_expanded
#print axioms AEC.RootCert.Bit.walk_erased
#print axioms AEC.RootCert.Bit.fraction_erased
#print axioms AEC.RootCert.Bit.generate_erased
#print axioms AEC.RootCert.Bit.run_erased
