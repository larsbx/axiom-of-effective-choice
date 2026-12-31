import TailWords

/-! Solving a countable chain of inhomogeneous equations by nested words. -/
set_option warningAsError true
namespace AEC.Wild
variable (w : ℕ → Word) (q : ℕ → ℕ)

def nest (s : Alphabet) (n : ℕ) : ℕ → Letters
  | 0 => []
  | d+1 => (w n).read s ++ (List.replicate (q n) (nest s (n+1) d)).flatten

theorem nest_filter {s t : Alphabet} (h : s ⊆ t) (n d : ℕ) :
    (nest w q t n d).filter (keep s) = nest w q s n d := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    simp only [nest, List.filter_append, (w n).restrict h, List.filter_flatten,
      List.map_replicate, ih]

def depth (s : Alphabet) := s.sup id + 1

theorem stable (hw : ∀ i, Tail i (w i)) (s : Alphabet) (n d : ℕ)
    (h : depth s ≤ n + d) : nest w q s n (d+1) = nest w q s n d := by
  induction d generalizing n with
  | zero =>
    have e : (w n).read s = [] := hw n s (fun i hi =>
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) h)
    simp [nest,e]
  | succ d ih =>
    rw [nest, ih (n+1) (by omega), ← nest]

theorem stable_le (hw : ∀ i, Tail i (w i)) (s : Alphabet) (n d : ℕ)
    (h : depth s ≤ d) : nest w q s n d = nest w q s n (depth s) := by
  induction h with
  | refl => rfl
  | @step m hm ih => exact (stable w q hw s n m (Nat.le_trans hm (Nat.le_add_left _ _))).trans ih

def nested (hw : ∀ i, Tail i (w i)) (n : ℕ) : Word where
  read s := nest w q s n (depth s)
  restrict {s t} h := by
    rw [nest_filter w q h]
    exact stable_le w q hw s n (depth t) (Nat.succ_le_succ (Finset.sup_mono h))

theorem equation (hw : ∀ i, Tail i (w i)) (n : ℕ) :
    wordLoop (nested w q hw n) =
      wordLoop (w n) * wordLoop (nested w q hw (n+1)) ^ q n := by
  apply Subtype.ext
  funext s
  change FreeGroup.mk (nest w q s n (depth s)) =
    FreeGroup.mk ((w n).read s) * FreeGroup.mk (nest w q s (n+1) (depth s)) ^ q n
  rw [FreeGroup.pow_mk, FreeGroup.mul_mk, ← stable w q hw s n (depth s) (by omega), nest]

theorem nested_tail (hw : ∀ i, Tail i (w i)) (n : ℕ) : Tail n (nested w q hw n) := by
  intro s h
  suffices ∀ d, nest w q s n d = [] from this _
  intro d
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    simp [nest, hw n s h, ih (n+1) (fun i hi => Nat.lt_succ_of_lt (h i hi))]

theorem solve (c : ℕ → sigma.ker) :
    ∃ a : ℕ → H, (∀ n, sigma (a n) = 0) ∧ ∀ n, a n = (c n).val + q n • a (n+1) := by
  choose v hv ht using fun n => tail_rep (c n) n
  let a (n : ℕ) : H := Additive.ofMul (cls (nested v q ht n))
  have eq (n : ℕ) : a n = (c n).val + q n • a (n+1) := by
    rw [← hv n]
    apply Additive.toMul.injective
    change cls (nested v q ht n) = cls (v n) * cls (nested v q ht (n+1)) ^ q n
    simp only [cls, equation v q ht n, map_mul, map_pow]
  refine ⟨a, ?_, eq⟩
  intro n
  funext i
  suffices ∀ d m : ℕ, i < m + d → sigma (a m) i = 0 from this (i+1) n (by omega)
  intro d
  induction d with
  | zero =>
    intro m h
    have e := nested_tail v q ht m {i} (by simpa using h)
    change (exponentSum i (FreeGroup.mk ((nested v q ht m).read {i}))).toAdd = 0
    rw [e, ← FreeGroup.one_eq_mk, map_one]
    rfl
  | succ d ih =>
    intro m h
    rw [eq m, map_add, map_nsmul, (c m).property, zero_add, Pi.smul_apply,
      ih (m+1) (by omega), smul_zero]

end AEC.Wild

#print axioms AEC.Wild.nest
#print axioms AEC.Wild.nest_filter
#print axioms AEC.Wild.depth
#print axioms AEC.Wild.stable
#print axioms AEC.Wild.stable_le
#print axioms AEC.Wild.nested
#print axioms AEC.Wild.equation
#print axioms AEC.Wild.nested_tail
#print axioms AEC.Wild.solve
