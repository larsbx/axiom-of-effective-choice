import WildExtension

/-! Exhausting a rational line in a torsion-free quotient by nested cyclic groups. -/
set_option warningAsError true
namespace AEC.Wild
variable {Q : Type} [AddCommGroup Q]

def Torsionless (Q : Type) [AddCommGroup Q] : Prop :=
  ∀ (k : ℤ), k ≠ 0 → ∀ x : Q, k • x = 0 → x = 0

theorem division_step (tf : Torsionless Q) (x : Q) (n : ℕ) (hn : 0 < n) :
    ∃ y : Q, (∃ q : ℕ, x = q • y) ∧
      ∀ z : Q, ∀ k : ℤ, n • z = k • x → ∃ r : ℤ, z = r • y := by
  classical
  let good (a : ℕ) := 0 < a ∧ ∃ y : Q, n • y = (a : ℤ) • x
  have ex : ∃ a, good a := ⟨n,hn,x,(natCast_zsmul x n).symm⟩
  let a := Nat.find ex
  obtain ⟨ha,y,hy⟩ : good a := Nat.find_spec ex
  have key (z : Q) (k : ℤ) (e : n • z = k • x) : z = (k / (a : ℤ)) • y := by
    let r := k % (a : ℤ)
    have hr : 0 ≤ r := Int.emod_nonneg k (by omega)
    have lt : r < a := Int.emod_lt_of_pos k (by omega)
    have rel : n • (z - (k / (a : ℤ)) • y) = r • x := by
      rw [smul_sub, smul_comm n, e, hy, ← mul_smul, ← sub_smul, mul_comm, ← Int.emod_def]
    have hz : r = 0 := by
      by_contra h
      have low : a ≤ r.toNat := Nat.find_min' ex
        ⟨by omega, _, rel.trans (by rw [Int.toNat_of_nonneg hr])⟩
      omega
    rw [hz,zero_smul] at rel
    exact sub_eq_zero.mp (tf (n : ℤ) (by omega) _ (by rwa [natCast_zsmul]))
  refine ⟨y, ?_, fun z k e => ⟨_,key z k e⟩⟩
  have h : 0 ≤ (n : ℤ) / a := Int.ediv_nonneg (by omega) (by omega)
  refine ⟨((n : ℤ) / a).toNat, ?_⟩
  rw [← natCast_zsmul, Int.toNat_of_nonneg h]
  exact key x n (natCast_zsmul x n).symm

def factor (i : ℕ) := (Nat.unpair i).1 + 1

theorem tower (tf : Torsionless Q) (x : Q) (hx : x ≠ 0) :
    ∃ (y : ℕ → Q) (q : ℕ → ℕ), y 0 = x ∧ (∀ i, y i ≠ 0) ∧
      (∀ i, y i = q i • y (i+1)) ∧ ∀ i (z : Q) (k : ℤ),
        factor i • z = k • y i → ∃ r : ℤ, z = r • y (i+1) := by
  choose next spec using fun (i : ℕ) (z : Q) => division_step tf z (factor i) (Nat.succ_pos _)
  let y : ℕ → Q := Nat.rec x (fun i z => next i z)
  choose q hq using fun i => (spec i (y i)).1
  have eq (i : ℕ) : y i = q i • y (i+1) := hq i
  refine ⟨y,q,rfl,?_,eq, fun i => (spec i (y i)).2⟩
  intro i
  induction i with
  | zero => exact hx
  | succ i ih =>
    intro he
    apply ih
    rw [eq i, he, smul_zero]

end AEC.Wild

#print axioms AEC.Wild.Torsionless
#print axioms AEC.Wild.division_step
#print axioms AEC.Wild.factor
#print axioms AEC.Wild.tower
