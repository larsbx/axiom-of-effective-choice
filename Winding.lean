import EarringWords
import Mathlib.Tactic.Ring

/-! The integral Heisenberg group detects signed ordered pairs on finite
projections. Its third coordinate also supplies the diagonal correction. -/
set_option warningAsError true
namespace AEC.Wild

@[ext] structure Scan where
  x : ℤ
  y : ℤ
  z : ℤ

instance scanGroup : Group Scan where
  one := ⟨0,0,0⟩
  mul a b := ⟨a.x+b.x, a.y+b.y, a.z+b.z+a.x*b.y⟩
  inv a := ⟨-a.x, -a.y, a.x*a.y-a.z⟩
  one_mul a := by
    apply Scan.ext
    · exact zero_add _
    · exact zero_add _
    · change 0 + a.z + 0 * a.y = a.z
      ring
  mul_one a := by
    apply Scan.ext
    · exact add_zero _
    · exact add_zero _
    · change a.z + 0 + a.x * 0 = a.z
      ring
  mul_assoc a b c := by
    apply Scan.ext
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · change a.z+b.z+a.x*b.y+c.z+(a.x+b.x)*c.y =
        a.z+(b.z+c.z+b.x*c.y)+a.x*(b.y+c.y)
      ring
  inv_mul_cancel a := by
    apply Scan.ext
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    · change a.x*a.y-a.z+a.z+ -a.x*a.y = 0
      ring

def transpose : Scan →* Scan where
  toFun a := ⟨a.y,a.x,a.y*a.x-a.z⟩
  map_one' := rfl
  map_mul' a b := by
    apply Scan.ext
    · rfl
    · rfl
    · change (a.y+b.y)*(a.x+b.x)-(a.z+b.z+a.x*b.y) =
        (a.y*a.x-a.z)+(b.y*b.x-b.z)+a.y*b.x
      ring

def delta (i k : ℕ) : ℤ := if i = k then 1 else 0
def scan (i j : ℕ) : FreeGroup ℕ →* Scan :=
  FreeGroup.lift fun k => ⟨delta i k, delta j k, 0⟩

theorem reverse_scan {i j : ℕ} (h : i ≠ j) (w : FreeGroup ℕ) :
    scan j i w = transpose (scan i j w) := by
  suffices scan j i = transpose.comp (scan i j) by rw [this]; rfl
  apply FreeGroup.ext_hom
  intro k
  simp only [scan, FreeGroup.lift_apply_of, MonoidHom.comp_apply]
  apply Scan.ext
  · rfl
  · rfl
  · change 0 = delta j k * delta i k - 0
    by_cases e : i = k
    · subst k; simp [delta, Ne.symm h]
    · simp [delta, e]

def exponentSum (i : ℕ) : FreeGroup ℕ →* Multiplicative ℤ :=
  FreeGroup.lift fun k => Multiplicative.ofAdd (delta i k)

def first : Scan →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd a.x
  map_one' := rfl
  map_mul' _ _ := rfl

def second : Scan →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd a.y
  map_one' := rfl
  map_mul' _ _ := rfl

theorem scan_x (i j : ℕ) (w : FreeGroup ℕ) :
    (scan i j w).x = (exponentSum i w).toAdd := by
  have h : first.comp (scan i j) = exponentSum i := by
    apply FreeGroup.ext_hom
    intro k
    simp only [MonoidHom.comp_apply, scan, exponentSum, FreeGroup.lift_apply_of]
    rfl
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h w)

theorem scan_y (i j : ℕ) (w : FreeGroup ℕ) :
    (scan i j w).y = (exponentSum j w).toAdd := by
  have h : second.comp (scan i j) = exponentSum j := by
    apply FreeGroup.ext_hom
    intro k
    simp only [MonoidHom.comp_apply, scan, exponentSum, FreeGroup.lift_apply_of]
    rfl
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h w)

theorem exp_filter (i : ℕ) (l : Letters) :
    exponentSum i (FreeGroup.mk (l.filter (keep {i}))) = exponentSum i (FreeGroup.mk l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨k,b⟩
    by_cases h : i = k
    · subst k
      rw [List.filter_cons_of_pos (by simp [keep])]
      change exponentSum i (FreeGroup.mk [(i,b)] * FreeGroup.mk (l.filter (keep {i}))) =
        exponentSum i (FreeGroup.mk [(i,b)] * FreeGroup.mk l)
      rw [map_mul, map_mul, ih]
    · rw [List.filter_cons_of_neg (by simp [keep, Ne.symm h]), ih]
      change _ = exponentSum i (FreeGroup.mk [(k,b)] * FreeGroup.mk l)
      rw [map_mul]
      have e : exponentSum i (FreeGroup.mk [(k,b)]) = 1 := by
        cases b <;> simp [exponentSum, FreeGroup.mk_eq_of, FreeGroup.mk_eq_inv_of, delta, h]
      rw [e, one_mul]

def wind (i : ℕ) : loops →* Multiplicative ℤ where
  toFun w := exponentSum i (w.val {i})
  map_one' := map_one _
  map_mul' _ _ := map_mul _ _ _

theorem coherent (w : loops) (s : Alphabet) (i : ℕ) (h : i ∈ s) :
    exponentSum i (w.val s) = wind i w := by
  obtain ⟨_, ⟨a, rfl⟩⟩ := w
  change exponentSum i (FreeGroup.mk (a.read s)) = exponentSum i (FreeGroup.mk (a.read {i}))
  rw [← exp_filter, a.restrict (Finset.singleton_subset_iff.mpr h)]

def total (w : loops) (i j : ℕ) := scan i j (w.val {i,j})

theorem total_x (w : loops) (i j : ℕ) : (total w i j).x = (wind i w).toAdd := by
  rw [total, scan_x, coherent w _ i (by simp)]

theorem total_y (w : loops) (i j : ℕ) : (total w i j).y = (wind j w).toAdd := by
  rw [total, scan_y, coherent w _ j (by simp)]

def matrix (w : loops) : Table := fun i j => ((total w i j).z : Bit)

def winding (i : ℕ) : Homology →* Multiplicative ℤ := Group.Abelianization.lift (wind i)

def Lift := {x : Homology // ∀ i, (winding i x).toAdd = 1}

def traversal : loops := ⟨ordered.eval, ordered, rfl⟩

instance liftExists : Nonempty Lift := by
  refine ⟨⟨Group.Abelianization.of traversal, fun i => ?_⟩⟩
  change (exponentSum i (FreeGroup.mk (ordered.read {i}))).toAdd = 1
  simp [ordered, exponentSum, FreeGroup.mk_eq_of, delta]

theorem orientation (w : loops) (hw : ∀ i, (wind i w).toAdd = 1) : Tournament (matrix w) := by
  intro i j h
  have t : total w j i = transpose (total w i j) := by
    unfold total
    rw [Finset.pair_comm j i, reverse_scan h]
  have e : (total w j i).z = 1 - (total w i j).z := by
    rw [t]
    change (total w i j).y * (total w i j).x - _ = _
    rw [total_x, total_y, hw, hw, one_mul]
  unfold matrix
  rw [e, Int.cast_sub, Int.cast_one]
  exact (show ∀ a : Bit, a ≠ 1 - a by decide) _

end AEC.Wild

#print axioms AEC.Wild.Scan
#print axioms AEC.Wild.scanGroup
#print axioms AEC.Wild.transpose
#print axioms AEC.Wild.delta
#print axioms AEC.Wild.scan
#print axioms AEC.Wild.reverse_scan
#print axioms AEC.Wild.exponentSum
#print axioms AEC.Wild.first
#print axioms AEC.Wild.second
#print axioms AEC.Wild.scan_x
#print axioms AEC.Wild.scan_y
#print axioms AEC.Wild.exp_filter
#print axioms AEC.Wild.wind
#print axioms AEC.Wild.coherent
#print axioms AEC.Wild.total
#print axioms AEC.Wild.total_x
#print axioms AEC.Wild.total_y
#print axioms AEC.Wild.matrix
#print axioms AEC.Wild.winding
#print axioms AEC.Wild.Lift
#print axioms AEC.Wild.traversal
#print axioms AEC.Wild.liftExists
#print axioms AEC.Wild.orientation
