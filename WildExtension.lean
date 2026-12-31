import WildHomology
import ExtensionSplitting

/-! Winding as a homomorphism. Algebraic and permutation symmetries
on the very same space of homomorphic sections. -/
set_option warningAsError true
namespace AEC.Wild
open Cardinal MulAction Information Extension
abbrev Base := ℕ → ℤ
abbrev H := Additive Homology

def sigma : H →+ Base where
  toFun x i := (winding i x.toMul).toAdd
  map_zero' := by funext i; exact congrArg Multiplicative.toAdd (map_one (winding i))
  map_add' x y := by
    funext i
    exact congrArg Multiplicative.toAdd (map_mul (winding i) x.toMul y.toMul)

def ones : Base := fun _ => 1

def block (b : Base) (p : ℕ × Bool) : Letters :=
  List.replicate (b p.1).natAbs (p.1, decide (0 ≤ b p.1))

theorem block_filter (b : Base) (s : Alphabet) (l : Letters) :
    (l.flatMap (block b)).filter (keep s) = (l.filter (keep s)).flatMap (block b) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.filter_append, ih]
    by_cases h : keep s a = true
    · rw [List.filter_cons_of_pos h, List.flatMap_cons]
      simp [block, List.filter_replicate, keep] at h ⊢
      simp [h]
    · rw [List.filter_cons_of_neg h]
      simp [keep] at h
      simp [block, keep, h]

def follow (b : Base) : Word where
  read s := (ordered.read s).flatMap (block b)
  restrict h := by rw [block_filter, ordered.restrict h]

/-- A set-theoretic right inverse, with no additivity requirement. -/
def realize (b : Base) : H :=
  Additive.ofMul (Group.Abelianization.of (⟨(follow b).eval, follow b, rfl⟩ : loops))

theorem realize_spec (b : Base) : sigma (realize b) = b := by
  funext i
  change (exponentSum i (FreeGroup.mk ((follow b).read {i}))).toAdd = b i
  by_cases h : 0 ≤ b i
  · simp [follow, ordered, block, exponentSum, FreeGroup.lift_mk, delta, h,
      Int.natAbs_of_nonneg h]
  · simp [follow, ordered, block, exponentSum, FreeGroup.lift_mk, delta, h]
    rw [abs_of_neg (lt_of_not_ge h)]
    omega

theorem onto : Function.Surjective sigma := fun b => ⟨realize b, realize_spec b⟩

theorem value (x : Lift) : sigma (Additive.ofMul x.val) = ones := funext x.property

/-- Subtract one lift to turn distinct winding lifts into kernel elements. -/
theorem kernel_bound : 𝔠 ≤ #sigma.ker := by
  obtain ⟨x⟩ := (inferInstance : Nonempty Lift)
  let f (y : orbit Perm x) : sigma.ker :=
    ⟨Additive.ofMul y.val.val - Additive.ofMul x.val, by
      rw [AddMonoidHom.mem_ker, map_sub, value, value, sub_self]⟩
  have hi : Function.Injective f := by
    intro y z h
    exact Subtype.ext (Subtype.ext (Additive.ofMul.injective
      (sub_left_inj.mp (congrArg Subtype.val h))))
  rw [← orbit_size x]
  exact mk_le_of_injective hi

theorem shear_bound : 𝔠 ≤ #(Base →+ sigma.ker) := by
  let f (a : sigma.ker) := (zmultiplesHom sigma.ker a).comp (Pi.evalAddMonoidHom (fun _ : ℕ => ℤ) 0)
  have hi : Function.Injective f := by
    intro a b e
    have h := DFunLike.congr_fun e ones
    change (1 : ℤ) • a = (1 : ℤ) • b at h
    simpa using h
  exact kernel_bound.trans (mk_le_of_injective hi)

theorem algebraic_lower {κ} (h : Fits (Shears sigma) (Splitting sigma) κ) : 𝔠 ≤ κ := by
  obtain ⟨s, _⟩ := (fits_iff _ _ _).mp h
  have : Nonempty (Splitting sigma) := ⟨s⟩
  rw [threshold, Extension.exact_cost] at h
  exact shear_bound.trans h

def pull (g : Perm) : Base →+ Base where
  toFun x i := x (g i)
  map_zero' := rfl
  map_add' _ _ := rfl

def push (g : Perm) : H →+ H :=
  MonoidHom.toAdditive (Group.Abelianization.map (relabel g))

instance sectionAction : MulAction Perm (Splitting sigma) where
  smul g s := ⟨(push g).comp (s.val.comp (pull g)), by
    intro b
    funext i
    change (winding i (g • (s.val (pull g b)).toMul)).toAdd = _
    rw [natural_winding]
    exact (congrFun (s.property (pull g b)) (g.symm i)).trans
      (congrArg b (g.apply_symm_apply i))⟩
  one_smul s := by
    apply Subtype.ext
    ext b
    exact congrArg Additive.ofMul (one_smul Perm (s.val b).toMul)
  mul_smul g h s := by
    apply Subtype.ext
    ext b
    exact congrArg Additive.ofMul (mul_smul g h (s.val (pull (g*h) b)).toMul)

def atOnes (s : Splitting sigma) : Lift :=
  ⟨(s.val ones).toMul, fun i => congrFun (s.property ones) i⟩

theorem geometric_lower {κ} (h : Fits Perm (Splitting sigma) κ) : 𝔠 ≤ κ :=
  transfer atOnes (fun _ _ => rfl) h

/-- Attainment for sections uses the explicit splitting hypothesis only here. -/
theorem geometric_exact (s₀ : Splitting sigma) :
    let _ : Nonempty (Splitting sigma) := ⟨s₀⟩
    minimum Perm (Splitting sigma) = 𝔠 := by
  intro
  obtain ⟨s, hs⟩ := attained Perm (Splitting sigma)
  apply le_antisymm
  · rw [← hs]
    exact (mk_range_le (f := fun g : Perm => g • s)).trans perm_bound
  · exact geometric_lower ((threshold _ _ _).mpr le_rfl)

/-- A supplied permutation of the standard traversal suffices. -/
theorem enumeration (x : Lift) : Decodes Perm Lift Perm :=
  ⟨fun g => g • x, fun g h => mul_smul g h x⟩

end AEC.Wild

#print axioms AEC.Wild.Base
#print axioms AEC.Wild.H
#print axioms AEC.Wild.sigma
#print axioms AEC.Wild.ones
#print axioms AEC.Wild.block
#print axioms AEC.Wild.block_filter
#print axioms AEC.Wild.follow
#print axioms AEC.Wild.realize
#print axioms AEC.Wild.realize_spec
#print axioms AEC.Wild.onto
#print axioms AEC.Wild.value
#print axioms AEC.Wild.kernel_bound
#print axioms AEC.Wild.shear_bound
#print axioms AEC.Wild.algebraic_lower
#print axioms AEC.Wild.pull
#print axioms AEC.Wild.push
#print axioms AEC.Wild.sectionAction
#print axioms AEC.Wild.atOnes
#print axioms AEC.Wild.geometric_lower
#print axioms AEC.Wild.geometric_exact
#print axioms AEC.Wild.enumeration
