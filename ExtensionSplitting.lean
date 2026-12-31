import CardinalInformation
import Mathlib.Data.ZMod.Basic

/-! Splittings of a homomorphism of abelian groups with its canonical kernel. -/
set_option warningAsError true
namespace AEC.Extension
open Information Cardinal MulAction
universe u
variable {B E : Type u} [AddCommGroup B] [AddCommGroup E] (p : E →+ B)

def Splitting := {s : B →+ E // ∀ b, p (s b) = b}
abbrev Shears := Multiplicative (B →+ p.ker)

@[local simp] theorem kernel_zero (x : p.ker) : p x.val = 0 := x.property

/-- Genuine diagram automorphisms fixing both ends. -/
def shear (h : B →+ p.ker) : E ≃+ E where
  toFun x := x + (h (p x)).val
  invFun x := x - (h (p x)).val
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp [add_add_add_comm]

theorem over (h : B →+ p.ker) (x : E) : p (shear p h x) = p x := by
  change p (x + (h (p x)).val) = p x
  simp

theorem under (h : B →+ p.ker) (x : p.ker) : shear p h x = x.val := by
  change x.val + (h (p x.val)).val = x.val
  simp

instance shearAction : MulAction (Shears p) (Splitting p) where
  smul h s := ⟨(shear p h.toAdd).toAddMonoidHom.comp s.val, fun b =>
    (over p _ (s.val b)).trans (s.property b)⟩
  one_smul s := by
    apply Subtype.ext
    ext b
    change s.val b + ((0 : B →+ p.ker) _).val = _
    simp
  mul_smul g h s := by
    apply Subtype.ext
    ext b
    change shear p (g.toAdd + h.toAdd) (s.val b) =
      shear p g.toAdd (shear p h.toAdd (s.val b))
    simp [shear]
    ac_rfl

theorem translate (s : Splitting p) (h : B →+ p.ker) (b : B) :
    (Multiplicative.ofAdd h • s).val b = s.val b + (h b).val := by
  change s.val b + (h (p (s.val b))).val = _
  rw [s.property]

def difference (s t : Splitting p) : B →+ p.ker :=
  (t.val - s.val).codRestrict p.ker (fun b => by
    rw [AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, map_sub, s.property, t.property, sub_self])

def coordinates (s : Splitting p) : (B →+ p.ker) ≃ Splitting p where
  toFun h := Multiplicative.ofAdd h • s
  invFun := difference p s
  left_inv h := by
    ext b
    change (Multiplicative.ofAdd h • s).val b - s.val b = _
    rw [translate, add_sub_cancel_left]
  right_inv t := by
    apply Subtype.ext
    ext b
    rw [translate]
    change s.val b + (t.val b - s.val b) = _
    exact add_sub_cancel _ _

instance shearTransitive : IsPretransitive (Shears p) (Splitting p) where
  exists_smul_eq s t := ⟨Multiplicative.ofAdd (difference p s t), (coordinates p s).right_inv t⟩

theorem exact_cost [Nonempty (Splitting p)] :
    minimum (Shears p) (Splitting p) = #(B →+ p.ker) := by
  obtain ⟨s⟩ := ‹Nonempty (Splitting p)›
  exact (transitive _ _).trans (mk_congr (coordinates p s)).symm

/-- Every automorphism fixing the kernel pointwise and the quotient
pointwise is one of these shears, as soon as a section exists. -/
theorem all_shears (s : Splitting p) (e : E ≃+ E) (he : ∀ x, p (e x) = p x)
    (hk : ∀ x : p.ker, e x.val = x.val) : ∃! h : B →+ p.ker, shear p h = e := by
  let t : Splitting p := ⟨e.toAddMonoidHom.comp s.val, fun b =>
    (he _).trans (s.property b)⟩
  refine ⟨difference p s t, ?_, ?_⟩
  · ext x
    have k := hk ⟨x - s.val (p x), by rw [AddMonoidHom.mem_ker, map_sub, s.property, sub_self]⟩
    change e (x - s.val (p x)) = x - s.val (p x) at k
    rw [map_sub] at k
    change x + (e (s.val (p x)) - s.val (p x)) = e x
    rw [← add_sub_assoc, add_comm x, add_sub_assoc, ← k, add_comm, sub_add_cancel]
  · intro h hh
    apply (coordinates p s).injective
    rw [show coordinates p s (difference p s t) = t from (coordinates p s).right_inv t]
    apply Subtype.ext
    ext b
    change shear p h (s.val b) = e (s.val b)
    rw [hh]

theorem invariant_iff [Nonempty (Splitting p)] :
    Internal (Shears p) (Splitting p) ↔ Subsingleton (B →+ p.ker) := by
  rw [internal_iff, threshold, exact_cost, le_one_iff_subsingleton]

theorem finite_bits [Nonempty (Splitting p)] [Finite (B →+ p.ker)] (b : ℕ) :
    Fits (Shears p) (Splitting p) (↑(2^b : ℕ)) ↔ Nat.clog 2 (Nat.card (B →+ p.ker)) ≤ b := by
  rw [threshold, exact_cost, ← Nat.cast_card, Nat.cast_le,
    Nat.clog_le_iff_le_pow (by decide : 1 < 2)]

/-- The same threshold for any larger action containing the shears. -/
theorem containing (G : Type*) [Group G] [MulAction G (Splitting p)]
    [Nonempty (Splitting p)]
    (h : ∀ t : Shears p, ∃ g : G, ∀ s : Splitting p, g • s = t • s) :
    minimum G (Splitting p) = #(B →+ p.ker) := by
  have : IsPretransitive G (Splitting p) := by
    constructor
    intro s u
    obtain ⟨t, ht⟩ := exists_smul_eq (Shears p) s u
    obtain ⟨g, hg⟩ := h t
    exact ⟨g, (hg s).trans ht⟩
  rw [transitive, ← exact_cost, transitive]

def plane : ℤ × ℤ →+ ℤ := AddMonoidHom.snd _ _
instance planeSplit : Nonempty (Splitting plane) := ⟨⟨AddMonoidHom.inr _ _, fun _ => rfl⟩⟩
def axis : ℤ ≃ plane.ker where
  toFun n := ⟨(n,0), rfl⟩
  invFun x := x.val.1
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext rfl (show x.val.2 = 0 from x.property).symm)

theorem plane_cost : minimum (Shears plane) (Splitting plane) = ℵ₀ := by
  rw [exact_cost, ← mk_congr (zmultiplesHom plane.ker), ← mk_congr axis, mk_int]

def modTwo : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

def double : ZMod 2 →+ ZMod 4 where
  toFun x := 2 * (x.val : ZMod 4)
  map_zero' := rfl
  map_add' := by decide

theorem double_injective : Function.Injective double := by
  unfold Function.Injective
  decide

theorem cyclic_exact : double.range = modTwo.ker := by
  ext x
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
  exact (show ∀ y, (∃ a, double a = y) ↔ modTwo y = 0 by decide) x


theorem modTwo_onto : Function.Surjective modTwo := by
  unfold Function.Surjective
  decide

instance nonsplit : IsEmpty (Splitting modTwo) := by
  constructor
  intro s
  have bad : ∀ z : ZMod 4, modTwo z = 1 → z + z ≠ 0 := by decide
  apply bad _ (s.property 1)
  rw [← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]

theorem no_mark (κ : Cardinal.{0}) : ¬ Fits (Shears modTwo) (Splitting modTwo) κ :=
  (absolute_iff _ _).mpr nonsplit κ

end AEC.Extension

#print axioms AEC.Extension.Splitting
#print axioms AEC.Extension.Shears
#print axioms AEC.Extension.kernel_zero
#print axioms AEC.Extension.shear
#print axioms AEC.Extension.over
#print axioms AEC.Extension.under
#print axioms AEC.Extension.shearAction
#print axioms AEC.Extension.translate
#print axioms AEC.Extension.difference
#print axioms AEC.Extension.coordinates
#print axioms AEC.Extension.shearTransitive
#print axioms AEC.Extension.exact_cost
#print axioms AEC.Extension.all_shears
#print axioms AEC.Extension.invariant_iff
#print axioms AEC.Extension.finite_bits
#print axioms AEC.Extension.containing
#print axioms AEC.Extension.plane
#print axioms AEC.Extension.planeSplit
#print axioms AEC.Extension.axis
#print axioms AEC.Extension.plane_cost
#print axioms AEC.Extension.modTwo
#print axioms AEC.Extension.double
#print axioms AEC.Extension.double_injective
#print axioms AEC.Extension.cyclic_exact
#print axioms AEC.Extension.modTwo_onto
#print axioms AEC.Extension.nonsplit
#print axioms AEC.Extension.no_mark
