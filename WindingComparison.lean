import GeometricSection

/-! Comparing the two split extensions, with the reading hypothesis confined
to the statements that use it. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring
open Wild Singular Extension Information

def visible : (Integral ⧸ winds.ker) ≃+ (H ⧸ sigma.ker) :=
  (QuotientAddGroup.quotientKerEquivOfSurjective winds winds_onto).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective sigma onto).symm

theorem visible_spec (x : Integral) (y : H) :
    visible x = (y : H ⧸ sigma.ker) ↔ winds x = sigma y := by
  exact (QuotientAddGroup.quotientKerEquivOfSurjective sigma onto).symm_apply_eq

/-- Coordinates induced by a choice of additive section. -/
def decompose {E : Type} [AddCommGroup E] (p : E →+ Base) (s : Splitting p) :
    E ≃+ Base × p.ker where
  toFun x := (p x, ⟨x - s.val (p x), by rw [AddMonoidHom.mem_ker,map_sub,s.property,sub_self]⟩)
  invFun y := y.2.val + s.val y.1
  left_inv x := sub_add_cancel _ _
  right_inv y := by
    have h : p (y.2.val + s.val y.1) = y.1 := by
      rw [map_add,show p y.2.val = 0 from y.2.property,s.property,zero_add]
    exact Prod.ext h (Subtype.ext (show y.2.val + s.val y.1 - s.val (p _) = y.2.val by
      rw [h,add_sub_cancel_right]))
  map_add' x y := by
    refine Prod.ext (map_add p x y) (Subtype.ext ?_)
    change x + y - s.val (p (x + y)) = (x - s.val (p x)) + (y - s.val (p y))
    rw [map_add,map_add]
    abel

/-- The two groups admit maps over the identity of the winding sequences.
These maps through the base discard the respective kernels. -/
theorem maps_over_base :
    ∃ (f : Integral →+ H) (g : H →+ Integral),
      (∀ x, sigma (f x) = winds x) ∧ (∀ y, winds (g y) = sigma y) ∧
      (∀ x, f (g (f x)) = f x) ∧ (∀ y, g (f (g y)) = g y) := by
  obtain ⟨s⟩ := geometric_section
  obtain ⟨t⟩ := Wild.additive_section
  exact ⟨t.val.comp winds,s.val.comp sigma,fun x => t.property _,fun y => s.property _,
    fun x => by simp only [AddMonoidHom.comp_apply,t.property,s.property],
    fun y => by simp only [AddMonoidHom.comp_apply,s.property,t.property]⟩

/-- For a purely additive comparison over the base, identifying the kernels
is both necessary and sufficient. Equivariance is a separate condition. -/
theorem comparison_iff :
    (∃ e : Integral ≃+ H, ∀ x, sigma (e x) = winds x) ↔ Nonempty (winds.ker ≃+ sigma.ker) := by
  constructor
  · rintro ⟨e,h⟩
    exact ⟨{
      toFun := fun x => ⟨e x.val,(h x.val).trans x.property⟩
      invFun := fun y => ⟨e.symm y.val,by
        rw [AddMonoidHom.mem_ker,← h,e.apply_symm_apply]; exact y.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
      map_add' := fun x y => Subtype.ext (map_add e x.val y.val) }⟩
  · rintro ⟨k⟩
    obtain ⟨s⟩ := geometric_section
    obtain ⟨t⟩ := Wild.additive_section
    let d := decompose sigma t
    let f := (decompose winds s).trans ((AddEquiv.refl Base).prodCongr k)
    exact ⟨f.trans d.symm,fun x => congrArg Prod.fst (d.apply_symm_apply (f x))⟩

def Fiber := {x : Integral // winds x = ones}

instance fiber_exists : Nonempty Fiber := by
  obtain ⟨x,h⟩ := winds_onto ones
  exact ⟨⟨x,h⟩⟩

instance fiber_action : MulAction Perm Fiber where
  smul g x := ⟨g • x.val,funext fun i =>
    (natural_winds g x.val i).trans (congrFun x.property (g.symm i))⟩
  one_smul x := Subtype.ext (one_smul Perm x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

def permOnH (g : Perm) : Integral →+ Integral :=
  hurewicz.toAddMonoidHom.comp ((act g).comp hurewicz.symm.toAddMonoidHom)

instance section_action : MulAction Perm (Splitting winds) where
  smul g s := ⟨(permOnH g).comp (s.val.comp (pull g)), by
    intro b
    funext i
    exact (natural_winds g (s.val (pull g b)) i).trans
      ((congrFun (s.property (pull g b)) (g.symm i)).trans (congrArg b (g.apply_symm_apply i)))⟩
  one_smul s := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro b
    exact one_smul Perm (s.val b)
  mul_smul g h s := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro b
    exact mul_smul g h (s.val (pull (g*h) b))

def evalOnes (s : Splitting winds) : Fiber := ⟨s.val ones,s.property _⟩

/-- An integral section always fits at continuum with external permutations. -/
theorem section_upper : Fits Perm (Splitting winds) Cardinal.continuum := by
  obtain ⟨s⟩ := geometric_section
  exact ⟨Perm,inferInstance,inferInstance,perm_bound,fun g => g • s,fun g h => mul_smul g h s⟩

namespace Reading
variable (R : Reading)

/-- The only calibration required is for singleton bouquets. -/
def Calibrated : Prop :=
  ∀ (i : ℕ) (p : PiOne), exponentSum i (R.read {i} (retract {i} p)) = integer i p

theorem preserves (hc : R.Calibrated) (x : Integral) :
    sigma (R.compare x) = winds x := by
  obtain ⟨p,rfl⟩ := trace_surjective x
  funext i
  rw [trace,R.compare_cycle,← hurewicz_loop]
  change _ = (Group.Abelianization.lift (integer i) (hurewicz.symm (hurewicz _)).toMul).toAdd
  rw [hurewicz.symm_apply_apply]
  exact congrArg Multiplicative.toAdd (hc i (Path.Homotopic.Quotient.mk p))

theorem visible_agreement (hc : R.Calibrated) (x : Integral) :
    visible x = (R.compare x : H ⧸ sigma.ker) :=
  (visible_spec _ _).mpr (R.preserves hc x).symm

def fiberEquiv (hc : R.Calibrated) : Fiber ≃ Lift where
  toFun x := ⟨(R.compare x.val).toMul,fun i => congrFun ((R.preserves hc x.val).trans x.property) i⟩
  invFun y := ⟨R.compare.symm (Additive.ofMul y.val),by
    rw [← R.preserves hc,R.compare.apply_symm_apply,value]⟩
  left_inv x := Subtype.ext (R.compare.symm_apply_apply _)
  right_inv y := Subtype.ext (congrArg Additive.toMul (R.compare.apply_symm_apply _))

theorem fiber_cost (hc : R.Calibrated) (κ : Cardinal.{0}) :
    Fits Perm Fiber κ ↔ Cardinal.continuum ≤ κ :=
  presentation (R.fiberEquiv hc) (fun g x => Subtype.ext
    (congrArg Additive.toMul (R.equivariant g x.val))) κ

theorem section_cost (hc : R.Calibrated) (κ : Cardinal.{0}) :
    Fits Perm (Splitting winds) κ ↔ Cardinal.continuum ≤ κ := by
  constructor
  · intro h
    exact (R.fiber_cost hc κ).mp (project Perm _ evalOnes (fun _ _ => rfl) h)
  · rintro h
    obtain ⟨M,actM,ne,le,d⟩ := section_upper
    exact ⟨M,actM,ne,le.trans h,d⟩

end Reading
end AEC.Earring

#print axioms AEC.Earring.visible
#print axioms AEC.Earring.visible_spec
#print axioms AEC.Earring.decompose
#print axioms AEC.Earring.maps_over_base
#print axioms AEC.Earring.comparison_iff
#print axioms AEC.Earring.Fiber
#print axioms AEC.Earring.fiber_exists
#print axioms AEC.Earring.fiber_action
#print axioms AEC.Earring.permOnH
#print axioms AEC.Earring.section_action
#print axioms AEC.Earring.evalOnes
#print axioms AEC.Earring.section_upper
#print axioms AEC.Earring.Reading.Calibrated
#print axioms AEC.Earring.Reading.preserves
#print axioms AEC.Earring.Reading.visible_agreement
#print axioms AEC.Earring.Reading.fiberEquiv
#print axioms AEC.Earring.Reading.fiber_cost
#print axioms AEC.Earring.Reading.section_cost
