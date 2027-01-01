import CategoricalEarring

/-! Reindex both the winding lift and the domain of a section. The
equivalences preserve the entire problems, including every mark budget. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.MathlibH1
open Wild Extension Information Cardinal MulAction Singular.Simplex

def OnesFiber := {x : GroupH // winding x = ones}

instance onFiber : MulAction Perm OnesFiber where
  smul g x := ⟨g • x.val,funext fun i =>
    (natural_winding g x.val i).trans (congrFun x.property (g.symm i))⟩
  one_smul x := Subtype.ext (one_smul Perm x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

instance onSections : MulAction Perm (Splitting winding) where
  smul g s := ⟨(induced (permute g)).hom.comp (s.val.comp (pull g)),by
    intro b
    funext i
    exact (natural_winding g (s.val (pull g b)) i).trans
      ((congrFun (s.property (pull g b)) (g.symm i)).trans (congrArg b (g.apply_symm_apply i)))⟩
  one_smul s := Subtype.ext (AddMonoidHom.ext fun b => one_smul Perm (s.val b))
  mul_smul g h s :=
    Subtype.ext (AddMonoidHom.ext fun b => mul_smul g h (s.val (pull (g*h) b)))

def fiberEquiv : Fiber ≃ OnesFiber where
  toFun x := ⟨bridge x.val,(winding_bridge _).trans x.property⟩
  invFun y := ⟨bridge.symm y.val,y.property⟩
  left_inv x := Subtype.ext (bridge.symm_apply_apply x.val)
  right_inv y := Subtype.ext (bridge.apply_symm_apply y.val)

def sectionEquiv : Splitting winds ≃ Splitting winding where
  toFun s := ⟨bridge.toAddMonoidHom.comp s.val,fun b =>
    (winding_bridge _).trans (s.property b)⟩
  invFun t := ⟨bridge.symm.toAddMonoidHom.comp t.val,t.property⟩
  left_inv s := Subtype.ext (AddMonoidHom.ext fun b => bridge.symm_apply_apply (s.val b))
  right_inv t := Subtype.ext (AddMonoidHom.ext fun b => bridge.apply_symm_apply (t.val b))

theorem split : Nonempty (Splitting winding) := geometric_section.map sectionEquiv

theorem onto_winding : Function.Surjective winding := by
  obtain ⟨s⟩ := split
  exact fun b => ⟨s.val b,s.property b⟩

theorem lifts (κ : Cardinal.{0}) : Fits Perm OnesFiber κ ↔ 𝔠 ≤ κ := by
  rw [← lifts_iff]
  exact ⟨project Perm _ fiberEquiv.symm (fun g x => Subtype.ext (unbridge_smul g x.val)),
    project Perm _ fiberEquiv (fun g x => Subtype.ext (bridge_smul g x.val))⟩

theorem sections (κ : Cardinal.{0}) : Fits Perm (Splitting winding) κ ↔ 𝔠 ≤ κ := by
  rw [← sections_iff]
  exact ⟨project Perm _ sectionEquiv.symm (fun g s => Subtype.ext (AddMonoidHom.ext
      fun b => unbridge_smul g (s.val (pull g b)))),
    project Perm _ sectionEquiv (fun g s => Subtype.ext (AddMonoidHom.ext
      fun b => bridge_smul g (s.val (pull g b))))⟩

theorem lift_orbit_size (x : OnesFiber) : #(orbit Perm x) = 𝔠 := full_orbit lifts x

theorem section_orbit_size (s : Splitting winding) : #(orbit Perm s) = 𝔠 :=
  full_orbit sections s

theorem no_fixed :
    ¬ Internal Perm OnesFiber ∧ ¬ Internal Perm (Splitting winding) :=
  ⟨fun h => aleph0_lt_continuum.not_ge ((lifts _).mp (finite_countable _ _ (internal_finite _ _ h))),
   fun h => aleph0_lt_continuum.not_ge ((sections _).mp (finite_countable _ _ (internal_finite _ _ h)))⟩

theorem kernel_bound_below : 𝔠 ≤ #winding.ker :=
  Wild.kernel_bound.trans_eq (mk_congr windingKernel.toEquiv.symm)

end AEC.Earring.MathlibH1

#print axioms AEC.Earring.MathlibH1.OnesFiber
#print axioms AEC.Earring.MathlibH1.onFiber
#print axioms AEC.Earring.MathlibH1.onSections
#print axioms AEC.Earring.MathlibH1.fiberEquiv
#print axioms AEC.Earring.MathlibH1.sectionEquiv
#print axioms AEC.Earring.MathlibH1.split
#print axioms AEC.Earring.MathlibH1.onto_winding
#print axioms AEC.Earring.MathlibH1.lifts
#print axioms AEC.Earring.MathlibH1.sections
#print axioms AEC.Earring.MathlibH1.lift_orbit_size
#print axioms AEC.Earring.MathlibH1.section_orbit_size
#print axioms AEC.Earring.MathlibH1.no_fixed
#print axioms AEC.Earring.MathlibH1.kernel_bound_below
