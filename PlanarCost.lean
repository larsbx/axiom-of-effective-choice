import PlanarHomology

/-! Equivariant transport of all-ones lifts and homomorphic sections.
The action on a section reindexes the winding input as well as the output. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Planar
open Wild Extension Information Cardinal MulAction Singular.Simplex

def OnesFiber := {x : Hom // winding x = ones}

instance onFiber : MulAction Perm OnesFiber where
  smul g x := ⟨g • x.val,funext fun i =>
    (natural_winding g x.val i).trans (congrFun x.property (g.symm i))⟩
  one_smul x := Subtype.ext (one_smul Perm x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

instance onSections : MulAction Perm (Splitting winding) where
  smul g s := ⟨(induced (renameMap g)).hom.comp (s.val.comp (pull g)),by
    intro b
    funext i
    exact (natural_winding g (s.val (pull g b)) i).trans
      ((congrFun (s.property (pull g b)) (g.symm i)).trans (congrArg b (g.apply_symm_apply i)))⟩
  one_smul s := Subtype.ext (AddMonoidHom.ext fun b => one_smul Perm (s.val b))
  mul_smul g h s :=
    Subtype.ext (AddMonoidHom.ext fun b => mul_smul g h (s.val (pull (g*h) b)))

def fiberEquiv : MathlibH1.OnesFiber ≃ OnesFiber where
  toFun x := ⟨transport x.val,(winding_transport _).trans x.property⟩
  invFun y := ⟨transport.symm y.val,(winding_back _).symm.trans y.property⟩
  left_inv x := Subtype.ext (transport.symm_apply_apply x.val)
  right_inv y := Subtype.ext (transport.apply_symm_apply y.val)

def sectionEquiv : Splitting MathlibH1.winding ≃ Splitting winding where
  toFun s := ⟨transport.toAddMonoidHom.comp s.val,fun b =>
    (winding_transport _).trans (s.property b)⟩
  invFun t := ⟨transport.symm.toAddMonoidHom.comp t.val,fun b =>
    (winding_back _).symm.trans (t.property b)⟩
  left_inv s := Subtype.ext (AddMonoidHom.ext fun b => transport.symm_apply_apply (s.val b))
  right_inv t := Subtype.ext (AddMonoidHom.ext fun b => transport.apply_symm_apply (t.val b))

theorem fiber_smul (g : Perm) (x : MathlibH1.OnesFiber) :
    fiberEquiv (g • x) = g • fiberEquiv x := Subtype.ext (transport_smul g x.val)

theorem section_smul (g : Perm) (s : Splitting MathlibH1.winding) :
    sectionEquiv (g • s) = g • sectionEquiv s :=
  Subtype.ext (AddMonoidHom.ext fun b => transport_smul g (s.val (pull g b)))

theorem split : Nonempty (Splitting winding) := MathlibH1.split.map sectionEquiv

theorem onto_winding : Function.Surjective winding := by
  obtain ⟨s⟩ := split
  exact fun b => ⟨s.val b,s.property b⟩

theorem lifts (κ : Cardinal.{0}) : Fits Perm OnesFiber κ ↔ 𝔠 ≤ κ := by
  rw [← MathlibH1.lifts]
  exact ⟨project Perm _ fiberEquiv.symm (fun g x => Subtype.ext (back_smul g x.val)),
    project Perm _ fiberEquiv fiber_smul⟩

theorem sections (κ : Cardinal.{0}) : Fits Perm (Splitting winding) κ ↔ 𝔠 ≤ κ := by
  rw [← MathlibH1.sections]
  exact ⟨project Perm _ sectionEquiv.symm (fun g s => Subtype.ext (AddMonoidHom.ext
      fun b => back_smul g (s.val (pull g b)))),
    project Perm _ sectionEquiv section_smul⟩

theorem lift_orbit_size (x : OnesFiber) : #(orbit Perm x) = 𝔠 := full_orbit lifts x

theorem section_orbit_size (s : Splitting winding) : #(orbit Perm s) = 𝔠 :=
  full_orbit sections s

theorem no_fixed :
    ¬ Internal Perm OnesFiber ∧ ¬ Internal Perm (Splitting winding) :=
  ⟨fun h => aleph0_lt_continuum.not_ge ((lifts _).mp (finite_countable _ _ (internal_finite _ _ h))),
   fun h => aleph0_lt_continuum.not_ge ((sections _).mp (finite_countable _ _ (internal_finite _ _ h)))⟩

theorem kernel_bound_below : 𝔠 ≤ #winding.ker :=
  Wild.kernel_bound.trans_eq (mk_congr windingKernel.toEquiv.symm)

theorem minimum_costs :
    let _ : Nonempty OnesFiber := ⟨⟨_,(onto_winding ones).choose_spec⟩⟩
    let _ := split
    minimum Perm OnesFiber = 𝔠 ∧ minimum Perm (Splitting winding) = 𝔠 := by
  intro _ _
  obtain ⟨x,hx⟩ := attained Perm OnesFiber
  obtain ⟨s,hs⟩ := attained Perm (Splitting winding)
  exact ⟨hx.symm.trans (lift_orbit_size x),hs.symm.trans (section_orbit_size s)⟩

end AEC.Earring.Planar

#print axioms AEC.Earring.Planar.OnesFiber
#print axioms AEC.Earring.Planar.onFiber
#print axioms AEC.Earring.Planar.onSections
#print axioms AEC.Earring.Planar.fiberEquiv
#print axioms AEC.Earring.Planar.sectionEquiv
#print axioms AEC.Earring.Planar.fiber_smul
#print axioms AEC.Earring.Planar.section_smul
#print axioms AEC.Earring.Planar.split
#print axioms AEC.Earring.Planar.onto_winding
#print axioms AEC.Earring.Planar.lifts
#print axioms AEC.Earring.Planar.sections
#print axioms AEC.Earring.Planar.lift_orbit_size
#print axioms AEC.Earring.Planar.section_orbit_size
#print axioms AEC.Earring.Planar.no_fixed
#print axioms AEC.Earring.Planar.kernel_bound_below
#print axioms AEC.Earring.Planar.minimum_costs
