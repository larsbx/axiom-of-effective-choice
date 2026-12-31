import ControlledDiagrams

/-! The actual based loop and integral singular cycle readings are isomorphisms. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring
open Wild Traversal Singular

theorem presented : Presented := presentation.mpr Diagram.separates

theorem readLoop_injective : Function.Injective readLoop := by
  intro p q h
  apply div_eq_one.mp
  apply Diagram.separates
  apply (invisible _).mp
  rw [map_div]
  exact div_eq_one.mpr h

theorem finite_determines (p q : PiOne) :
    p = q ↔ ∀ s, retract s p = retract s q := by
  constructor
  · rintro rfl s; rfl
  intro h
  apply div_eq_one.mp
  apply Diagram.separates (p / q)
  intro s
  rw [map_div]
  exact div_eq_one.mpr (h s)

theorem readLoop_bijective : Function.Bijective readLoop :=
  ⟨readLoop_injective,readLoop_onto⟩

def fundamentalEquiv : PiOne ≃* loops := MulEquiv.ofBijective readLoop readLoop_bijective

theorem fundamental_natural (g : Perm) (p : PiOne) :
    fundamentalEquiv (rename g p) = relabel g (fundamentalEquiv p) :=
  toWords_natural Bouquet.free coverage g p

theorem fundamental_realization (w : Word) :
    fundamentalEquiv (based (path w)) = wordLoop w := read_realization w

theorem realized_eq_iff (v w : Word) :
    based (path v) = based (path w) ↔ wordLoop v = wordLoop w := by
  rw [← read_realization v,← read_realization w,readLoop_injective.eq_iff]

theorem homology_separates : HomologySeparation := separation_implies Diagram.separates

theorem readCycle_injective : Function.Injective readCycle := injective_iff.mpr homology_separates

theorem readCycle_bijective : Function.Bijective readCycle :=
  ⟨readCycle_injective,readCycle_onto⟩

def integralEquiv : Integral ≃+ H := singularEquiv homology_separates

theorem integral_spec (x : Integral) :
    sigma (integralEquiv x) = winds x ∧
    ∀ g : Perm, integralEquiv (g • x) = push g (integralEquiv x) :=
  singularEquiv_spec homology_separates x

theorem integral_loop (p : PiOne) :
    integralEquiv (hurewicz (Additive.ofMul (Group.Abelianization.of p))) =
    Additive.ofMul (Group.Abelianization.of (fundamentalEquiv p)) := readCycle_loop p

theorem winding_kernel_equiv : Nonempty (winds.ker ≃+ sigma.ker) :=
  comparison_iff.mp ⟨integralEquiv,fun x => (integral_spec x).1⟩

end AEC.Earring

#print axioms AEC.Earring.presented
#print axioms AEC.Earring.readLoop_injective
#print axioms AEC.Earring.finite_determines
#print axioms AEC.Earring.readLoop_bijective
#print axioms AEC.Earring.fundamentalEquiv
#print axioms AEC.Earring.fundamental_natural
#print axioms AEC.Earring.fundamental_realization
#print axioms AEC.Earring.realized_eq_iff
#print axioms AEC.Earring.homology_separates
#print axioms AEC.Earring.readCycle_injective
#print axioms AEC.Earring.readCycle_bijective
#print axioms AEC.Earring.integralEquiv
#print axioms AEC.Earring.integral_spec
#print axioms AEC.Earring.integral_loop
#print axioms AEC.Earring.winding_kernel_equiv
