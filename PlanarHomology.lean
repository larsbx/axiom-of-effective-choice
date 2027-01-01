import PlanarActions
import CategoricalCost

/-! The change of space is induced by the homeomorphism in Mathlib's
singular homology functor. Planar winding is defined using circle collapses. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Planar
open CategoryTheory AlgebraicTopology Wild Singular.Simplex

abbrev Hom := ↥(catH Plane)

def transport : MathlibH1.GroupH ≃+ Hom :=
  (((singularHomologyFunctor AddCommGrpCat.{0} 1).obj coeff).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of Space) (Y := TopCat.of Plane) homeo)).addCommGroupIsoToAddEquiv

theorem transport_apply (x : MathlibH1.GroupH) : transport x = induced forward x := rfl

theorem transport_back (x : Hom) : transport.symm x = induced backward x := rfl

theorem induced_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X,Y)) (g : C(Y,Z)) (x : catH X) :
    induced (g.comp f) x = induced g (induced f x) :=
  ConcreteCategory.congr_hom (((singularHomologyFunctor AddCommGrpCat.{0} 1).obj coeff).map_comp
    (TopCat.ofHom f) (TopCat.ofHom g)) x

theorem reindex (g : Perm) (x : MathlibH1.GroupH) :
    induced (renameMap g) (transport x) = transport (g • x) := by
  have e : (renameMap g).comp forward = forward.comp (permute g) :=
    ContinuousMap.ext (conjugate g)
  rw [transport_apply,← induced_comp,e,induced_comp]
  rfl

instance onHomology : MulAction Perm Hom where
  smul g c := induced (renameMap g) c
  one_smul c := by
    obtain ⟨x,rfl⟩ := transport.surjective c
    exact (reindex 1 x).trans (congrArg transport (one_smul Perm x))
  mul_smul g h c := by
    obtain ⟨x,rfl⟩ := transport.surjective c
    change induced (renameMap (g*h)) (transport x) =
      induced (renameMap g) (induced (renameMap h) (transport x))
    rw [reindex,reindex,reindex,mul_smul]

theorem transport_smul (g : Perm) (x : MathlibH1.GroupH) :
    transport (g • x) = g • transport x := (reindex g x).symm

theorem back_smul (g : Perm) (x : Hom) :
    transport.symm (g • x) = g • transport.symm x := by
  apply transport.injective
  rw [transport_smul,transport.apply_symm_apply,transport.apply_symm_apply]

def winding : Hom →+ Base where
  toFun x i := MathlibH1.degree (induced (collapse i) x)
  map_zero' := by funext i; rw [map_zero,map_zero]; rfl
  map_add' x y := by funext i; rw [map_add,map_add]; rfl

theorem winding_back (x : Hom) : winding x = MathlibH1.winding (transport.symm x) := by
  funext i
  rw [MathlibH1.coordinate,transport_back,← induced_comp]
  rfl

theorem winding_transport (x : MathlibH1.GroupH) :
    winding (transport x) = MathlibH1.winding x := by
  rw [winding_back,transport.symm_apply_apply]

theorem natural_winding (g : Perm) (x : Hom) (i : ℕ) :
    winding (g • x) i = winding x (g.symm i) := by
  rw [winding_back,back_smul,MathlibH1.natural_winding,winding_back]

def bridge : Integral ≃+ Hom := MathlibH1.bridge.trans transport

def words : Hom ≃+ H := transport.symm.trans MathlibH1.words

theorem original (x : Integral) :
    words (bridge x) = integralEquiv x ∧ winding (bridge x) = winds x := by
  simp only [bridge,words,AddEquiv.trans_apply,transport.symm_apply_apply,
    MathlibH1.words_bridge,winding_transport,MathlibH1.winding_bridge,and_self]

theorem words_spec (x : Hom) :
    sigma (words x) = winding x ∧
    ∀ g : Perm, words (induced (renameMap g) x) = push g (words x) := by
  refine ⟨(MathlibH1.words_spec (transport.symm x)).1.trans (winding_back x).symm,?_⟩
  intro g
  change MathlibH1.words (transport.symm (g • x)) = _
  rw [back_smul]
  exact (MathlibH1.words_spec _).2 g

def windingKernel : winding.ker ≃+ sigma.ker where
  toFun x := ⟨words x.val,(words_spec x.val).1.trans x.property⟩
  invFun y := ⟨words.symm y.val,by
    rw [AddMonoidHom.mem_ker,← (words_spec _).1,words.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext (words.symm_apply_apply x.val)
  right_inv y := Subtype.ext (words.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add words x.val y.val)

/-- The image of each based loop is represented by its actual planar edge. -/
theorem loop_class (p : Loop) :
    bridge (trace p) = categorical Plane (Singular.cycle (forward origin) (p.map forward.continuous)) :=
  map_loop forward origin p

theorem loop_generator (p : Loop) :
    incl Plane (bridge (trace p)) = proj Plane (gen (arrow (p.map forward.continuous))) := by
  rw [loop_class,loop_simplex]

theorem turn_path (i : ℕ) (t : unitInterval) :
    forward (turn i t) = rim i (AddCircle.zsmulLoop 1 0 1 t) := homeo_axis _ _

theorem turn_winding (i j : ℕ) :
    winding (bridge (trace (turn i))) j = if j = i then 1 else 0 := by
  rw [(original _).2,turn_coord]

theorem permuted_turn (g : Perm) (i j : ℕ) :
    winding (induced (renameMap g) (bridge (trace (turn i)))) j =
      if j = g i then 1 else 0 := by
  change winding (g • bridge (trace (turn i))) j = _
  simp only [natural_winding,turn_winding,g.symm_apply_eq]

end AEC.Earring.Planar

#print axioms AEC.Earring.Planar.Hom
#print axioms AEC.Earring.Planar.transport
#print axioms AEC.Earring.Planar.transport_apply
#print axioms AEC.Earring.Planar.transport_back
#print axioms AEC.Earring.Planar.induced_comp
#print axioms AEC.Earring.Planar.reindex
#print axioms AEC.Earring.Planar.onHomology
#print axioms AEC.Earring.Planar.transport_smul
#print axioms AEC.Earring.Planar.back_smul
#print axioms AEC.Earring.Planar.winding
#print axioms AEC.Earring.Planar.winding_back
#print axioms AEC.Earring.Planar.winding_transport
#print axioms AEC.Earring.Planar.natural_winding
#print axioms AEC.Earring.Planar.bridge
#print axioms AEC.Earring.Planar.words
#print axioms AEC.Earring.Planar.original
#print axioms AEC.Earring.Planar.words_spec
#print axioms AEC.Earring.Planar.windingKernel
#print axioms AEC.Earring.Planar.loop_class
#print axioms AEC.Earring.Planar.loop_generator
#print axioms AEC.Earring.Planar.turn_path
#print axioms AEC.Earring.Planar.turn_winding
#print axioms AEC.Earring.Planar.permuted_turn
