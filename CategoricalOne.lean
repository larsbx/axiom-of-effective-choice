import ReducedComparison
import HurewiczOne

/-! Restrict the comparison on reduced chains to the endpoint kernel.
The target and its action on continuous maps are Mathlib's singular homology functor. -/
set_option warningAsError true
noncomputable section
namespace AEC.Singular.Simplex
open CategoryTheory AlgebraicTopology HomologicalComplex

variable (X : Type) [TopologicalSpace X]
abbrev incl : catH X ⟶ Q X := (complex X).homologyι 1

def sendCycles : AddCommGrpCat.of (H1 X) ⟶ Q X :=
  AddCommGrpCat.ofHom ((toQ X).comp (boundary X).ker.subtype)

theorem closed : sendCycles X ≫ (complex X).fromOpcycles 1 0 = 0 := by
  apply AddCommGrpCat.ext
  intro c
  change (complex X).fromOpcycles 1 0 (toQ X c.val) = 0
  rw [endpoint_map,c.property,map_zero]

def liftCycles : AddCommGrpCat.of (H1 X) ⟶ catH X :=
  (Limits.KernelFork.IsLimit.lift' ((complex X).homologyIsKernel 1 0 (by simp)) (sendCycles X) (closed X)).val

theorem lift_spec (c : H1 X) : incl X (liftCycles X c) = toQ X c.val :=
  ConcreteCategory.congr_hom (Limits.KernelFork.IsLimit.lift' ((complex X).homologyIsKernel 1 0 (by simp)) (sendCycles X) (closed X)).property c

theorem incl_injective : Function.Injective (incl X) :=
  (AddCommGrpCat.mono_iff_injective (incl X)).mp (inferInstanceAs (Mono ((complex X).homologyι 1)))

theorem lift_bijective : Function.Bijective (liftCycles X) := by
  constructor
  · intro c d h
    have e := congrArg (incl X) h
    rw [lift_spec,lift_spec] at e
    exact Subtype.ext ((reducedEquiv X).injective e)
  · intro y
    let c := toReduced X (incl X y)
    have hc : toQ X c = incl X y := write_read _
    have hz : boundary X c = 0 := by
      apply vertices_injective X
      rw [← endpoint_map,hc,map_zero]
      exact ConcreteCategory.congr_hom ((complex X).homologyι_comp_fromOpcycles 1 0) y
    refine ⟨⟨c,hz⟩,incl_injective X ?_⟩
    rw [lift_spec]
    exact hc

def categorical : H1 X ≃+ catH X := AddEquiv.ofBijective (liftCycles X).hom (lift_bijective X)

theorem categorical_spec (c : H1 X) : incl X (categorical X c) = toQ X c.val :=
  lift_spec X c

variable {X} {Y : Type} [TopologicalSpace Y]

theorem loop_simplex (o : X) (p : Path o o) :
    incl X (categorical X (cycle o p)) = proj X (gen (arrow p)) :=
  (categorical_spec _ _).trans (write_segment p)

abbrev induced (f : C(X,Y)) : catH X ⟶ catH Y :=
  ((singularHomologyFunctor AddCommGrpCat.{0} 1).obj coeff).map (TopCat.ofHom f)

theorem incl_induced (f : C(X,Y)) (u : catH X) :
    incl Y (induced f u) = opcyclesMap (chainMap f) 1 (incl X u) :=
  ConcreteCategory.congr_hom (homologyι_naturality (chainMap f) 1) u

theorem proj_map (f : C(X,Y)) {x y : X} (p : Path x y) :
    opcyclesMap (chainMap f) 1 (proj X (gen (arrow p))) =
      proj Y (gen (arrow (p.map f.continuous))) := by
  have e := ConcreteCategory.congr_hom (p_opcyclesMap (chainMap f) 1) (gen (arrow p))
  rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,map_gen,arrow_map] at e
  exact e

def mapReduced (f : C(X,Y)) : Reduced X →+ Reduced Y :=
  descend (fun a : Edge X => segment (a.path.map f.continuous)) (by
    rintro x y z p q r ⟨u,h,k⟩
    apply triangle_relation
    refine ⟨f.comp u,fun t => ?_,fun t => ?_⟩
    · rw [ContinuousMap.comp_apply,h,← Path.map_trans]
      rfl
    · exact congrArg f (k t))

theorem map_segment (f : C(X,Y)) {x y : X} (p : Path x y) :
    mapReduced f (segment p) = segment (p.map f.continuous) := by
  change FreeAbelianGroup.lift (fun a : Edge X => segment (a.path.map f.continuous))
    (FreeAbelianGroup.of ⟨x,y,p⟩) = _
  rw [FreeAbelianGroup.lift_apply_of]

theorem map_closed (f : C(X,Y)) (c : H1 X) : boundary Y (mapReduced f c.val) = 0 := by
  let v := FreeAbelianGroup.lift (fun x => FreeAbelianGroup.of (f x))
  have e : (boundary Y).comp (mapReduced f) = v.comp (boundary X) := by
    apply reduced_ext
    intro x y p
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,map_segment,endpoints,endpoints,
      map_sub]
    simp only [v,FreeAbelianGroup.lift_apply_of]
  have h := DFunLike.congr_fun e c.val
  rwa [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,c.property,map_zero] at h

def mapH1 (f : C(X,Y)) : H1 X →+ H1 Y :=
  ((mapReduced f).comp (boundary X).ker.subtype).codRestrict _ (map_closed f)

theorem natural (f : C(X,Y)) (c : H1 X) :
    induced f (categorical X c) = categorical Y (mapH1 f c) := by
  have e : (opcyclesMap (chainMap f) 1).hom.comp (toQ X) = (toQ Y).comp (mapReduced f) := by
    apply reduced_ext
    intro x y p
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,map_segment,write_segment,write_segment]
    exact proj_map f p
  apply incl_injective
  rw [incl_induced,categorical_spec,categorical_spec]
  exact DFunLike.congr_fun e c.val

theorem map_loop (f : C(X,Y)) (o : X) (p : Path o o) :
    induced f (categorical X (cycle o p)) = categorical Y (cycle (f o) (p.map f.continuous)) := by
  rw [natural]
  exact congrArg (categorical Y) (Subtype.ext (map_segment f p))

def categoricalHurewicz (o : X) (join : ∀ x, Path o x) : Ab o ≃+ catH X :=
  (comparison o join).trans (categorical X)

theorem hurewicz_simplex (o : X) (join : ∀ x, Path o x) (p : Path o o) :
    incl X (categoricalHurewicz o join (loopClass o p)) = proj X (gen (arrow p)) :=
  loop_simplex o p

/-- Package the path presentation as a functor, using the explicit
postcomposition on segments above. -/
def pathFunctor : TopCat.{0} ⥤ AddCommGrpCat.{0} where
  obj T := AddCommGrpCat.of (H1 T)
  map f := AddCommGrpCat.ofHom (mapH1 f.hom)
  map_id T := by
    apply AddCommGrpCat.ext
    intro c
    apply (categorical T).injective
    change categorical T (mapH1 (𝟙 T : T ⟶ T).hom c) = categorical T c
    rw [← natural]
    exact ConcreteCategory.congr_hom
      (((singularHomologyFunctor AddCommGrpCat.{0} 1).obj coeff).map_id T) _
  map_comp {T U V} f g := by
    apply AddCommGrpCat.ext
    intro c
    apply (categorical V).injective
    change categorical V (mapH1 (f ≫ g).hom c) =
      categorical V (mapH1 g.hom (mapH1 f.hom c))
    rw [← natural,← natural,← natural]
    exact ConcreteCategory.congr_hom
      (((singularHomologyFunctor AddCommGrpCat.{0} 1).obj coeff).map_comp f g) _

def comparisonIso :
    pathFunctor ≅ (singularHomologyFunctor AddCommGrpCat.{0} 1).obj coeff :=
  NatIso.ofComponents (fun T => (categorical T).toAddCommGrpIso) (by
    intro T U f
    apply AddCommGrpCat.ext
    intro c
    exact (natural f.hom c).symm)

end AEC.Singular.Simplex

#print axioms AEC.Singular.Simplex.incl
#print axioms AEC.Singular.Simplex.sendCycles
#print axioms AEC.Singular.Simplex.closed
#print axioms AEC.Singular.Simplex.liftCycles
#print axioms AEC.Singular.Simplex.lift_spec
#print axioms AEC.Singular.Simplex.incl_injective
#print axioms AEC.Singular.Simplex.lift_bijective
#print axioms AEC.Singular.Simplex.categorical
#print axioms AEC.Singular.Simplex.categorical_spec
#print axioms AEC.Singular.Simplex.loop_simplex
#print axioms AEC.Singular.Simplex.induced
#print axioms AEC.Singular.Simplex.incl_induced
#print axioms AEC.Singular.Simplex.proj_map
#print axioms AEC.Singular.Simplex.mapReduced
#print axioms AEC.Singular.Simplex.map_segment
#print axioms AEC.Singular.Simplex.map_closed
#print axioms AEC.Singular.Simplex.mapH1
#print axioms AEC.Singular.Simplex.natural
#print axioms AEC.Singular.Simplex.map_loop
#print axioms AEC.Singular.Simplex.categoricalHurewicz
#print axioms AEC.Singular.Simplex.hurewicz_simplex
#print axioms AEC.Singular.Simplex.pathFunctor
#print axioms AEC.Singular.Simplex.comparisonIso
