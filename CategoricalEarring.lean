import CategoricalOne
import FullComparison
import GeometricCost

/-! Mathlib's integral singular homology of the product-subspace earring.
Both the circle reindexing and the projections use the functor's own map. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.MathlibH1
open Wild Singular Singular.Simplex

abbrev GroupH := ↥(catH Space)
def bridge : Integral ≃+ GroupH := categorical Space
def words : GroupH ≃+ H := bridge.symm.trans integralEquiv
def fromLoops : Ab origin ≃+ GroupH := categoricalHurewicz origin join

theorem words_bridge (x : Integral) : words (bridge x) = integralEquiv x := by
  rw [words,AddEquiv.trans_apply,bridge.symm_apply_apply]

theorem loop_generator (p : Loop) :
    incl Space (fromLoops (loopClass origin p)) = proj Space (gen (arrow p)) :=
  hurewicz_simplex origin join p

theorem words_loop (p : PiOne) :
    words (fromLoops (Additive.ofMul (Group.Abelianization.of p))) =
    Additive.ofMul (Group.Abelianization.of (fundamentalEquiv p)) :=
  (words_bridge (Earring.hurewicz _)).trans (integral_loop p)

theorem reindex (g : Perm) (x : Integral) :
    induced (permute g) (bridge x) = bridge (g • x) := by
  obtain ⟨p,rfl⟩ := trace_surjective x
  rw [trace,act_cycle]
  exact map_loop (permute g) origin p

instance action : MulAction Perm GroupH where
  smul g c := induced (permute g) c
  one_smul c := by
    obtain ⟨x,rfl⟩ := bridge.surjective c
    exact (reindex 1 x).trans (congrArg bridge (one_smul Perm x))
  mul_smul g h c := by
    obtain ⟨x,rfl⟩ := bridge.surjective c
    change induced (permute (g*h)) (bridge x) =
      induced (permute g) (induced (permute h) (bridge x))
    rw [reindex,reindex,reindex,mul_smul]

theorem bridge_smul (g : Perm) (x : Integral) : bridge (g • x) = g • bridge x :=
  (reindex g x).symm

theorem unbridge_smul (g : Perm) (x : GroupH) :
    bridge.symm (g • x) = g • bridge.symm x := by
  apply bridge.injective
  rw [bridge_smul,bridge.apply_symm_apply,bridge.apply_symm_apply]

def endLoop (p : Based (0 : Circle)) : FundamentalGroup Circle 0 := .of p

theorem end_product (p q : Based (0 : Circle)) :
    endLoop (p*q) = endLoop q * endLoop p := rfl

/-- The based-loop convention in the path model reverses categorical
composition. Integer winding is additive in either order. -/
def circleNumber : Based (0 : Circle) →* Multiplicative ℤ where
  toFun p := AddCircle.windingNumberIso (0 : Circle) (endLoop p)
  map_one' := map_one _
  map_mul' p q := by
    rw [end_product,map_mul,mul_comm]

def circleHurewicz : Ab (0 : Circle) ≃+ catH Circle :=
  categoricalHurewicz 0 (PathConnectedSpace.somePath 0)

def degree : catH Circle →+ ℤ where
  toFun c := (Group.Abelianization.lift circleNumber (circleHurewicz.symm c).toMul).toAdd
  map_zero' := by
    rw [map_zero]
    exact congrArg Multiplicative.toAdd (map_one (Group.Abelianization.lift circleNumber))
  map_add' x y := by
    rw [map_add]
    exact congrArg Multiplicative.toAdd
      (map_mul (Group.Abelianization.lift circleNumber)
        (circleHurewicz.symm x).toMul (circleHurewicz.symm y).toMul)

theorem degree_class (p : Based (0 : Circle)) :
    degree (circleHurewicz (Additive.ofMul (Group.Abelianization.of p))) =
      (circleNumber p).toAdd := by
  change (Group.Abelianization.lift circleNumber (circleHurewicz.symm (circleHurewicz
    (Additive.ofMul (Group.Abelianization.of p)))).toMul).toAdd = _
  rw [circleHurewicz.symm_apply_apply]
  rfl

theorem degree_bijective : Function.Bijective degree := by
  constructor
  · intro x y e
    obtain ⟨a,rfl⟩ := circleHurewicz.surjective x
    obtain ⟨b,rfl⟩ := circleHurewicz.surjective y
    obtain ⟨p,hp⟩ := Group.Abelianization.surjective_of (Based (0 : Circle)) a.toMul
    obtain ⟨q,hq⟩ := Group.Abelianization.surjective_of (Based (0 : Circle)) b.toMul
    have ha : a = Additive.ofMul (Group.Abelianization.of p) := congrArg Additive.ofMul hp.symm
    have hb : b = Additive.ofMul (Group.Abelianization.of q) := congrArg Additive.ofMul hq.symm
    rw [ha,hb,degree_class,degree_class] at e
    have h : endLoop p = endLoop q :=
      (AddCircle.windingNumberIso (0 : Circle)).injective (congrArg Multiplicative.ofAdd e)
    have eq : p = q := congrArg FundamentalGroup.toPath h
    rw [ha,hb,eq]
  · intro n
    obtain ⟨p,hp⟩ := (AddCircle.windingNumberIso (0 : Circle)).surjective (Multiplicative.ofAdd n)
    refine ⟨circleHurewicz (Additive.ofMul (Group.Abelianization.of
      (G := Based (0 : Circle)) p.toPath)),?_⟩
    exact (degree_class p.toPath).trans (congrArg Multiplicative.toAdd hp)

def circleEquiv : catH Circle ≃+ ℤ := AddEquiv.ofBijective degree degree_bijective

theorem degree_loop (p : Path (0 : Circle) 0) :
    degree (categorical Circle (cycle 0 p)) =
    AddCircle.windingNumber (x := (0 : Circle)) (.of (.mk p)) := by
  exact degree_class (Path.Homotopic.Quotient.mk p)

def winding : GroupH →+ Base := winds.comp bridge.symm.toAddMonoidHom

theorem winding_bridge (x : Integral) : winding (bridge x) = winds x := by
  change winds (bridge.symm (bridge x)) = _
  rw [bridge.symm_apply_apply]

theorem coordinate (x : GroupH) (i : ℕ) :
    winding x i = degree (induced (coord i) x) := by
  obtain ⟨c,rfl⟩ := bridge.surjective x
  obtain ⟨p,rfl⟩ := trace_surjective c
  rw [winding_bridge,wind_trace]
  change _ = degree (induced (coord i) (categorical Space (cycle origin p)))
  rw [map_loop]
  exact (degree_loop (p.map (coord i).continuous)).symm

theorem natural_winding (g : Perm) (x : GroupH) (i : ℕ) :
    winding (g • x) i = winding x (g.symm i) := by
  obtain ⟨c,rfl⟩ := bridge.surjective x
  rw [← bridge_smul,winding_bridge,winding_bridge,natural_winds]

theorem words_spec (x : GroupH) :
    sigma (words x) = winding x ∧
    ∀ g : Perm, words (induced (permute g) x) = push g (words x) := by
  obtain ⟨c,rfl⟩ := bridge.surjective x
  rw [words_bridge,winding_bridge]
  refine ⟨(integral_spec c).1,fun g => ?_⟩
  rw [reindex,words_bridge]
  exact (integral_spec c).2 g

def windingKernel : winding.ker ≃+ sigma.ker where
  toFun x := ⟨words x.val, (words_spec x.val).1.trans x.property⟩
  invFun y := ⟨words.symm y.val,by
    rw [AddMonoidHom.mem_ker,← (words_spec _).1,words.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext (words.symm_apply_apply x.val)
  right_inv y := Subtype.ext (words.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add words x.val y.val)

end AEC.Earring.MathlibH1

#print axioms AEC.Earring.MathlibH1.GroupH
#print axioms AEC.Earring.MathlibH1.bridge
#print axioms AEC.Earring.MathlibH1.words
#print axioms AEC.Earring.MathlibH1.fromLoops
#print axioms AEC.Earring.MathlibH1.words_bridge
#print axioms AEC.Earring.MathlibH1.loop_generator
#print axioms AEC.Earring.MathlibH1.words_loop
#print axioms AEC.Earring.MathlibH1.reindex
#print axioms AEC.Earring.MathlibH1.action
#print axioms AEC.Earring.MathlibH1.bridge_smul
#print axioms AEC.Earring.MathlibH1.unbridge_smul
#print axioms AEC.Earring.MathlibH1.endLoop
#print axioms AEC.Earring.MathlibH1.end_product
#print axioms AEC.Earring.MathlibH1.circleNumber
#print axioms AEC.Earring.MathlibH1.circleHurewicz
#print axioms AEC.Earring.MathlibH1.degree
#print axioms AEC.Earring.MathlibH1.degree_class
#print axioms AEC.Earring.MathlibH1.degree_bijective
#print axioms AEC.Earring.MathlibH1.circleEquiv
#print axioms AEC.Earring.MathlibH1.degree_loop
#print axioms AEC.Earring.MathlibH1.winding
#print axioms AEC.Earring.MathlibH1.winding_bridge
#print axioms AEC.Earring.MathlibH1.coordinate
#print axioms AEC.Earring.MathlibH1.natural_winding
#print axioms AEC.Earring.MathlibH1.words_spec
#print axioms AEC.Earring.MathlibH1.windingKernel
