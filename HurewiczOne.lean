import SingularOne
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-! Degree-one Hurewicz comparison for the explicit singular chain presentation.
Products of loop classes are traversed left to right. -/
set_option warningAsError true
noncomputable section
namespace AEC.Singular
open FreeAbelianGroup
open Path.Homotopic.Quotient
variable {X : Type} [TopologicalSpace X] {x y z : X}

theorem same_segment (p q : Path x y) (h : p.Homotopic q) : segment p = segment q := by
  have t := triangle_relation p (Path.refl y) q
    ((fills_iff _ _ _).mpr ((Path.Homotopic.trans_refl p).trans h))
  rwa [constant,add_zero] at t

theorem reverse_segment (p : Path x y) : segment p.symm = -segment p := by
  have t := same_segment _ _ (Path.Homotopic.symm_trans p)
  rw [concatenate,constant] at t
  exact eq_neg_of_add_eq_zero_left t

def Based (o : X) := Path.Homotopic.Quotient o o

variable (o : X)

instance basedGroup : Group (Based o) where
  one := refl o
  mul := trans
  inv := symm
  one_mul := refl_trans
  mul_one := trans_refl
  mul_assoc := trans_assoc
  inv_mul_cancel := symm_trans

abbrev Ab := Additive (Group.Abelianization (Based o))

def loopClass (p : Path o o) : Ab o :=
  Additive.ofMul (Group.Abelianization.of (G := Based o) (mk p))

theorem loop_mul (p q : Path o o) :
    loopClass o (p.trans q) = loopClass o p + loopClass o q :=
  congrArg Additive.ofMul (map_mul (M := Based o) (Group.Abelianization.of (G := Based o)) (mk p) (mk q))

theorem represented (x : Ab o) : ∃ p : Path o o, loopClass o p = x := by
  obtain ⟨a,ha⟩ := Group.Abelianization.surjective_of (Based o) x.toMul
  obtain ⟨p,hp⟩ := mk_surjective (x₀ := o) (x₁ := o) a
  exact ⟨p,congrArg Additive.ofMul ((congrArg (Group.Abelianization.of (G := Based o)) hp).trans ha)⟩

def cycle (p : Path o o) : H1 X :=
  ⟨segment p, by rw [AddMonoidHom.mem_ker,endpoints,sub_self]⟩

def send : Based o →* Multiplicative (H1 X) where
  toFun := Quotient.lift (s := Path.Homotopic.setoid o o)
    (fun p => Multiplicative.ofAdd (cycle o p))
    (fun p q h => congrArg Multiplicative.ofAdd (Subtype.ext (same_segment p q h)))
  map_one' := congrArg Multiplicative.ofAdd (show cycle o (Path.refl o) = 0 from
    Subtype.ext (constant o))
  map_mul' a b := by
    obtain ⟨p,rfl⟩ := mk_surjective (x₀ := o) (x₁ := o) a
    obtain ⟨q,rfl⟩ := mk_surjective (x₀ := o) (x₁ := o) b
    exact congrArg Multiplicative.ofAdd (show cycle o (p.trans q) = cycle o p + cycle o q
      from Subtype.ext (concatenate p q))

def hurewicz : Ab o →+ H1 X :=
  AddMonoidHom.toMultiplicativeRight.symm (Group.Abelianization.lift (send o))

theorem on_loop (p : Path o o) : hurewicz o (loopClass o p) = cycle o p := rfl

variable (join : ∀ a : X, Path o a)

def close (a : Edge X) : Path o o :=
  ((join a.start).trans a.path).trans (join a.stop).symm

theorem close_triangle (p : Path x y) (q : Path y z) (r : Path x z) (h : Fills p q r) :
    loopClass o (close o join ⟨x,y,p⟩) + loopClass o (close o join ⟨y,z,q⟩) =
    loopClass o (close o join ⟨x,z,r⟩) := by
  rw [← loop_mul]
  apply congrArg (fun u => Additive.ofMul (Group.Abelianization.of (G := Based o) u))
  have hr := Path.Homotopic.Quotient.eq.mpr ((fills_iff _ _ _).mp h)
  simp only [close,mk_trans,mk_symm,trans_assoc] at hr ⊢
  rw [← hr]
  rw [← trans_assoc _ (mk (join y)) _, symm_trans, refl_trans, trans_assoc]

def returnMap : Reduced X →+ Ab o :=
  descend (fun a => loopClass o (close o join a)) (fun _ _ _ => close_triangle o join)

theorem return_segment (p : Path x y) :
    returnMap o join (segment p) = loopClass o (close o join ⟨x,y,p⟩) :=
  lift_apply_of _ _

theorem return_loop (p : Path o o) : returnMap o join (segment p) = loopClass o p := by
  rw [return_segment]
  change loopClass o (((join o).trans p).trans (join o).symm) = _
  have h : loopClass o ((join o).trans (join o).symm) = 0 := by
    have e : (mk ((join o).trans (join o).symm) : Based o) = (1 : Based o) := trans_symm (mk (join o))
    exact congrArg Additive.ofMul ((congrArg (Group.Abelianization.of (G := Based o)) e).trans
      (map_one _))
  rw [loop_mul] at h
  rw [loop_mul,loop_mul,add_right_comm,h,zero_add]

def correction : FreeAbelianGroup X →+ Reduced X := lift (fun x => segment (join x))

theorem return_cycle (c : H1 X) :
    hurewicz o (returnMap o join c.val) = c := by
  have eq : ((boundary X).ker.subtype.comp (hurewicz o)).comp (returnMap o join) =
      AddMonoidHom.id (Reduced X) - (correction o join).comp (boundary X) := by
    apply reduced_ext
    intro a b p
    simp only [AddMonoidHom.comp_apply,return_segment,on_loop,AddMonoidHom.sub_apply,
      AddMonoidHom.id_apply,endpoints,correction,map_sub,lift_apply_of]
    change segment (((join a).trans p).trans (join b).symm) = _
    rw [concatenate,concatenate,reverse_segment]
    abel
  apply Subtype.ext
  have e := DFunLike.congr_fun eq c.val
  rw [AddMonoidHom.sub_apply, AddMonoidHom.id_apply, AddMonoidHom.comp_apply (correction o join),
    c.property, map_zero,sub_zero] at e
  exact e

def comparison : Ab o ≃+ H1 X where
  toFun := hurewicz o
  invFun c := returnMap o join c.val
  map_add' := map_add _
  left_inv x := by
    obtain ⟨p,rfl⟩ := represented o x
    exact return_loop o join p
  right_inv := return_cycle o join

end AEC.Singular

#print axioms AEC.Singular.same_segment
#print axioms AEC.Singular.reverse_segment
#print axioms AEC.Singular.Based
#print axioms AEC.Singular.basedGroup
#print axioms AEC.Singular.Ab
#print axioms AEC.Singular.loopClass
#print axioms AEC.Singular.loop_mul
#print axioms AEC.Singular.represented
#print axioms AEC.Singular.cycle
#print axioms AEC.Singular.send
#print axioms AEC.Singular.hurewicz
#print axioms AEC.Singular.on_loop
#print axioms AEC.Singular.close
#print axioms AEC.Singular.close_triangle
#print axioms AEC.Singular.returnMap
#print axioms AEC.Singular.return_segment
#print axioms AEC.Singular.return_loop
#print axioms AEC.Singular.correction
#print axioms AEC.Singular.return_cycle
#print axioms AEC.Singular.comparison
