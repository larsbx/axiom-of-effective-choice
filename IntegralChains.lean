import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Category.Grp.Colimits

/-! Work with the actual coproduct summands of the singular chain functor.
Evaluation at the integer 1 suffices to test equality on a summand. -/
set_option warningAsError true
noncomputable section
namespace AEC.Singular.Simplex
open CategoryTheory Limits AlgebraicTopology
open scoped Simplicial

abbrev coeff := AddCommGrpCat.of ℤ
abbrev sing (X : Type) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)
abbrev complex (X : Type) [TopologicalSpace X] := (sing X).chainComplex coeff
abbrev catH (X : Type) [TopologicalSpace X] :=
  ((singularHomologyFunctor AddCommGrpCat.{0} 1).obj coeff).obj (TopCat.of X)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
abbrev simplex (X : Type) [TopologicalSpace X] (n : ℕ) := sing X _⦋n⦌

def gen (s : simplex X n) : (complex X).X n :=
  ((sing X).ιChainComplex (R := coeff) s) (1 : ℤ)

def extend {A : AddCommGrpCat.{0}} (v : simplex X n → A) : (complex X).X n ⟶ A :=
  Sigma.desc (fun s => AddCommGrpCat.ofHom (zmultiplesHom A (v s)))

theorem extend_gen {A : AddCommGrpCat.{0}} (v : simplex X n → A) (s : simplex X n) :
    extend v (gen s) = v s := by
  unfold gen extend SSet.ιChainComplex
  rw [← ConcreteCategory.comp_apply, Sigma.ι_comp_desc]
  change (1 : ℤ) • v s = _
  exact one_zsmul _

theorem gen_ext {A : AddCommGrpCat.{0}} {f g : (complex X).X n ⟶ A}
    (h : ∀ s : simplex X n, f (gen s) = g (gen s)) : f = g := by
  apply SSet.chainComplex_hom_ext
  intro s
  apply AddCommGrpCat.hom_ext
  exact AddMonoidHom.ext_int (h s)

theorem d₁ (s : simplex X 1) :
    (complex X).d 1 0 (gen s) = gen ((sing X).δ 0 s) - gen ((sing X).δ 1 s) := by
  have e := (sing X).ιChainComplex_d coeff (n := 0) s
  rw [Fin.sum_univ_two] at e
  norm_num [-SSet.ιChainComplex_d, ← sub_eq_add_neg] at e
  unfold gen
  rw [← ConcreteCategory.comp_apply, e]
  rfl

theorem d₂ (s : simplex X 2) :
    (complex X).d 2 1 (gen s) =
      gen ((sing X).δ 0 s) - gen ((sing X).δ 1 s) + gen ((sing X).δ 2 s) := by
  have e := (sing X).ιChainComplex_d coeff (n := 1) s
  rw [Fin.sum_univ_three] at e
  norm_num [-SSet.ιChainComplex_d, ← sub_eq_add_neg] at e
  unfold gen
  rw [← ConcreteCategory.comp_apply, e]
  rfl

abbrev chainMap (f : C(X,Y)) :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) coeff

theorem map_gen (f : C(X,Y)) (s : simplex X n) :
    (chainMap f).f n (gen s) =
      gen ((TopCat.toSSet.map (TopCat.ofHom f)).app _ s) := by
  unfold gen chainMap
  rw [← ConcreteCategory.comp_apply, SSet.ι_chainComplexMap_f]

end AEC.Singular.Simplex

#print axioms AEC.Singular.Simplex.coeff
#print axioms AEC.Singular.Simplex.sing
#print axioms AEC.Singular.Simplex.complex
#print axioms AEC.Singular.Simplex.catH
#print axioms AEC.Singular.Simplex.simplex
#print axioms AEC.Singular.Simplex.gen
#print axioms AEC.Singular.Simplex.extend
#print axioms AEC.Singular.Simplex.extend_gen
#print axioms AEC.Singular.Simplex.gen_ext
#print axioms AEC.Singular.Simplex.d₁
#print axioms AEC.Singular.Simplex.d₂
#print axioms AEC.Singular.Simplex.chainMap
#print axioms AEC.Singular.Simplex.map_gen
