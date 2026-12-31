import HurewiczOne
import AdditiveSection
import Mathlib.Topology.Instances.AddCircle.Real

/-! The shrinking wedge as the union of the coordinate circles in the
product topology. The base point is the common zero. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring
open Singular Wild
abbrev Circle := AddCircle (1 : ℝ)
def Space := {x : ℕ → Circle // ∃ i : ℕ, ∀ j, j ≠ i → x j = 0}

instance topology : TopologicalSpace Space := inferInstanceAs (TopologicalSpace
  {x : ℕ → Circle // ∃ i : ℕ, ∀ j, j ≠ i → x j = 0})

def origin : Space := ⟨fun _ => 0,0, fun _ _ => rfl⟩

def axis (i : ℕ) (x : Circle) : Space :=
  ⟨fun j => if j = i then x else 0,i,fun _ h => ite_eq_right h⟩

theorem axis_cont (i : ℕ) : Continuous (axis i) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  by_cases h : j = i <;> simp [h] <;> fun_prop

theorem radii (x : Space) : Nonempty (Path origin x) := by
  obtain ⟨i,h⟩ := x.property
  let p := PathConnectedSpace.somePath (0 : Circle) (x.val i)
  refine ⟨(p.map (axis_cont i)).cast (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · funext j
    simp [origin,axis]
  · funext j
    by_cases e : j = i
    · subst j; simp [axis]
    · simp [axis,e,h j e]

def join (x : Space) : Path origin x := (radii x).some
abbrev PiOne := Based origin
abbrev Integral := H1 Space
def hurewicz : Ab origin ≃+ Integral := comparison origin join

theorem hurewicz_loop (p : Path origin origin) :
    hurewicz (loopClass origin p) = cycle origin p := rfl

def permute (g : Perm) : C(Space,Space) where
  toFun x := ⟨fun i => x.val (g.symm i), by
    obtain ⟨i,hi⟩ := x.property
    exact ⟨g i,fun j hj => hi _ (mt g.symm_apply_eq.mp hj)⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val

def permHomeo (g : Perm) : Space ≃ₜ Space where
  toFun := permute g
  invFun := permute g.symm
  left_inv x := Subtype.ext (funext fun i => congrArg x.val (g.symm_apply_apply i))
  right_inv x := Subtype.ext (funext fun i => congrArg x.val (g.apply_symm_apply i))
  continuous_toFun := (permute g).continuous
  continuous_invFun := (permute g.symm).continuous

def truncate (s : Alphabet) : C(Space,Space) where
  toFun x := ⟨fun i => if i ∈ s then x.val i else 0, by
    obtain ⟨i,hi⟩ := x.property
    exact ⟨i,fun j hj => by simp [hi j hj]⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    by_cases h : i ∈ s
    · simp only [ite_eq_left h]
      exact (continuous_apply _).comp continuous_subtype_val
    · simp [h]; exact continuous_const

theorem truncate_zero (s : Alphabet) : truncate s origin = origin := by
  apply Subtype.ext
  funext i
  change (if i ∈ s then (0 : Circle) else 0) = 0
  simp

theorem truncate_natural (s : Alphabet) (g : Perm) (x : Space) :
    truncate s (permute g x) = permute g (truncate (s.map g.symm.toEmbedding) x) := by
  apply Subtype.ext
  funext i
  change (if i ∈ s then x.val (g.symm i) else 0) =
    (if g.symm i ∈ s.map g.symm.toEmbedding then x.val (g.symm i) else 0)
  simp

theorem truncate_idem (s : Alphabet) (x : Space) :
    truncate s (truncate s x) = truncate s x := by
  apply Subtype.ext
  funext i
  change (if i ∈ s then (if i ∈ s then x.val i else 0) else 0) = _
  by_cases h : i ∈ s <;> simp [h,show (truncate s x).val i = if i ∈ s then x.val i else 0 from rfl]

def rename (g : Perm) : PiOne →* PiOne where
  toFun p := Path.Homotopic.Quotient.map p (permute g)
  map_one' := rfl
  map_mul' p q := by
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective (x₀ := origin) (x₁ := origin) p
    obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective (x₀ := origin) (x₁ := origin) q
    exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans p q (permute g).continuous)

theorem rename_one (p : PiOne) : rename 1 p = p := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective (x₀ := origin) (x₁ := origin) p
  apply congrArg (Path.Homotopic.Quotient.mk (x₀ := origin) (x₁ := origin))
  exact Path.ext (funext fun t => Subtype.ext rfl)

theorem rename_mul (g h : Perm) (p : PiOne) : rename (g*h) p = rename g (rename h p) := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective (x₀ := origin) (x₁ := origin) p
  rfl

end AEC.Earring

#print axioms AEC.Earring.Circle
#print axioms AEC.Earring.Space
#print axioms AEC.Earring.topology
#print axioms AEC.Earring.origin
#print axioms AEC.Earring.axis
#print axioms AEC.Earring.axis_cont
#print axioms AEC.Earring.radii
#print axioms AEC.Earring.join
#print axioms AEC.Earring.PiOne
#print axioms AEC.Earring.Integral
#print axioms AEC.Earring.hurewicz
#print axioms AEC.Earring.hurewicz_loop
#print axioms AEC.Earring.permute
#print axioms AEC.Earring.permHomeo
#print axioms AEC.Earring.truncate
#print axioms AEC.Earring.truncate_zero
#print axioms AEC.Earring.truncate_natural
#print axioms AEC.Earring.truncate_idem
#print axioms AEC.Earring.rename
#print axioms AEC.Earring.rename_one
#print axioms AEC.Earring.rename_mul
