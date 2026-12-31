import SingularTriangle
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.Abel

/-! Integral singular homology in degree one as the kernel of the endpoint
map after quotienting one-chains by the boundaries of continuous triangles. -/
set_option warningAsError true
noncomputable section
namespace AEC.Singular
open FreeAbelianGroup
variable (X : Type) [TopologicalSpace X]
structure Edge where
  start : X
  stop : X
  path : Path start stop

abbrev Chains := FreeAbelianGroup (Edge X)

variable {X}
def edge {x y : X} (p : Path x y) : Chains X := of ⟨x,y,p⟩

variable (X)
def triangles : Set (Chains X) :=
  {c | ∃ (x y z : X) (p : Path x y) (q : Path y z) (r : Path x z),
    Fills p q r ∧ c = edge p + edge q - edge r}

def boundaries := AddSubgroup.closure (triangles X)
abbrev Reduced := Chains X ⧸ boundaries X
def reduce := QuotientAddGroup.mk' (boundaries X)

variable {X} {Y : Type} [AddCommGroup Y]
def descend (f : Edge X → Y)
    (hf : ∀ (x y z : X) (p : Path x y) (q : Path y z) (r : Path x z), Fills p q r →
      f ⟨x,y,p⟩ + f ⟨y,z,q⟩ = f ⟨x,z,r⟩) : Reduced X →+ Y :=
  QuotientAddGroup.lift (boundaries X) (lift f) (by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨x,y,z,p,q,r,h,rfl⟩
    change lift f (edge p + edge q - edge r) = 0
    rw [map_sub,map_add,sub_eq_zero]
    simpa [edge] using hf x y z p q r h)

variable (X)
def boundary : Reduced X →+ FreeAbelianGroup X :=
  descend (fun a : Edge X => of a.stop - of a.start) (by intros; dsimp; abel)

abbrev H1 := (boundary X).ker

variable {X} {x y z : X}
def segment (p : Path x y) := reduce X (edge p)

theorem endpoints (p : Path x y) : boundary X (segment p) = of y - of x := by
  change lift (fun a : Edge X => of a.stop - of a.start) (of ⟨x,y,p⟩) = _
  simp

theorem triangle_relation (p : Path x y) (q : Path y z) (r : Path x z)
    (h : Fills p q r) : segment p + segment q = segment r := by
  rw [segment,segment,segment,← map_add,← sub_eq_zero,← map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact AddSubgroup.subset_closure (show _ ∈ triangles X from ⟨x,y,z,p,q,r,h,rfl⟩)

theorem concatenate (p : Path x y) (q : Path y z) :
    segment (p.trans q) = segment p + segment q :=
  (triangle_relation p q _ ((fills_iff _ _ _).mpr (Path.Homotopic.refl _))).symm

theorem constant (x : X) : segment (Path.refl x) = 0 := by
  have h := triangle_relation (Path.refl x) (Path.refl x) (Path.refl x)
    ((fills_iff _ _ _).mpr (by rw [Path.refl_trans_refl]))
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem reduced_ext (f g : Reduced X →+ Y)
    (h : ∀ (x y : X) (p : Path x y), f (segment p) = g (segment p)) :
    f = g := by
  apply AddMonoidHom.ext
  intro z
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X) z
  induction c using FreeAbelianGroup.induction_on with
  | zero => simp
  | of a => exact h _ _ a.path
  | neg a ha => rw [map_neg,map_neg,map_neg,ha]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]

end AEC.Singular

#print axioms AEC.Singular.Edge
#print axioms AEC.Singular.Chains
#print axioms AEC.Singular.edge
#print axioms AEC.Singular.triangles
#print axioms AEC.Singular.boundaries
#print axioms AEC.Singular.Reduced
#print axioms AEC.Singular.reduce
#print axioms AEC.Singular.descend
#print axioms AEC.Singular.boundary
#print axioms AEC.Singular.H1
#print axioms AEC.Singular.segment
#print axioms AEC.Singular.endpoints
#print axioms AEC.Singular.triangle_relation
#print axioms AEC.Singular.concatenate
#print axioms AEC.Singular.constant
#print axioms AEC.Singular.reduced_ext
