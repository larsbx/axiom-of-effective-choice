import SingularFaces

/-! Compare the two cokernels of the degree-two boundary, then compare
the induced endpoint maps. No connectivity assumption is needed. -/
set_option warningAsError true
noncomputable section
namespace AEC.Singular.Simplex
open CategoryTheory HomologicalComplex FreeAbelianGroup

variable {X : Type} [TopologicalSpace X] {x y z : X}

def pathSegment (f : C(unitInterval,X)) : Reduced X :=
  segment (show Path (f 0) (f 1) from ⟨f,rfl,rfl⟩)

def decode (s : simplex X 1) : Reduced X :=
  pathSegment ((param s).comp ⟨_,Convexity.StdSimplex.homeomorphI.symm.continuous⟩)

theorem decode_arrow (p : Path x y) : decode (arrow p) = segment p := by
  have e : (param (arrow p)).comp ⟨_,Convexity.StdSimplex.homeomorphI.symm.continuous⟩ =
      p.toContinuousMap := ContinuousMap.ext (arrow_eval p)
  rw [decode,e]
  cases p with
  | mk f h k => cases h; cases k; rfl

variable (X)
abbrev Q := (complex X).opcycles 1
abbrev proj := (complex X).pOpcycles 1

def readEdges : (complex X).X 1 ⟶ AddCommGrpCat.of (Reduced X) :=
  extend (A := AddCommGrpCat.of (Reduced X)) decode

variable {X}
theorem read_gen (p : Path x y) : readEdges X (gen (arrow p)) = segment p :=
  (extend_gen (A := AddCommGrpCat.of (Reduced X)) decode _).trans (decode_arrow p)

theorem kills (X : Type) [TopologicalSpace X] :
    (complex X).d 2 1 ≫ readEdges X = 0 := by
  apply gen_ext
  intro s
  rw [ConcreteCategory.comp_apply,d₂,map_add,map_sub,face_along s 0,face_along s 1,
    face_along s 2,read_gen,read_gen,read_gen,AddCommGrpCat.zero_apply]
  have h : segment (along s 2) + segment (along s 0) = segment (along s 1) :=
    triangle_relation _ _ _ (filled s)
  rw [← h]
  abel

def toReduced (X : Type) [TopologicalSpace X] : Q X ⟶ AddCommGrpCat.of (Reduced X) :=
  (complex X).descOpcycles (readEdges X) 2 (by simp) (kills X)

theorem read_proj (p : Path x y) : toReduced X (proj X (gen (arrow p))) = segment p := by
  unfold toReduced proj
  rw [← ConcreteCategory.comp_apply,p_descOpcycles,read_gen]

theorem relation (p : Path x y) (q : Path y z) (r : Path x z) (h : Fills p q r) :
    proj X (gen (arrow p)) + proj X (gen (arrow q)) = proj X (gen (arrow r)) := by
  obtain ⟨s,hp,hq,hr⟩ := (triangle_iff _ _ _).mp h
  have e := ConcreteCategory.congr_hom ((complex X).d_pOpcycles 2 1) (gen s)
  rw [ConcreteCategory.comp_apply,d₂,hp,hq,hr,map_add,map_sub,AddCommGrpCat.zero_apply] at e
  rw [← sub_eq_zero]
  exact (show _ = (complex X).pOpcycles 1 (gen (arrow q)) -
    (complex X).pOpcycles 1 (gen (arrow r)) + (complex X).pOpcycles 1 (gen (arrow p)) by
      unfold proj; abel).trans e

def toQ (X : Type) [TopologicalSpace X] : Reduced X →+ Q X :=
  descend (fun a : Edge X => proj X (gen (arrow a.path))) (fun _ _ _ => relation)

theorem write_segment (p : Path x y) : toQ X (segment p) = proj X (gen (arrow p)) := by
  change lift (fun a : Edge X => proj X (gen (arrow a.path))) (of ⟨x,y,p⟩) = _
  rw [lift_apply_of]

theorem read_write (c : Reduced X) : toReduced X (toQ X c) = c := by
  have h : (toReduced X).hom.comp (toQ X) = AddMonoidHom.id (Reduced X) := by
    apply reduced_ext
    intro x y p
    exact (congrArg (toReduced X) (write_segment p)).trans (read_proj p)
  exact DFunLike.congr_fun h c

theorem write_read (c : Q X) : toQ X (toReduced X c) = c := by
  have h : toReduced X ≫ AddCommGrpCat.ofHom (toQ X) = 𝟙 (Q X) := by
    rw [← cancel_epi (proj X)]
    apply gen_ext
    intro s
    obtain ⟨x,y,p,rfl⟩ := arrow_onto s
    change toQ X (toReduced X (proj X (gen (arrow p)))) = proj X (gen (arrow p))
    rw [read_proj,write_segment]
  exact ConcreteCategory.congr_hom h c

def reducedEquiv (X : Type) [TopologicalSpace X] : Reduced X ≃+ Q X where
  toFun := toQ X
  invFun := toReduced X
  left_inv := read_write
  right_inv := write_read
  map_add' := map_add _

def vertices (X : Type) [TopologicalSpace X] : FreeAbelianGroup X →+ (complex X).X 0 :=
  lift (fun x => gen (vertex x))

theorem vertices_injective (X : Type) [TopologicalSpace X] : Function.Injective (vertices X) := by
  let v : (complex X).X 0 ⟶ AddCommGrpCat.of (FreeAbelianGroup X) :=
    extend (A := AddCommGrpCat.of (FreeAbelianGroup X)) (fun s => of (point s))
  have h : v.hom.comp (vertices X) = AddMonoidHom.id (FreeAbelianGroup X) := by
    apply FreeAbelianGroup.lift_ext
    intro x
    rw [AddMonoidHom.comp_apply,vertices,lift_apply_of]
    exact extend_gen (A := AddCommGrpCat.of (FreeAbelianGroup X))
      (fun s => of (point s)) (vertex x)
  exact Function.LeftInverse.injective (g := fun a => v a) (fun x => DFunLike.congr_fun h x)

theorem endpoint_map (c : Reduced X) :
    (complex X).fromOpcycles 1 0 (toQ X c) = vertices X (boundary X c) := by
  have h : ((complex X).fromOpcycles 1 0).hom.comp (toQ X) =
      (vertices X).comp (boundary X) := by
    apply reduced_ext
    intro x y p
    change (complex X).fromOpcycles 1 0 (toQ X (segment p)) = vertices X (boundary X (segment p))
    rw [write_segment,endpoints,proj,← ConcreteCategory.comp_apply,p_fromOpcycles,d₁,
      (arrow_faces p).1,(arrow_faces p).2,map_sub,vertices,lift_apply_of,lift_apply_of]
  exact DFunLike.congr_fun h c

end AEC.Singular.Simplex

#print axioms AEC.Singular.Simplex.pathSegment
#print axioms AEC.Singular.Simplex.decode
#print axioms AEC.Singular.Simplex.decode_arrow
#print axioms AEC.Singular.Simplex.Q
#print axioms AEC.Singular.Simplex.proj
#print axioms AEC.Singular.Simplex.readEdges
#print axioms AEC.Singular.Simplex.read_gen
#print axioms AEC.Singular.Simplex.kills
#print axioms AEC.Singular.Simplex.toReduced
#print axioms AEC.Singular.Simplex.read_proj
#print axioms AEC.Singular.Simplex.relation
#print axioms AEC.Singular.Simplex.toQ
#print axioms AEC.Singular.Simplex.write_segment
#print axioms AEC.Singular.Simplex.read_write
#print axioms AEC.Singular.Simplex.write_read
#print axioms AEC.Singular.Simplex.reducedEquiv
#print axioms AEC.Singular.Simplex.vertices
#print axioms AEC.Singular.Simplex.vertices_injective
#print axioms AEC.Singular.Simplex.endpoint_map
