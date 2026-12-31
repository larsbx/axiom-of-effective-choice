import WordTraversal

/-! Reduce the full comparison to three geometric statements. Naturality,
normalization and realization are derived from the specified turns. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Traversal
open Wild

theorem rename_turn (g : Perm) (i : ℕ) :
    rename g (based (turn i)) = based (turn (g i)) := by
  apply congrArg (Path.Homotopic.Quotient.mk (x₀ := origin) (x₁ := origin))
  apply Path.ext
  funext t
  apply Subtype.ext
  funext j
  change (if g.symm j = i then AddCircle.zsmulLoop 1 0 1 t else 0) =
    (if j = g i then AddCircle.zsmulLoop 1 0 1 t else 0)
  simp [Equiv.symm_apply_eq]

theorem rename_interpret (g : Perm) (u : FreeGroup ℕ) :
    rename g (interpret u) = interpret (FreeGroup.map g u) := by
  have eq : (rename g).comp interpret = interpret.comp (FreeGroup.map g) := by
    apply FreeGroup.ext_hom
    intro i
    simp [interpret,rename_turn]
  exact DFunLike.congr_fun eq u

theorem coord_retract (i : ℕ) (p : PiOne) :
    integer i (retract {i} p) = integer i p := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective (x₀ := origin) (x₁ := origin) p
  apply congrArg (AddCircle.windingNumberIso (0 : Circle))
  apply congrArg (fun z : Path (0 : Circle) 0 => (CategoryTheory.End.of
    (Path.Homotopic.Quotient.mk z) : FundamentalGroup Circle 0))
  apply Path.ext
  funext t
  change (if i ∈ ({i} : Alphabet) then (p t).val i else 0) = (p t).val i
  simp

theorem exponent (i : ℕ) (u : FreeGroup ℕ) :
    integer i (interpret u) = exponentSum i u := by
  have eq : (integer i).comp interpret = exponentSum i := by
    apply FreeGroup.ext_hom
    intro j
    simp only [MonoidHom.comp_apply,interpret,exponentSum,FreeGroup.lift_apply_of]
    have h := turn_coord j i
    rw [wind_trace] at h
    exact congrArg Multiplicative.ofAdd h
  exact DFunLike.congr_fun eq u

theorem geometric_winding (w : Word) :
    winds (trace (path w)) = sigma (Additive.ofMul (cls w)) := by
  funext i
  rw [wind_trace]
  exact congrArg Multiplicative.toAdd
    ((coord_retract i (based (path w))).symm.trans
      ((congrArg (integer i) (realizes w {i})).trans (exponent i _)))

theorem twice (s : Alphabet) (p : PiOne) : retract s (retract s p) = retract s p := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective (x₀ := origin) (x₁ := origin) p
  apply congrArg (Path.Homotopic.Quotient.mk (x₀ := origin) (x₁ := origin))
  exact Path.ext (funext fun t => truncate_idem s (p t))

def Covers : Prop := ∀ p : PiOne, ∃ w : Word, ∀ s, retract s p = interpret (w.eval s)
def Separates : Prop := ∀ p : PiOne, (∀ s, retract s p = 1) → p = 1

variable (free : Function.Injective interpret) (covers : Covers) (sep : Separates)

def code (s : Alphabet) (p : PiOne) := (covers p).choose.eval s

theorem code_spec (s : Alphabet) (p : PiOne) :
    interpret (code covers s p) = retract s p := ((covers p).choose_spec s).symm

def decode (s : Alphabet) : PiOne →* FreeGroup ℕ where
  toFun := code covers s
  map_one' := free (by rw [code_spec,map_one,map_one])
  map_mul' p q := free (by rw [code_spec,map_mul,map_mul,code_spec,code_spec])

theorem decode_retract (s : Alphabet) (p : PiOne) :
    interpret (decode free covers s (retract s p)) = retract s p :=
  (code_spec covers _ _).trans (twice s p)

def reading : Reading where
  read := decode free covers
  relabeling s g p := free (by
    rw [← rename_interpret,decode_retract,← retract_natural,decode_retract])
  coherent p := by
    refine ⟨(covers p).choose,?_⟩
    funext s
    exact free ((code_spec covers s p).trans (decode_retract free covers s p).symm)
  detects p h := sep p (fun s => by
    have e : decode free covers s (retract s p) = 1 := congrFun h s
    rw [← decode_retract free covers s p,e,map_one])
  realizes w := by
    refine ⟨based (path w),?_⟩
    funext s
    exact free ((decode_retract free covers s _).trans (realizes w s))

theorem calibrated : (reading free covers sep).Calibrated := by
  intro i p
  rw [← exponent]
  exact (congrArg (integer i) (decode_retract free covers {i} p)).trans (coord_retract i p)

/-- For the lower bound, detection of null homotopy is unnecessary. -/
def toWords : PiOne →* loops :=
  (family (decode free covers)).codRestrict loops (fun p =>
    ⟨(covers p).choose,funext fun s =>
      free ((code_spec covers s p).trans (decode_retract free covers s p).symm)⟩)

theorem toWords_natural (g : Perm) (p : PiOne) :
    toWords free covers (rename g p) = relabel g (toWords free covers p) := by
  apply Subtype.ext
  funext s
  apply free
  change interpret (decode free covers s (retract s (rename g p))) =
    interpret (FreeGroup.map g (decode free covers _ (retract _ p)))
  rw [← rename_interpret,decode_retract,decode_retract,retract_natural]

def toHomology : Integral →+ H :=
  (MonoidHom.toAdditive (Group.Abelianization.map (toWords free covers))).comp
    hurewicz.symm.toAddMonoidHom

theorem toHomology_trace (p : Loop) :
    toHomology free covers (trace p) =
      Additive.ofMul (Group.Abelianization.of (toWords free covers (based p))) := by
  rw [trace,← hurewicz_loop]
  simp only [toHomology,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    hurewicz.symm_apply_apply]
  rfl

theorem toHomology_onto : Function.Surjective (toHomology free covers) := by
  intro y
  obtain ⟨⟨_,w,rfl⟩,h⟩ := Group.Abelianization.surjective_of loops y.toMul
  refine ⟨trace (path w),?_⟩
  rw [toHomology_trace,← show Additive.ofMul _ = y from congrArg Additive.ofMul h]
  apply congrArg (fun z => Additive.ofMul (Group.Abelianization.of (G := loops) z))
  apply Subtype.ext
  funext s
  exact free ((decode_retract free covers s _).trans (realizes w s))

theorem toHomology_natural (g : Perm) (c : Integral) :
    toHomology free covers (g • c) = push g (toHomology free covers c) := by
  obtain ⟨p,rfl⟩ := trace_surjective c
  rw [show g • trace p = trace (p.map (permute g).continuous) from act_cycle g p,
    toHomology_trace]
  refine (toHomology_trace free covers (p.map (permute g).continuous)).trans ?_
  exact congrArg (fun w : loops => Additive.ofMul (Group.Abelianization.of w))
    (toWords_natural free covers g (based p))

theorem toHomology_winds (c : Integral) :
    sigma (toHomology free covers c) = winds c := by
  obtain ⟨p,rfl⟩ := trace_surjective c
  rw [toHomology_trace]
  funext i
  rw [wind_trace]
  exact congrArg Multiplicative.toAdd ((exponent i _).symm.trans
    ((congrArg (integer i) (decode_retract free covers {i} (based p))).trans
      (coord_retract i (based p))))

open Information Extension

def toLift (x : Fiber) : Lift := ⟨(toHomology free covers x.val).toMul,
  fun i => congrFun ((toHomology_winds free covers x.val).trans x.property) i⟩

include free covers in
theorem threshold_sections (κ : Cardinal.{0}) :
    Fits Perm (Splitting winds) κ ↔ Cardinal.continuum ≤ κ := by
  constructor
  · exact transfer (fun s : Splitting winds => toLift free covers (evalOnes s))
      (fun g s => Subtype.ext (congrArg Additive.toMul
        (toHomology_natural free covers g (evalOnes s).val)))
  · intro h
    obtain ⟨M,actM,ne,le,d⟩ := section_upper
    exact ⟨M,actM,ne,le.trans h,d⟩

end AEC.Earring.Traversal

#print axioms AEC.Earring.Traversal.rename_turn
#print axioms AEC.Earring.Traversal.rename_interpret
#print axioms AEC.Earring.Traversal.coord_retract
#print axioms AEC.Earring.Traversal.exponent
#print axioms AEC.Earring.Traversal.geometric_winding
#print axioms AEC.Earring.Traversal.twice
#print axioms AEC.Earring.Traversal.Covers
#print axioms AEC.Earring.Traversal.Separates
#print axioms AEC.Earring.Traversal.code
#print axioms AEC.Earring.Traversal.code_spec
#print axioms AEC.Earring.Traversal.decode
#print axioms AEC.Earring.Traversal.decode_retract
#print axioms AEC.Earring.Traversal.reading
#print axioms AEC.Earring.Traversal.calibrated
#print axioms AEC.Earring.Traversal.toWords
#print axioms AEC.Earring.Traversal.toWords_natural
#print axioms AEC.Earring.Traversal.toHomology
#print axioms AEC.Earring.Traversal.toHomology_trace
#print axioms AEC.Earring.Traversal.toHomology_onto
#print axioms AEC.Earring.Traversal.toHomology_natural
#print axioms AEC.Earring.Traversal.toHomology_winds
#print axioms AEC.Earring.Traversal.toLift
#print axioms AEC.Earring.Traversal.threshold_sections
