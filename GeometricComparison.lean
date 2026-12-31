import ExcursionBounds

/-! The canonical maps are surjective. Identify the remaining injectivity
questions separately for the fundamental group and for homology. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring
open Wild Traversal Singular

theorem coverage : Covers := covers_iff_bounded.mpr Excursions.bounded
def readLoop : PiOne →* loops := toWords Bouquet.free coverage
def readCycle : Integral →+ H := toHomology Bouquet.free coverage

theorem finite_projection (p : PiOne) (s : Alphabet) :
    interpret ((readLoop p).val s) = retract s p := decode_retract Bouquet.free coverage s p

theorem read_realization (w : Word) : readLoop (based (path w)) = wordLoop w := by
  apply Subtype.ext
  funext s
  exact Bouquet.free ((finite_projection _ s).trans (realizes w s))

theorem readLoop_onto : Function.Surjective readLoop := by
  rintro ⟨_,w,rfl⟩
  exact ⟨_,read_realization w⟩

theorem invisible (p : PiOne) : readLoop p = 1 ↔ ∀ s, retract s p = 1 := by
  constructor
  · intro h s
    rw [← finite_projection,h]
    exact map_one interpret
  · intro h
    apply Subtype.ext
    funext s
    exact Bouquet.free ((finite_projection p s).trans ((h s).trans (map_one interpret).symm))

def loopQuotient : (PiOne ⧸ readLoop.ker) ≃* loops :=
  QuotientGroup.quotientKerEquivOfSurjective readLoop readLoop_onto

theorem presentation : Presented ↔ Separates := by
  rw [presentation_iff]
  exact ⟨fun h => h.2.2,fun h => ⟨Bouquet.free,Excursions.bounded,h⟩⟩

theorem readCycle_onto : Function.Surjective readCycle := toHomology_onto Bouquet.free coverage

def cycleQuotient : (Integral ⧸ readCycle.ker) ≃+ H :=
  QuotientAddGroup.quotientKerEquivOfSurjective readCycle readCycle_onto

theorem readCycle_natural (g : Perm) (x : Integral) :
    readCycle (g • x) = push g (readCycle x) := toHomology_natural Bouquet.free coverage g x

theorem readCycle_winds (x : Integral) : sigma (readCycle x) = winds x :=
  toHomology_winds Bouquet.free coverage x

theorem readCycle_loop (p : PiOne) :
    readCycle (hurewicz (Additive.ofMul (Group.Abelianization.of p))) =
    Additive.ofMul (Group.Abelianization.of (readLoop p)) := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective (x₀ := origin) (x₁ := origin) p
  exact toHomology_trace Bouquet.free coverage p

/-- Only the abelianized class of a loop invisible to finite bouquets
needs to vanish for the degree-one comparison to be injective. -/
def HomologySeparation := ∀ p : PiOne, (∀ s, retract s p = 1) → Group.Abelianization.of p = 1

theorem separation_implies (h : Separates) : HomologySeparation := by
  intro p hp
  rw [h p hp,map_one]

theorem injective_iff : Function.Injective readCycle ↔ HomologySeparation := by
  constructor
  · intro inj p hp
    have e := readCycle_loop p
    rw [(invisible p).mpr hp,map_one] at e
    have z : readCycle (hurewicz (Additive.ofMul (1 : Group.Abelianization PiOne))) = 0 := by
      change readCycle (hurewicz 0) = 0
      rw [map_zero,map_zero]
    exact Additive.ofMul.injective (hurewicz.injective (inj (e.trans z.symm)))
  intro sep
  choose f hf using readLoop_onto
  let k : {g : PiOne →* Group.Abelianization PiOne // readLoop.ker ≤ g.ker} :=
    ⟨Group.Abelianization.of,fun p hp => sep p ((invisible p).mp hp)⟩
  let g := Group.Abelianization.lift (readLoop.liftOfRightInverse f hf k)
  let back (x : H) := hurewicz (Additive.ofMul (g x.toMul))
  suffices Function.LeftInverse back readCycle from this.injective
  intro x
  obtain ⟨y,rfl⟩ := hurewicz.surjective x
  obtain ⟨p,hp⟩ := Group.Abelianization.surjective_of PiOne y.toMul
  rw [← show Additive.ofMul _ = y from congrArg Additive.ofMul hp,readCycle_loop]
  exact congrArg (fun b => hurewicz (Additive.ofMul b))
    (readLoop.liftOfRightInverse_comp_apply f hf k p)

def singularEquiv (h : HomologySeparation) : Integral ≃+ H :=
  AddEquiv.ofBijective readCycle ⟨injective_iff.mpr h,readCycle_onto⟩

theorem singularEquiv_spec (h : HomologySeparation) (x : Integral) :
    sigma (singularEquiv h x) = winds x ∧
    ∀ g : Perm, singularEquiv h (g • x) = push g (singularEquiv h x) :=
  ⟨readCycle_winds x,fun g => readCycle_natural g x⟩

end AEC.Earring

#print axioms AEC.Earring.coverage
#print axioms AEC.Earring.readLoop
#print axioms AEC.Earring.readCycle
#print axioms AEC.Earring.finite_projection
#print axioms AEC.Earring.read_realization
#print axioms AEC.Earring.readLoop_onto
#print axioms AEC.Earring.invisible
#print axioms AEC.Earring.loopQuotient
#print axioms AEC.Earring.presentation
#print axioms AEC.Earring.readCycle_onto
#print axioms AEC.Earring.cycleQuotient
#print axioms AEC.Earring.readCycle_natural
#print axioms AEC.Earring.readCycle_winds
#print axioms AEC.Earring.readCycle_loop
#print axioms AEC.Earring.HomologySeparation
#print axioms AEC.Earring.separation_implies
#print axioms AEC.Earring.injective_iff
#print axioms AEC.Earring.singularEquiv
#print axioms AEC.Earring.singularEquiv_spec
