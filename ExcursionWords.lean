import Excursions

/-! Each visit contributes a fixed finite list on its own circle, independent
of which other circles are retained. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Excursions
open Wild Traversal Bouquet unitInterval Set
attribute [local instance] Bouquet.onePos

theorem circle_detects (i : ℕ) {p q : PiOne} (h : integer i p = integer i q) :
    retract {i} p = retract {i} q := by
  have e : circleClass i p = circleClass i q :=
    (AddCircle.windingNumberIso (0 : Circle)).injective h
  let f : C(Circle,Space) := ⟨axis i,axis_cont i⟩
  have z : origin = f 0 := Subtype.ext (by funext j; simp [f,origin,axis])
  let includeAxis (u : FundamentalGroup Circle 0) : PiOne :=
    (Path.Homotopic.Quotient.map u.asHom f).cast z z
  have factor (u : PiOne) : includeAxis (circleClass i u) = retract {i} u := by
    obtain ⟨l,rfl⟩ := Path.Homotopic.Quotient.mk_surjective (x₀ := origin) (x₁ := origin) u
    apply congrArg (Path.Homotopic.Quotient.mk (x₀ := origin) (x₁ := origin))
    apply Path.ext
    funext t
    apply Subtype.ext
    funext j
    change (if j = i then (l t).val i else 0) =
      (if j ∈ ({i} : Alphabet) then (l t).val j else 0)
    by_cases hj : j = i <;> simp [hj]
  rw [← factor,← factor,e]

theorem one_circle (i : ℕ) (p : PiOne) :
    ∃ l : Letters, (∀ x ∈ l, x.1 = i) ∧ interpret (FreeGroup.mk l) = retract {i} p := by
  let n := (integer i p).toAdd
  have ht : integer i (based (turn i)) = Multiplicative.ofAdd (1 : ℤ) := by
    have hh := turn_self i
    rw [wind_trace] at hh
    exact congrArg Multiplicative.ofAdd hh
  have eq : integer i (interpret (FreeGroup.of i ^ n)) = integer i p := by
    rw [map_zpow,map_zpow,interpret,FreeGroup.lift_apply_of,ht]
    apply Multiplicative.toAdd.injective
    simp [n]
  obtain ⟨l,hl⟩ := Quot.exists_rep (FreeGroup.of i ^ n)
  change FreeGroup.mk l = _ at hl
  refine ⟨l.filter (keep {i}),?_,?_⟩
  · exact fun x hx => by simpa [keep] using (List.mem_filter.mp hx).2
  · rw [← restrict_list,hl]
    exact circle_detects i eq

variable {p : Loop}
def Visit.loop (e : Visit p) := slice p e.start e.stop

theorem Visit.silent (e : Visit p) (j : ℕ) (h : j ≠ e.i) : Silent j e.loop := by
  intro t
  obtain ⟨u,⟨hu,hv⟩,he⟩ := in_slice p e.start e.stop e.lt.le t
  unfold Visit.loop
  rw [← he]
  rcases hu.eq_or_lt with rfl' | l
  · rw [← rfl',e.start]; rfl
  rcases hv.eq_or_lt with rfl' | r
  · rw [rfl',e.stop]; rfl
  exact of_not_not fun ne => h (unique_axis ne (e.active u ⟨l,r⟩))

theorem Visit.fixed (e : Visit p) {s : Alphabet} (hi : e.i ∈ s) :
    retract s (based e.loop) = based e.loop := by
  apply congrArg (Path.Homotopic.Quotient.mk (x₀ := origin) (x₁ := origin))
  apply Path.ext
  funext t
  apply Subtype.ext
  funext j
  change (if j ∈ s then (e.loop t).val j else 0) = _
  split
  · rfl
  · rename_i hn
    exact (e.silent j (fun h => hn (h.symm ▸ hi)) t).symm

def Visit.letters (e : Visit p) : Letters := (one_circle e.i (based e.loop)).choose

theorem Visit.read (e : Visit p) {s : Alphabet} (hi : e.i ∈ s) :
    retract s (based e.loop) = interpret (FreeGroup.mk e.letters) := by
  rw [e.fixed hi]
  exact (e.fixed (Finset.mem_singleton_self e.i)).symm.trans
    (one_circle e.i (based e.loop)).choose_spec.2.symm

theorem Visit.erase (e : Visit p) {s : Alphabet} (hi : e.i ∉ s) :
    e.letters.filter (keep s) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  have h := (one_circle e.i (based e.loop)).choose_spec.1 x hx
  simp [keep,h,hi]

end AEC.Earring.Excursions

#print axioms AEC.Earring.Excursions.circle_detects
#print axioms AEC.Earring.Excursions.one_circle
#print axioms AEC.Earring.Excursions.Visit.loop
#print axioms AEC.Earring.Excursions.Visit.silent
#print axioms AEC.Earring.Excursions.Visit.fixed
#print axioms AEC.Earring.Excursions.Visit.letters
#print axioms AEC.Earring.Excursions.Visit.read
#print axioms AEC.Earring.Excursions.Visit.erase
