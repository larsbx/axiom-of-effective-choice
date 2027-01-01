import PlanarCircles
import EarringSpace

/-! A compact parameter space for all circles at once. Its fiber over
the product origin includes the whole circle at the extra point ∞. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Planar
open scoped OnePoint Classical

local instance hausdorff : T2Space Space :=
  inferInstanceAs (T2Space {x : ℕ → Circle // ∃ i : ℕ, ∀ j, j ≠ i → x j = 0})

theorem axis_zero (i : ℕ) : axis i 0 = origin := by
  apply Subtype.ext
  funext j
  simp [axis,origin]

theorem axis_cover (x : Space) : ∃ i, axis i (x.val i) = x := by
  obtain ⟨i,h⟩ := x.property
  refine ⟨i,Subtype.ext ?_⟩
  funext j
  by_cases e : j = i
  · subst j; simp [axis]
  · simp [axis,e,h j e]

abbrev Parameters := OnePoint ℕ × Circle
def cover (p : Parameters) : Space := p.1.elim origin (fun i => axis i p.2)

theorem cover_onto : Function.Surjective cover := by
  intro x
  obtain ⟨i,h⟩ := axis_cover x
  exact ⟨(i,x.val i),h⟩

theorem cover_coord (p : Parameters) (j : ℕ) :
    (cover p).val j = if p.1 = (j : OnePoint ℕ) then p.2 else 0 := by
  rcases p with ⟨k,t⟩
  cases k with
  | infty =>
    change (0 : Circle) = if (∞ : OnePoint ℕ) = (j : OnePoint ℕ) then t else 0
    simp
  | coe i =>
    change (if j = i then t else 0) = if (i : OnePoint ℕ) = (j : OnePoint ℕ) then t else 0
    simp [eq_comm]

theorem isolated (j : ℕ) : IsClopen ({(j : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
  refine ⟨isClosed_singleton,?_⟩
  rw [OnePoint.isOpen_iff_of_notMem (by simp)]
  exact isOpen_discrete _

theorem cover_cont : Continuous cover := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  change Continuous (fun p : Parameters => (cover p).val j)
  simp only [cover_coord]
  apply Continuous.if _ continuous_snd continuous_const
  intro p hp
  have h : IsClopen {q : Parameters | q.1 = (j : OnePoint ℕ)} :=
    (isolated j).preimage continuous_fst
  rw [h.frontier_eq] at hp
  exact hp.elim

theorem quotient : Topology.IsQuotientMap cover :=
  cover_cont.isClosedMap.isQuotientMap cover_cont cover_onto

theorem compact : CompactSpace Space := cover_onto.compactSpace cover_cont

def rim (i : ℕ) (t : Circle) : Plane := ⟨param i t,i,param_mem i t⟩
def base : Plane := rim 0 0

theorem base_zero : base.val = 0 := param_zero 0

theorem rim_zero (i : ℕ) : rim i 0 = base :=
  Subtype.ext ((param_zero i).trans base_zero.symm)

theorem rim_cover (z : Plane) : ∃ i t, rim i t = z := by
  obtain ⟨i,h⟩ := z.property
  obtain ⟨t,ht⟩ := param_onto h
  exact ⟨i,t,Subtype.ext ht⟩

def draw (x : Space) : Plane :=
  let i := (axis_cover x).choose
  rim i (x.val i)

theorem draw_axis (i : ℕ) (t : Circle) : draw (axis i t) = rim i t := by
  let j := (axis_cover (axis i t)).choose
  have h : axis j ((axis i t).val j) = axis i t := (axis_cover _).choose_spec
  change rim j ((axis i t).val j) = _
  by_cases e : j = i
  · rw [e]; simp [axis]
  have ht := congrArg (fun x : Space => x.val i) h
  have hz : t = 0 := by simpa [axis,Ne.symm e] using ht.symm
  rw [hz,axis_zero]
  exact (rim_zero j).trans (rim_zero i).symm

theorem draw_origin : draw origin = base := by
  rw [← axis_zero 0,draw_axis,rim_zero]

theorem draw_cover (p : Parameters) :
    (draw (cover p)).val = (scale p.1 : ℂ) - (scale p.1 : ℂ) * (p.2.toCircle : ℂ) := by
  rcases p with ⟨k,t⟩
  cases k with
  | infty =>
    change (draw origin).val = ((0 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) * (t.toCircle : ℂ)
    simp [draw_origin,base_zero]
  | coe i =>
    change (draw (axis i t)).val = param i t
    rw [draw_axis]
    rfl

theorem draw_cont : Continuous draw := by
  apply quotient.continuous_iff.mpr
  apply Continuous.subtype_mk
  change Continuous (fun p : Parameters => (draw (cover p)).val)
  simp only [draw_cover]
  have hc : Continuous (fun p : Parameters => (p.2.toCircle : ℂ)) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd)
  fun_prop

theorem draw_bijective : Function.Bijective draw := by
  constructor
  · intro x y
    obtain ⟨i,hi⟩ := axis_cover x
    obtain ⟨j,hj⟩ := axis_cover y
    rw [← hi,← hj,draw_axis,draw_axis]
    intro h
    have e : param i (x.val i) = param j (y.val j) := congrArg Subtype.val h
    by_cases he : i = j
    · subst j; rw [param_injective i e]
    have hz := tangent (param_mem i (x.val i)) (e.symm ▸ param_mem j (y.val j)) he
    have a := param_injective i (hz.trans (param_zero i).symm)
    have b := param_injective j (e.symm.trans (hz.trans (param_zero j).symm))
    rw [a,b,axis_zero,axis_zero]
  · intro z
    obtain ⟨i,t,rfl⟩ := rim_cover z
    exact ⟨axis i t,draw_axis i t⟩

def homeo : Space ≃ₜ Plane :=
  let _ := compact
  (Equiv.ofBijective draw draw_bijective).toHomeomorphOfContinuousClosed
    draw_cont draw_cont.isClosedMap

theorem homeo_axis (i : ℕ) (t : Circle) : homeo (axis i t) = rim i t := draw_axis i t

theorem homeo_origin : homeo origin = base := draw_origin

end AEC.Earring.Planar

#print axioms AEC.Earring.Planar.hausdorff
#print axioms AEC.Earring.Planar.axis_zero
#print axioms AEC.Earring.Planar.axis_cover
#print axioms AEC.Earring.Planar.Parameters
#print axioms AEC.Earring.Planar.cover
#print axioms AEC.Earring.Planar.cover_onto
#print axioms AEC.Earring.Planar.cover_coord
#print axioms AEC.Earring.Planar.isolated
#print axioms AEC.Earring.Planar.cover_cont
#print axioms AEC.Earring.Planar.quotient
#print axioms AEC.Earring.Planar.compact
#print axioms AEC.Earring.Planar.rim
#print axioms AEC.Earring.Planar.base
#print axioms AEC.Earring.Planar.base_zero
#print axioms AEC.Earring.Planar.rim_zero
#print axioms AEC.Earring.Planar.rim_cover
#print axioms AEC.Earring.Planar.draw
#print axioms AEC.Earring.Planar.draw_axis
#print axioms AEC.Earring.Planar.draw_origin
#print axioms AEC.Earring.Planar.draw_cover
#print axioms AEC.Earring.Planar.draw_cont
#print axioms AEC.Earring.Planar.draw_bijective
#print axioms AEC.Earring.Planar.homeo
#print axioms AEC.Earring.Planar.homeo_axis
#print axioms AEC.Earring.Planar.homeo_origin
