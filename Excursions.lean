import FiniteFreeness
import Mathlib.Topology.Subpath

/-! Maximal intervals off the origin. For each fixed circle only finitely
many such intervals are needed to cover all visits to its halfway point. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Excursions
open Wild Traversal Bouquet Set unitInterval
open scoped Classical
local instance hausdorff : T2Space Space :=
  inferInstanceAs (T2Space {x : ℕ → Circle // ∃ i : ℕ, ∀ j, j ≠ i → x j = 0})

def slice (p : Loop) {a b : I} (ha : p a = origin) (hb : p b = origin) : Loop :=
  (p.subpath a b).cast ha.symm hb.symm

theorem whole (p : Loop) : slice p p.source p.target = p := by
  apply Path.ext
  funext t
  change p.subpath 0 1 t = p t
  rw [Path.subpath_zero_one]; rfl

theorem splice (p : Loop) {a b c : I} (ha : p a = origin) (hb : p b = origin)
    (hc : p c = origin) :
    based (slice p ha hc) = based (slice p ha hb) * based (slice p hb hc) := by
  rw [← join_based]
  have h : ((p.subpath a b).trans (p.subpath b c)).Homotopic (p.subpath a c) :=
    ⟨Path.Homotopy.subpathTransSubpath p a b c⟩
  have e : ((p.subpath a b).trans (p.subpath b c)).cast ha.symm hc.symm =
      (slice p ha hb).trans (slice p hb hc) := by
    apply Path.ext; funext t
    simp only [slice,Path.cast_coe,Path.trans_apply]
  have k := h.pathCast ha.symm hc.symm
  rw [e] at k
  exact (Path.Homotopic.Quotient.eq.mpr k).symm

theorem in_slice (p : Loop) {a b : I} (ha : p a = origin) (hb : p b = origin)
    (h : a ≤ b) (t : I) : ∃ u ∈ Icc a b, p u = slice p ha hb t := by
  have k : p.subpath a b t ∈ range (p.subpath a b) := ⟨t,rfl⟩
  rw [Path.range_subpath_of_le p a b h] at k
  exact k

structure Visit (p : Loop) where
  i : ℕ
  a : I
  b : I
  lt : a < b
  start : p a = origin
  stop : p b = origin
  active : ∀ t ∈ Ioo a b, (p t).val i ≠ 0

variable {p : Loop}

theorem Visit.away (e : Visit p) {u : I} (hu : p u = origin) (h : u ∈ Ioo e.a e.b) :
    False := e.active u h (by rw [hu]; rfl)

theorem stays {a b t : I} (ht : t ∈ Ioo a b)
    (h : ∀ u ∈ Ioo a b, p u ≠ origin) {i : ℕ} (hi : (p t).val i ≠ 0) :
    ∀ u ∈ Ioo a b, (p u).val i ≠ 0 := by
  let d := fun j : ℕ => {u : I | (p u).val j ≠ 0}
  have op (j : ℕ) : IsOpen (d j) :=
    isOpen_ne_fun ((coord j).continuous.comp p.continuous) continuous_const
  let v := ⋃ j : {j : ℕ // j ≠ i}, d j.val
  have hv : IsOpen v := isOpen_iUnion fun j => op j.val
  have dis : Disjoint (d i) v := by
    apply Set.disjoint_left.mpr
    intro u hu k
    obtain ⟨j,hj⟩ := mem_iUnion.mp k
    exact j.property (unique_axis hj hu)
  have cov : Ioo a b ⊆ d i ∪ v := by
    intro u hu
    by_cases k : u ∈ d i
    · exact Or.inl k
    right
    by_contra hn
    apply h u hu
    apply Subtype.ext; funext j
    by_cases e : j = i
    · subst j; exact of_not_not k
    exact of_not_not (fun ne => hn (mem_iUnion.mpr ⟨⟨j,e⟩,ne⟩))
  rcases isPreconnected_Ioo.subset_or_subset (op i) hv dis cov with sub | sub
  · exact fun _ hu => sub hu
  · exact (Set.disjoint_left.mp dis hi (sub ht)).elim

theorem around (p : Loop) (i : ℕ) (t : I) (hi : (p t).val i = half) :
    ∃ e : Visit p, e.i = i ∧ t ∈ Ioo e.a e.b := by
  have hn : (p t).val i ≠ 0 := hi.symm ▸ half_ne
  have ht : p t ≠ origin := by intro k; exact hn (by rw [k]; rfl)
  have cl : IsClosed {u : I | p u = origin} := isClosed_eq p.continuous continuous_const
  obtain ⟨a,⟨⟨_,ha⟩,ea⟩,la⟩ := (isCompact_Icc.inter_right cl).exists_isGreatest
    (show (Icc (0 : I) t ∩ {u | p u = origin}).Nonempty from ⟨0,⟨le_rfl,unitInterval.nonneg t⟩,p.source⟩)
  obtain ⟨b,⟨⟨hb,_⟩,eb⟩,lb⟩ := (isCompact_Icc.inter_right cl).exists_isLeast
    (show (Icc t (1 : I) ∩ {u | p u = origin}).Nonempty from ⟨1,⟨unitInterval.le_one t,le_rfl⟩,p.target⟩)
  have l := ha.lt_of_ne (fun e => ht (e ▸ (show p a = origin from ea)))
  have r := hb.lt_of_ne (fun e => ht (e.symm ▸ (show p b = origin from eb)))
  refine ⟨⟨i,a,b,l.trans r,ea,eb,stays ⟨l,r⟩ ?_ hn⟩,rfl,l,r⟩
  intro u hu e
  rcases le_total u t with k|k
  · exact hu.1.not_ge (la ⟨⟨unitInterval.nonneg u,k⟩,e⟩)
  · exact hu.2.not_ge (lb ⟨⟨k,unitInterval.le_one u⟩,e⟩)

theorem finite_visits (p : Loop) (i : ℕ) :
    ∃ F : Finset (Visit p), (∀ e ∈ F, e.i = i) ∧
      ∀ t : I, (p t).val i = half → ∃ e ∈ F, t ∈ Ioo e.a e.b := by
  have compact : IsCompact {t | (p t).val i = half} :=
    (isClosed_eq ((coord i).continuous.comp p.continuous) continuous_const).isCompact
  obtain ⟨F,hF,fin,cov⟩ := compact.elim_finite_subcover_image
    (b := {e : Visit p | e.i = i}) (c := fun e => Ioo e.a e.b) (fun _ _ => isOpen_Ioo)
    (by intro t ht; obtain ⟨e,he,k⟩ := around p i t ht; exact mem_iUnion₂.mpr ⟨e,he,k⟩)
  refine ⟨fin.toFinset,fun e he => hF (fin.mem_toFinset.mp he),?_⟩
  intro t ht
  obtain ⟨e,he,hu⟩ := mem_iUnion₂.mp (cov ht)
  exact ⟨e,fin.mem_toFinset.mpr he,hu⟩

end AEC.Earring.Excursions

#print axioms AEC.Earring.Excursions.hausdorff
#print axioms AEC.Earring.Excursions.slice
#print axioms AEC.Earring.Excursions.whole
#print axioms AEC.Earring.Excursions.splice
#print axioms AEC.Earring.Excursions.in_slice
#print axioms AEC.Earring.Excursions.Visit
#print axioms AEC.Earring.Excursions.Visit.away
#print axioms AEC.Earring.Excursions.stays
#print axioms AEC.Earring.Excursions.around
#print axioms AEC.Earring.Excursions.finite_visits
