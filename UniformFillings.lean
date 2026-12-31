import FiniteFillings
import Mathlib.Topology.UniformSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.OfCompactT2

/-! Compactness criterion for separation. No compatibility between different
levels is needed if each fixed coordinate has equicontinuous fillings. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Fillings
open Traversal unitInterval Filter Topology
local instance circleUniform : UniformSpace Circle := uniformSpaceOfCompactR1

def Controlled (D : ℕ → Disk) : Prop :=
  ∀ i : ℕ, Equicontinuous (fun n z => (D n z).val i)

theorem compatible_control {p : Loop} {D : ℕ → Disk} (h : ∀ n, Fills p n (D n))
    (c : ∀ m n, m ≤ n → Compatible D m n) : Controlled D := by
  intro i
  let f : Bool → Square → Circle := fun b z => if b then (D (i+1) z).val i else 0
  have hf : Equicontinuous f := equicontinuous_finite.mpr (by
    intro b
    cases b
    · exact continuous_const
    · exact (coord i).continuous.comp (D (i+1)).continuous)
  have eq : (fun (n : ℕ) z => (D n z).val i) = f ∘ (fun n => decide (i < n)) := by
    funext n z
    by_cases hi : i < n
    · have g := congrArg (fun x : Space => x.val i) (c (i+1) n hi z)
      simpa [front_apply,f,hi] using g
    · have g := congrArg (fun x : Space => x.val i) ((h n).supported z)
      simpa [front_apply,f,hi] using g.symm
  rw [eq]
  exact hf.comp _

def along : Filter ℕ := hyperfilter ℕ
local instance along_nonempty : along.NeBot := by unfold along; infer_instance

theorem pointwise (f : ℕ → Circle) : ∃ x, Tendsto f along (𝓝 x) :=
  ⟨_,((hyperfilter ℕ).map f).le_nhds_lim⟩

theorem limit_zero {a b : ℕ → Circle} {x y : Circle}
    (ha : Tendsto a along (𝓝 x)) (hb : Tendsto b along (𝓝 y))
    (dis : ∀ n, a n = 0 ∨ b n = 0) (hx : x ≠ 0) : y = 0 := by
  by_contra hy
  obtain ⟨n,hn,kn⟩ := ((ha.eventually (eventually_ne_nhds hx)).and
    (hb.eventually (eventually_ne_nhds hy))).exists
  exact (dis n).elim hn kn

theorem assemble {p : Loop} {D : ℕ → Disk} (h : ∀ n, Fills p n (D n))
    (hc : Controlled D) : based p = 1 := by
  choose x hx using fun (z : Square) (i : ℕ) => pointwise (fun n => (D n z).val i)
  have valid (z : Square) : ∃ i, ∀ j, j ≠ i → x z j = 0 := by
    by_cases hz : ∀ i, x z i = 0
    · exact ⟨0,fun j _ => hz j⟩
    push Not at hz
    obtain ⟨i,hi⟩ := hz
    refine ⟨i,fun j hj => limit_zero (hx z i) (hx z j) (fun n => ?_) hi⟩
    obtain ⟨k,hk⟩ := (D n z).property
    by_cases e : i = k
    · exact Or.inr (hk j (e ▸ hj))
    exact Or.inl (hk i e)
  let f : Square → Space := fun z => ⟨x z,valid z⟩
  have cont : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have ht : Tendsto (fun n z => (D n z).val i) along (𝓝 (fun z => x z i)) :=
      tendsto_pi_nhds.mpr (fun z => hx z i)
    exact ht.continuous_of_equicontinuous (hc i)
  have edge (z : Square) (v : Space)
      (hv : ∀ i n, i < n → (D n z).val i = v.val i) : f z = v := by
    apply Subtype.ext
    funext i
    have big : ∀ᶠ n in along, i < n :=
      (eventually_gt_atTop i).filter_mono Nat.hyperfilter_le_atTop
    exact tendsto_nhds_unique_of_eventuallyEq (hx z i) tendsto_const_nhds
      (big.mono (fun n hn => hv i n hn))
  apply (Path.Homotopic.Quotient.eq (p := p) (q := Path.refl origin)).mpr
  refine ⟨{ toContinuousMap := ⟨f,cont⟩
            map_zero_left := fun t => edge (0,t) (p t) ?_
            map_one_left := fun t => edge (1,t) origin ?_
            prop' := ?_ }⟩
  · intro i n hn
    rw [(h n).start,front_apply,ite_eq_left hn]
  · intro i n _
    rw [(h n).finish]
  · intro u t ht
    apply edge (u,t) (p t)
    intro i n _
    rcases ht with rfl|ht
    · rw [(h n).left,Path.source]
    · rw [show t = 1 from ht,(h n).right,Path.target]

theorem compatible_iff (p : Loop) :
    based p = 1 ↔ ∃ D : ℕ → Disk, (∀ n, Fills p n (D n)) ∧
      ∀ m n, m ≤ n → Compatible D m n :=
  ⟨project_global p,fun ⟨_,h,c⟩ => assemble h (compatible_control h c)⟩

theorem controlled_iff (p : Loop) :
    based p = 1 ↔ ∃ D : ℕ → Disk, (∀ n, Fills p n (D n)) ∧ Controlled D := by
  constructor
  · intro h
    obtain ⟨D,hd,c⟩ := project_global p h
    exact ⟨D,hd,compatible_control hd c⟩
  · exact fun ⟨_,hd,c⟩ => assemble hd c

theorem separation_iff :
    Separates ↔ ∀ p : Loop, readLoop (based p) = 1 →
      ∃ D : ℕ → Disk, (∀ n, Fills p n (D n)) ∧ Controlled D := by
  constructor
  · exact fun sep p h => (controlled_iff p).mp (sep _ ((invisible _).mp h))
  · intro h q hq
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective (x₀ := origin) (x₁ := origin) q
    exact (controlled_iff p).mpr (h p ((invisible _).mpr hq))

end AEC.Earring.Fillings

#print axioms AEC.Earring.Fillings.circleUniform
#print axioms AEC.Earring.Fillings.Controlled
#print axioms AEC.Earring.Fillings.compatible_control
#print axioms AEC.Earring.Fillings.along
#print axioms AEC.Earring.Fillings.along_nonempty
#print axioms AEC.Earring.Fillings.pointwise
#print axioms AEC.Earring.Fillings.limit_zero
#print axioms AEC.Earring.Fillings.assemble
#print axioms AEC.Earring.Fillings.compatible_iff
#print axioms AEC.Earring.Fillings.controlled_iff
#print axioms AEC.Earring.Fillings.separation_iff
