import CardinalInformation
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.ZMod.Basic

/-! Infinite comparison matrices. Over two elements, finite row span is
equivalent to finitely many distinct rows. We use the latter directly. -/
set_option warningAsError true
namespace AEC.Wild
open Filter Cardinal MulAction Information
abbrev Bit := ZMod 2
abbrev Table := ℕ → ℕ → Bit
abbrev Perm := Equiv.Perm ℕ

/-- Infinite Ramsey for pairs, constructed by shrinking large sets. -/
theorem homogeneous (a : Table) :
    ∃ (r : ℕ → ℕ) (c : Bit), StrictMono r ∧ ∀ i j, i < j → a (r i) (r j) = c := by
  let u := hyperfilter ℕ
  have dominant (f : ℕ → Bit) : ∃ c, ∀ᶠ n in (u : Filter ℕ), f n = c :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun n => ⟨f n, rfl⟩)
  choose color hcolor using fun i => dominant (a i)
  obtain ⟨c, hc⟩ := dominant color
  let Large := {s : Set ℕ // s ∈ u}
  have pick (s : Large) : ∃ i, i ∈ s.val ∧ color i = c :=
    (Eventually.and (show ∀ᶠ i in (u : Filter ℕ), i ∈ s.val from s.property) hc).exists
  choose head hhead using pick
  have tail (s : Large) : ∃ t : Large, ∀ j ∈ t.val,
      j ∈ s.val ∧ head s < j ∧ a (head s) j = c := by
    have big := (eventually_gt_atTop (head s)).filter_mono
      (show (u : Filter ℕ) ≤ atTop from Nat.hyperfilter_le_atTop)
    have col := hcolor (head s)
    rw [(hhead s).2] at col
    have hs : ∀ᶠ i in (u : Filter ℕ), i ∈ s.val := s.property
    exact ⟨⟨_, hs.and (big.and col)⟩, fun _ hj => hj⟩
  choose next hnext using tail
  let sets : ℕ → Large := Nat.rec ⟨Set.univ, univ_mem⟩ (fun _ s => next s)
  have later (i j : ℕ) (h : i ≤ j) : head (sets j) ∈ (sets i).val := by
    induction h using Nat.decreasingInduction with
    | self => exact (hhead _).1
    | of_succ i _ ih => exact (hnext (sets i) _ ih).1
  have pair (i j : ℕ) (h : i < j) := (hnext (sets i) _ (later (i+1) j h)).2
  exact ⟨fun n => head (sets n), c, fun i j h => (pair i j h).1,
    fun i j h => (pair i j h).2⟩

def index (p : ℕ × Bool) : ℕ := 2 * p.1 + if p.2 then 1 else 0

theorem index_inj : Function.Injective index := by
  rintro ⟨i, b⟩ ⟨j, d⟩ h
  cases b <;> cases d <;> simp [index] at * <;> omega

theorem before {i j : ℕ} (h : i < j) (b d : Bool) : index (i,b) < index (j,d) := by
  cases b <;> cases d <;> simp [index] <;> omega

def flip (s : ℕ → Bool) (p : ℕ × Bool) : ℕ × Bool :=
  (p.1, if s (Nat.unpair p.1).1 then !p.2 else p.2)

theorem invol (s : ℕ → Bool) : Function.Involutive (flip s) := by
  rintro ⟨i,b⟩
  simp [flip]
  split <;> simp_all

theorem switches (r : ℕ → ℕ) (hr : StrictMono r) :
    ∃ g : (ℕ → Bool) → Perm, ∀ s p,
      g s (r (index p)) = r (index (flip s p)) := by
  classical
  let e := Equiv.ofInjective (r ∘ index) (hr.injective.comp index_inj)
  exact ⟨fun s => (Function.Involutive.toPerm _ (invol s)).extendDomain e,
    fun s p => Equiv.Perm.extendDomain_apply_image _ e p⟩

def readAt (a : Table) (g : Perm) : Table := fun i j => a (g i) (g j)

def Tournament (a : Table) : Prop := ∀ i j, i ≠ j → a i j ≠ a j i

/-- Distinct streams disagree in infinitely many independent two-by-two blocks. -/
theorem separated (a : Table) (ha : Tournament a) :
    ∃ g : (ℕ → Bool) → Perm, ∀ s t,
      (Set.range (readAt a (g s) - readAt a (g t))).Finite → s = t := by
  obtain ⟨r, c, hr, hc⟩ := homogeneous a
  obtain ⟨g, hg⟩ := switches r hr
  let v (i : ℕ) (b : Bool) := r (index (i,b))
  have forward (s : ℕ → Bool) (i j : ℕ) (h : i < j) :
      readAt a (g s) (v i false) (v j true) = c := by
    unfold readAt v
    rw [hg, hg]
    exact hc _ _ (before h _ _)
  refine ⟨g, fun s t h => ?_⟩
  funext k
  by_contra ne
  let d := readAt a (g s) - readAt a (g t)
  have diag (n : ℕ) : d (v (Nat.pair k n) false) (v (Nat.pair k n) true) ≠ 0 := by
    have hn := ha (v (Nat.pair k n) false) (v (Nat.pair k n) true)
      (fun e => Bool.false_ne_true (congrArg Prod.snd (index_inj (hr.injective e))))
    simp only [d, Pi.sub_apply, sub_ne_zero, readAt, v, hg, flip, Nat.unpair_pair]
    cases hs : s k <;> cases ht : t k <;> simp [hs, ht] at ne ⊢
    · exact hn
    · exact Ne.symm hn
  have diff (i j : ℕ) (lt : Nat.pair k i < Nat.pair k j) :
      d (v (Nat.pair k i) false) ≠ d (v (Nat.pair k j) false) := by
    intro e
    apply diag j
    rw [← e]
    simp only [d, Pi.sub_apply, forward _ _ _ lt, sub_self]
  apply Set.infinite_range_of_injective (f := fun n => d (v (Nat.pair k n) false)) _
    (h.subset fun n ⟨i, hi⟩ => ⟨_, hi⟩)
  intro i j e
  rcases lt_trichotomy (Nat.pair k i) (Nat.pair k j) with lt | eq | gt
  · exact (diff i j lt e).elim
  · simpa using congrArg Nat.unpair eq
  · exact (diff j i gt e.symm).elim

end AEC.Wild

#print axioms AEC.Wild.Bit
#print axioms AEC.Wild.Table
#print axioms AEC.Wild.Perm
#print axioms AEC.Wild.homogeneous
#print axioms AEC.Wild.index
#print axioms AEC.Wild.index_inj
#print axioms AEC.Wild.before
#print axioms AEC.Wild.flip
#print axioms AEC.Wild.invol
#print axioms AEC.Wild.switches
#print axioms AEC.Wild.readAt
#print axioms AEC.Wild.Tournament
#print axioms AEC.Wild.separated
