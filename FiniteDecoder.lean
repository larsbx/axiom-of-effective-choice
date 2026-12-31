import Authorized

/-! Executable orbit representatives and certified decoding for finite actions. -/
set_option warningAsError true

namespace AEC.Decoder
open MulAction Authorized
universe u v w

/-- An ordered, exhaustive presentation. Duplicates do not affect coverage. -/
structure Listing (α : Type u) where
  items : List α
  covers : ∀ x, x ∈ items

namespace Listing
variable {α : Type u} (L : Listing α)

theorem any_iff (p : α → Bool) : L.items.any p = true ↔ ∃ x, p x = true := by
  rw [List.any_eq_true]
  exact ⟨by rintro ⟨x, _, h⟩; exact ⟨x, h⟩, by rintro ⟨x, h⟩; exact ⟨x, L.covers x, h⟩⟩

theorem all_iff (p : α → Bool) : L.items.all p = true ↔ ∀ x, p x = true := by
  rw [List.all_eq_true]
  exact ⟨fun h x => h x (L.covers x), fun h x _ => h x⟩

def pick (p : α → Bool) (h : ∃ x, p x = true) : {x // p x = true} :=
  match e : L.items.find? p with
  | some x => ⟨x, List.find?_some e⟩
  | none => False.elim (by
      obtain ⟨x, hx⟩ := h
      exact List.find?_eq_none.mp e x (L.covers x) hx)

theorem pick_congr {p q : α → Bool} {hp : ∃ a, p a = true} {hq : ∃ a, q a = true}
    (e : p = q) : (L.pick p hp).1 = (L.pick q hq).1 := by
  subst q
  rfl

end Listing

variable {G : Type u} [Group G] {M : Type w} [MulAction G M]
  {X : Type v}

/-- All data needed for search are supplied explicitly. -/
structure Data (G : Type u) (M : Type w) (X : Type v) where
  group : Listing G
  marks : Listing M
  outputs : Listing X

variable [DecidableEq M] (D : Data G M X)

def reaches (m y : M) : Bool := D.group.items.any fun g => decide (g • m = y)

theorem reaches_iff (m y : M) : reaches D m y = true ↔ ∃ g : G, g • m = y := by
  simp only [reaches, Listing.any_iff, decide_eq_true_eq]

def rep (m : M) : M :=
  (D.marks.pick (fun a => reaches D a m)
    ⟨m, (reaches_iff D m m).mpr ⟨1, one_smul G m⟩⟩).1

theorem rep_reaches (m : M) : reaches D (rep D m) m = true :=
  (D.marks.pick (fun a => reaches D a m)
    ⟨m, (reaches_iff D m m).mpr ⟨1, one_smul G m⟩⟩).2

theorem rep_invariant (g : G) (m : M) : rep D (g • m) = rep D m := by
  have e : (fun a => reaches D a (g • m)) = (fun a => reaches D a m) := by
    funext a
    apply Bool.eq_iff_iff.mpr
    rw [reaches_iff, reaches_iff]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨g⁻¹ * t, by rw [mul_smul, ht, inv_smul_smul]⟩
    · rintro ⟨t, ht⟩
      exact ⟨g * t, by rw [mul_smul, ht]⟩
  exact D.marks.pick_congr e

def mover (m : M) : {g : G // g • rep D m = m} :=
  let t := D.group.pick (fun g => decide (g • rep D m = m))
    (by simpa only [decide_eq_true_eq] using (reaches_iff D _ _).mp (rep_reaches D m))
  ⟨t.1, of_decide_eq_true t.2⟩

variable [MulAction G X] [DecidableEq X]

def safe (m : M) (x : X) : Bool :=
  D.group.items.all fun g => decide (g • m = m → g • x = x)

theorem safe_iff (m : M) (x : X) :
    safe D m x = true ↔ stabilizer G m ≤ stabilizer G x := by
  simp only [safe, Listing.all_iff, decide_eq_true_eq]
  exact ⟨fun h g hg => h g hg, fun h _ hg => h hg⟩

def usable (m : M) : Bool := D.outputs.items.any (safe D m)

theorem usable_iff (m : M) :
    usable D m = true ↔ ∃ x : X, stabilizer G m ≤ stabilizer G x := by
  simp only [usable, Listing.any_iff, safe_iff]

def test : Bool := D.marks.items.all (usable D)

theorem test_iff : test D = true ↔ Compatible G X M := by
  simp only [test, Listing.all_iff, usable_iff, Compatible]

def seed (h : Compatible G X M) (m : M) : {x : X // stabilizer G m ≤ stabilizer G x} :=
  let x := D.outputs.pick (safe D m) (by simpa only [safe_iff] using h m)
  ⟨x.1, (safe_iff D _ _).mp x.2⟩

def decode (h : Compatible G X M) (m : M) : X :=
  (mover D m).1 • (seed D h (rep D m)).1

theorem natural (h : Compatible G X M) (g : G) (m : M) :
    decode D h (g • m) = g • decode D h m := by
  unfold decode
  have eq := congrArg (fun a => (seed D h a).1) (rep_invariant D g m)
  rw [eq, ← mul_smul]
  apply transport G X (seed D h (rep D m)).2
  rw [mul_smul, (mover D m).2]
  exact (congrArg (fun a => (mover D (g • m)).1 • a) (rep_invariant D g m).symm).trans
    (mover D (g • m)).2

abbrev Certified (G : Type u) [Group G] (M : Type w) [MulAction G M]
    (X : Type v) [MulAction G X] :=
  {f : M → X // ∀ (g : G) m, f (g • m) = g • f m}

abbrev Blocker (G : Type u) [Group G] (M : Type w) [MulAction G M]
    (X : Type v) [MulAction G X] :=
  {m : M // ∀ x : X, ¬ stabilizer G m ≤ stabilizer G x}

omit [DecidableEq M] [DecidableEq X] in
theorem blocker_sound (m : Blocker G M X) :
    ¬ ∃ f : M → X, ∀ (g : G) a, f (g • a) = g • f a := by
  rintro ⟨f, hf⟩
  apply m.2 (f m.1)
  intro g hg
  rw [mem_stabilizer_iff, ← hf, mem_stabilizer_iff.mp hg]

/-- A single scan returns the first obstruction, or certifies every mark. -/
def synthesize : Except (Blocker G M X) (Certified G M X) :=
  match e : D.marks.items.find? (fun m => !usable D m) with
  | some m =>
    .error ⟨m, fun x hx => by
      have bad := List.find?_some e
      simp [(usable_iff D _).mpr ⟨x, hx⟩] at bad⟩
  | none =>
    let h : Compatible G X M := by
      intro m
      have hm := List.find?_eq_none.mp e m (D.marks.covers m)
      apply (usable_iff D m).mp
      simpa using hm
    .ok ⟨decode D h, natural D h⟩

theorem synthesis_iff :
    (∃ f, synthesize D = .ok f) ↔ ∃ f : M → X, ∀ (g : G) m, f (g • m) = g • f m := by
  constructor
  · rintro ⟨f, _⟩
    exact ⟨f.1, f.2⟩
  · intro h
    cases synthesize D with
    | ok f => exact ⟨f, rfl⟩
    | error m => exact (blocker_sound m h).elim

end AEC.Decoder

#print axioms AEC.Decoder.Listing
#print axioms AEC.Decoder.Listing.any_iff
#print axioms AEC.Decoder.Listing.all_iff
#print axioms AEC.Decoder.Listing.pick
#print axioms AEC.Decoder.Listing.pick_congr
#print axioms AEC.Decoder.Data
#print axioms AEC.Decoder.reaches
#print axioms AEC.Decoder.reaches_iff
#print axioms AEC.Decoder.rep
#print axioms AEC.Decoder.rep_reaches
#print axioms AEC.Decoder.rep_invariant
#print axioms AEC.Decoder.mover
#print axioms AEC.Decoder.safe
#print axioms AEC.Decoder.safe_iff
#print axioms AEC.Decoder.usable
#print axioms AEC.Decoder.usable_iff
#print axioms AEC.Decoder.test
#print axioms AEC.Decoder.test_iff
#print axioms AEC.Decoder.seed
#print axioms AEC.Decoder.decode
#print axioms AEC.Decoder.natural
#print axioms AEC.Decoder.Certified
#print axioms AEC.Decoder.Blocker
#print axioms AEC.Decoder.blocker_sound
#print axioms AEC.Decoder.synthesize
#print axioms AEC.Decoder.synthesis_iff
