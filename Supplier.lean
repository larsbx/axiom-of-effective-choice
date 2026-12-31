import FiniteDecoder

/-! A trusted catalog and a snapshot of scoped, revocable supplier grants. -/
set_option warningAsError true

namespace AEC.Supplier
open Authorized Decoder
universe u v w

/-- The claimed sender, context and epoch in the supplied message. -/
structure Header where
  supplier : ℕ
  context : ℕ
  epoch : ℕ
  deriving DecidableEq

structure Grant (I : Type) where
  header : Header
  scheme : I
  deriving DecidableEq

/-- All fields here come from the verifier. Scope includes the problem instance.
The epoch identifies the current catalog and policy revision. -/
structure Snapshot (I : Type) where
  context : ℕ
  epoch : ℕ
  permitted : List I
  grants : List (Grant I)
  revoked : List (Grant I)

variable {I : Type} (R : Snapshot I) (sender : ℕ) (h : Header) (i : I)

/-- The caller authenticates sender independently of the claimed header. -/
def Authority : Prop :=
  h.supplier = sender ∧ h.context = R.context ∧ h.epoch = R.epoch ∧
  i ∈ R.permitted ∧ Grant.mk h i ∈ R.grants ∧ Grant.mk h i ∉ R.revoked

variable [DecidableEq I]

def check : Bool :=
  decide (h.supplier = sender) && decide (h.context = R.context) &&
  decide (h.epoch = R.epoch) && decide (i ∈ R.permitted) &&
  decide (Grant.mk h i ∈ R.grants) && !decide (Grant.mk h i ∈ R.revoked)

theorem check_iff : check R sender h i = true ↔ Authority R sender h i := by
  simp [check, Authority, and_assoc]

theorem revoke (hr : Grant.mk h i ∈ R.revoked) : check R sender h i = false := by
  simp [check, hr]

/-- Scheme identifiers resolve to trusted actions and typed marks. -/
structure Catalog (G : Type u) [Group G] (X : Type v) (I : Type) where
  scheme : I → Scheme.{u,w} G
  eqMark : ∀ i, DecidableEq (scheme i).Mark
  data : ∀ i, Data G (scheme i).Mark X

attribute [instance] Catalog.eqMark

variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
  (C : Catalog G X I)

inductive Result (M : Type w) (X : Type v) where
  | denied
  | blocked (counterexample : M)
  | selected (value : X)
  deriving DecidableEq

variable (m : (C.scheme i).Mark)

/-- Recheck the snapshot at use time, independently of any earlier plan. -/
def dispatch : Result (C.scheme i).Mark X :=
  if check R sender h i then
    match synthesize (C.data i) with
    | .error bad => .blocked bad.1
    | .ok f => .selected (f.1 m)
  else .denied

theorem denied_iff :
    dispatch R sender h i C m = .denied ↔ ¬ Authority R sender h i := by
  rw [← check_iff]
  unfold dispatch
  split
  · split <;> simp_all
  · simp_all

theorem selected_iff (x : X) :
    dispatch R sender h i C m = .selected x ↔
    Authority R sender h i ∧ ∃ f, synthesize (C.data i) = .ok f ∧ f.1 m = x := by
  rw [← check_iff]
  unfold dispatch
  split
  · cases synthesize (C.data i) <;> simp_all
  · simp_all

theorem complete :
    (∃ x, dispatch R sender h i C m = .selected x) ↔
    Authority R sender h i ∧
      ∃ f : (C.scheme i).Mark → X, ∀ (g : G) a, f (g • a) = g • f a := by
  rw [← synthesis_iff (C.data i)]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨ha, f, hf, _⟩ := (selected_iff R sender h i C m x).mp hx
    exact ⟨ha, f, hf⟩
  · rintro ⟨ha, f, hf⟩
    exact ⟨_, (selected_iff R sender h i C m _).mpr ⟨ha, f, hf, rfl⟩⟩

theorem equivariant {x : X} (hit : dispatch R sender h i C m = .selected x) (g : G) :
    dispatch R sender h i C (g • m) = .selected (g • x) := by
  obtain ⟨ha, f, hf, rfl⟩ := (selected_iff R sender h i C m x).mp hit
  exact (selected_iff R sender h i C _ _).mpr ⟨ha, f, hf, f.2 g m⟩

theorem blocked_sound {a : (C.scheme i).Mark} (bad : dispatch R sender h i C m = .blocked a) :
    Authority R sender h i ∧
    (∀ x : X, ¬ MulAction.stabilizer G a ≤ MulAction.stabilizer G x) ∧
    ¬ Compatible G X (C.scheme i).Mark := by
  unfold dispatch at bad
  split at bad
  · rename_i ok
    split at bad
    · rename_i b _
      cases bad
      refine ⟨(check_iff R sender h i).mp ok, b.2, ?_⟩
      rw [← decoder_iff]
      exact blocker_sound b
    · contradiction
  · contradiction

theorem blocked_iff :
    (∃ a, dispatch R sender h i C m = .blocked a) ↔
      Authority R sender h i ∧ ¬ Compatible G X (C.scheme i).Mark := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨ok, _, no⟩ := blocked_sound R sender h i C m ha
    exact ⟨ok, no⟩
  · rintro ⟨ok, no⟩
    cases e : dispatch R sender h i C m with
    | denied => exact ((denied_iff R sender h i C m).mp e ok).elim
    | blocked a => exact ⟨a, rfl⟩
    | selected x =>
      have hit := (complete R sender h i C m).mp ⟨x, e⟩
      exact (no ((decoder_iff G X _).mp hit.2)).elim

theorem revoked_denied (hr : Grant.mk h i ∈ R.revoked) :
    dispatch R sender h i C m = .denied := by
  simp [dispatch, revoke R sender h i hr]

/-- The exact #11 policy visible to this sender under the current snapshot. -/
def policy : Set (Scheme G) := {S | ∃ j, Authority R sender h j ∧ C.scheme j = S}

omit [DecidableEq I] [MulAction G X] [DecidableEq X] in
theorem card_marks :
    (C.data i).marks.items.toFinset.card = Nat.card (C.scheme i).Mark := by
  have e : ((C.data i).marks.items.toFinset : Set (C.scheme i).Mark) = Set.univ := by
    ext a
    simp [(C.data i).marks.covers a]
  rw [← Set.ncard_coe_finset, e, Set.ncard_univ]

def ready (b : ℕ) : Bool :=
  check R sender h i &&
    decide (Nat.clog 2 (C.data i).marks.items.toFinset.card ≤ b) && test (C.data i)

theorem ready_iff (b : ℕ) : ready R sender h i C b = true ↔
    Authority R sender h i ∧ Nat.card (C.scheme i).Mark ≤ 2^b ∧
      Compatible G X (C.scheme i).Mark := by
  simp only [ready, Bool.and_eq_true, check_iff, decide_eq_true_eq, card_marks,
    Nat.clog_le_iff_le_pow (by decide : 1 < 2), test_iff, and_assoc]

/-- Pick an authorized scheme before receiving a mark. -/
def plan (b : ℕ) : Option I := R.permitted.find? fun j => ready R sender h j C b

theorem plan_sound {b : ℕ} (hit : plan R sender h C b = some i) :
    Authority R sender h i ∧ Nat.card (C.scheme i).Mark ≤ 2^b ∧
      ∀ a : (C.scheme i).Mark, ∃ x, dispatch R sender h i C a = .selected x := by
  obtain ⟨ha, hw, hc⟩ :=
    (ready_iff R sender h i C b).mp (List.find?_some (p := fun j => ready R sender h j C b) hit)
  exact ⟨ha, hw, fun a => (complete R sender h i C a).mpr
    ⟨ha, (decoder_iff G X _).mpr hc⟩⟩

theorem plan_iff (b : ℕ) : (plan R sender h C b).isSome = true ↔
    Fits X (policy R sender h C) b := by
  rw [plan, List.find?_isSome, fits_iff]
  constructor
  · rintro ⟨j, _, hj⟩
    obtain ⟨ha, hw, hc⟩ := (ready_iff R sender h j C b).mp hj
    exact ⟨_, ⟨j, ha, rfl⟩, hw, (decoder_iff G X _).mpr hc⟩
  · rintro ⟨_, ⟨j, ha, rfl⟩, hw, f⟩
    exact ⟨j, ha.2.2.2.1, (ready_iff R sender h j C b).mpr
      ⟨ha, hw, (decoder_iff G X _).mp f⟩⟩

theorem certified_sound {P : Problem} {a : P.Input}
    [MulAction G (Symmetry.Fiber P a)] [DecidableEq (Symmetry.Fiber P a)]
    (K : Catalog G (Symmetry.Fiber P a) I) (mark : (K.scheme i).Mark)
    {x : Symmetry.Fiber P a} (hit : dispatch R sender h i K mark = .selected x) :
    Authority R sender h i ∧ ValidAt P a x.1 :=
  ⟨((selected_iff R sender h i K mark x).mp hit).1, x.2.sound⟩

end AEC.Supplier

#print axioms AEC.Supplier.Header
#print axioms AEC.Supplier.Grant
#print axioms AEC.Supplier.Snapshot
#print axioms AEC.Supplier.Authority
#print axioms AEC.Supplier.check
#print axioms AEC.Supplier.check_iff
#print axioms AEC.Supplier.revoke
#print axioms AEC.Supplier.Catalog
#print axioms AEC.Supplier.Result
#print axioms AEC.Supplier.dispatch
#print axioms AEC.Supplier.denied_iff
#print axioms AEC.Supplier.selected_iff
#print axioms AEC.Supplier.complete
#print axioms AEC.Supplier.equivariant
#print axioms AEC.Supplier.blocked_sound
#print axioms AEC.Supplier.blocked_iff
#print axioms AEC.Supplier.revoked_denied
#print axioms AEC.Supplier.policy
#print axioms AEC.Supplier.card_marks
#print axioms AEC.Supplier.ready
#print axioms AEC.Supplier.ready_iff
#print axioms AEC.Supplier.plan
#print axioms AEC.Supplier.plan_sound
#print axioms AEC.Supplier.plan_iff
#print axioms AEC.Supplier.certified_sound
