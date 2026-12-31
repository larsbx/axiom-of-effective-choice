import Supplier

/-! Kernel-reduced examples with actual accepted AEC witness–certificate pairs. -/
set_option warningAsError true

namespace AEC.Supplier.Controls
open Symmetry Authorized Decoder

inductive Flip where
  | keep
  | swap
  deriving DecidableEq

open Flip

instance flipGroup : Group Flip where
  one := keep
  mul a b := match a, b with
    | keep, x => x
    | swap, keep => swap
    | swap, swap => keep
  inv a := a
  one_mul _ := rfl
  mul_one a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

abbrev Pair := Fiber boolEvidenceProblem ⟨(), trivial⟩
def pair (b : Bool) : Pair := ⟨(), ⟨b, rfl⟩⟩

def readEvidence (x : Pair) : Bool := x.2.evidence

theorem pair_roundtrip (x : Pair) : pair (readEvidence x) = x := by
  obtain ⟨⟨⟩, ⟨b, _⟩⟩ := x
  rfl

instance pairEq : DecidableEq Pair := fun x y =>
  if h : readEvidence x = readEvidence y then
    isTrue (by rw [← pair_roundtrip x, ← pair_roundtrip y, h])
  else isFalse (fun e => h (congrArg readEvidence e))

instance pairAction : MulAction Flip Pair where
  smul g x := match g with
    | keep => x
    | swap => pair (!readEvidence x)
  one_smul _ := rfl
  mul_smul g h x := by
    obtain ⟨⟨⟩, ⟨b, _⟩⟩ := x
    change Bool at b
    cases g <;> cases h <;> cases b <;> rfl

abbrev Mark := Bool × Bool

/-- Two orbits of size two in the working scheme. When restricted, the
second row is fixed pointwise. Both schemes have the same four marks. -/
@[instance_reducible] def action (restricted : Bool) : MulAction Flip Mark where
  smul g x := match g with
    | keep => x
    | swap => if restricted && x.1 then x else (x.1, !x.2)
  one_smul _ := rfl
  mul_smul g h x := by
    obtain ⟨a, b⟩ := x
    cases restricted <;> cases g <;> cases h <;> cases a <;> cases b <;> rfl

def scheme (i : Bool) : Scheme Flip := ⟨Mark, action i, inferInstance, inferInstance⟩

/-- The duplicate mark tests that planning counts distinct values. -/
def catalog : Catalog Flip Pair Bool where
  scheme := scheme
  eqMark _ := inferInstanceAs (DecidableEq Mark)
  data _ := {
    group := ⟨[keep, swap], by intro g; cases g <;> simp⟩
    marks := (show Listing Mark from
      ⟨[(false,false), (false,true), (true,true), (true,false), (false,false)], by
        rintro ⟨a,b⟩; cases a <;> cases b <;> simp⟩)
    outputs := ⟨[pair false, pair true], by
      intro x
      rw [← pair_roundtrip x]
      cases readEvidence x <;> simp⟩ }

def message : Header := ⟨7, 42, 3⟩
def live : Snapshot Bool :=
  ⟨42, 3, [true, false], [⟨message, true⟩, ⟨message, false⟩], []⟩
def withdrawn : Snapshot Bool := { live with revoked := [⟨message, false⟩] }

def run (r : Snapshot Bool) (sender : ℕ) (h : Header) (i : Bool) (m : Mark) :
    Result Mark Pair := dispatch r sender h i catalog m

theorem orbit_control :
    run live 7 message false (false,false) = .selected (pair false) ∧
    run live 7 message false (false,true) = .selected (pair true) ∧
    run live 7 message false (true,true) = .selected (pair false) ∧
    run live 7 message false (true,false) = .selected (pair true) := by decide

theorem bad_orbit :
    run live 7 message true (false,false) = .blocked (true,true) := by decide

theorem budget_control :
    plan live 7 message catalog 1 = none ∧ plan live 7 message catalog 2 = some false := by decide

theorem revoke_control :
    run withdrawn 7 message false (false,true) = .denied ∧
    plan withdrawn 7 message catalog 10 = none ∧
    run withdrawn 7 message true (false,true) = .blocked (true,true) := by decide

theorem authority_control :
    run live 8 message false (false,true) = .denied ∧
    run {live with context := 41} 7 message false (false,true) = .denied ∧
    run {live with epoch := 4} 7 message false (false,true) = .denied ∧
    run {live with grants := [⟨message,true⟩]} 7 message false (false,true) = .denied ∧
    run {live with permitted := [false]} 7 message true (false,true) = .denied := by decide

end AEC.Supplier.Controls

#print axioms AEC.Supplier.Controls.Flip
#print axioms AEC.Supplier.Controls.flipGroup
#print axioms AEC.Supplier.Controls.Pair
#print axioms AEC.Supplier.Controls.pair
#print axioms AEC.Supplier.Controls.readEvidence
#print axioms AEC.Supplier.Controls.pair_roundtrip
#print axioms AEC.Supplier.Controls.pairEq
#print axioms AEC.Supplier.Controls.pairAction
#print axioms AEC.Supplier.Controls.Mark
#print axioms AEC.Supplier.Controls.action
#print axioms AEC.Supplier.Controls.scheme
#print axioms AEC.Supplier.Controls.catalog
#print axioms AEC.Supplier.Controls.message
#print axioms AEC.Supplier.Controls.live
#print axioms AEC.Supplier.Controls.withdrawn
#print axioms AEC.Supplier.Controls.run
#print axioms AEC.Supplier.Controls.orbit_control
#print axioms AEC.Supplier.Controls.bad_orbit
#print axioms AEC.Supplier.Controls.budget_control
#print axioms AEC.Supplier.Controls.revoke_control
#print axioms AEC.Supplier.Controls.authority_control
