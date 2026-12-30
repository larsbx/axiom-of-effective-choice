import Std

set_option warningAsError true

namespace AEC.Exact

/-- Integer square roots of normalized numerator and denominator.
    Exactness is checked separately. -/
def approx (q : Rat) : Rat :=
  mkRat (Nat.sqrt q.num.toNat : Int) (Nat.sqrt q.den)

/-- Monic X² - t X + n. The distinguished generator is X modulo this polynomial. -/
structure Quad where
  t : Rat
  n : Rat
  deriving DecidableEq, Repr

/-- Coordinates a + b X in the power basis. -/
abbrev Coord := Rat × Rat

def gen : Coord := (0,1)

def mul (m : Quad) (x y : Coord) : Coord :=
  (x.1*y.1 - m.n*x.2*y.2, x.1*y.2 + x.2*y.1 + m.t*x.2*y.2)

def valid (m : Quad) : Bool :=
  let d := m.t*m.t - 4*m.n
  decide (approx d * approx d ≠ d)

def trial (m : Quad) (r : Rat) : Coord :=
  let b := approx (1 / (2*r + m.t))
  (r*b,b)

/-- At most two exact quotient multiplications. Neither trial is trusted. -/
def search (m : Quad) : Option Coord :=
  let s := approx m.n
  if mul m (trial m s) (trial m s) = gen then some (trial m s)
  else if mul m (trial m (-s)) (trial m (-s)) = gen then some (trial m (-s))
  else none

inductive Answer where
  | invalid
  | root (x : Coord)
  | absent
  deriving DecidableEq, Repr

def solve (m : Quad) : Answer :=
  if valid m then (search m).elim .absent .root else .invalid

theorem positive : solve ⟨6,1⟩ = .root ((-1)/2,1/2) := by decide +kernel
theorem negative : solve ⟨0,-2⟩ = .absent := by decide +kernel
theorem reducible : solve ⟨3,2⟩ = .invalid := by decide +kernel
theorem repeated : solve ⟨2,1⟩ = .invalid := by decide +kernel
theorem negative_trace : solve ⟨-3,1⟩ = .absent := by decide +kernel
theorem first_sign : solve ⟨7,1⟩ = .root (1/3,1/3) := by decide +kernel
theorem fractional : solve ⟨3/2,1/16⟩ = .root (-1/4,1) := by decide +kernel

end AEC.Exact

namespace AEC.RootCert

/-- Low coefficient first. A zero tail is harmless. -/
abbrev Code := List Rat
abbrev Equation := List Code
abbrev ProofCode := Code × Code

def plus (p q : Code) : Code := p.zipWithAll (fun a b => a.getD 0 + b.getD 0) q

def times : Code → Code → Code
  | [], _ => []
  | a :: p, q => plus (q.map (a * ·)) (0 :: times p q)

/-- Substitute the candidate into the outer variable by Horner evaluation. -/
def substCode (r : Code) : Equation → Code
  | [] => []
  | a :: p => plus a (times r (substCode r p))

/-- Check F(X,r(X)) = m(X) q(X) exactly over the rationals. -/
def check (m : Code) (p : Equation) (c : ProofCode) : Bool :=
  ((substCode c.1 p).zipWithAll (fun a b => a.getD 0 - b.getD 0)
    (times m c.2)).all (fun a => decide (a = 0))

/-- A miss carries no claim about the existence of a root. -/
def scan (m : Code) (p : Equation) (menu : List ProofCode) : Option ProofCode :=
  menu.find? (check m p)

/-- In Q[X]/(X³-2), Y³-2 has the root X. Wrong quotients are skipped. -/
theorem cubic : scan [-2,0,0,1] [[-2],[],[],[1]]
    [([0,1],[2]),([0,1],[1])] = some ([0,1],[1]) := by decide +kernel

theorem truncated : scan [1,-6,1] [[0,-1],[],[1]] [] = none := by decide +kernel

theorem quadratic : check [1,-6,1] [[0,-1],[],[1]] ([-1/2,1/2],[1/4]) = true := by
  decide +kernel

end AEC.RootCert

#print axioms AEC.Exact.approx
#print axioms AEC.Exact.Coord
#print axioms AEC.Exact.gen
#print axioms AEC.Exact.mul
#print axioms AEC.Exact.valid
#print axioms AEC.Exact.trial
#print axioms AEC.Exact.search
#print axioms AEC.Exact.solve
#print axioms AEC.Exact.positive
#print axioms AEC.Exact.negative
#print axioms AEC.Exact.reducible
#print axioms AEC.Exact.repeated
#print axioms AEC.Exact.negative_trace
#print axioms AEC.Exact.first_sign
#print axioms AEC.Exact.fractional
#print axioms AEC.RootCert.Code
#print axioms AEC.RootCert.Equation
#print axioms AEC.RootCert.ProofCode
#print axioms AEC.RootCert.plus
#print axioms AEC.RootCert.times
#print axioms AEC.RootCert.substCode
#print axioms AEC.RootCert.check
#print axioms AEC.RootCert.scan
#print axioms AEC.RootCert.cubic
#print axioms AEC.RootCert.truncated
#print axioms AEC.RootCert.quadratic

-- Track dependencies already present in Lean's rational implementation.
#print axioms Rat.mul
#print axioms Rat.add
#print axioms Rat.div
#print axioms mkRat
#print axioms Nat.sqrt
