import ExactKernel
import Mathlib.Data.Nat.Prime.Defs

set_option warningAsError true

namespace AEC.RootCert

/-- The implicit leading 1 of a monic polynomial is omitted. -/
def monicCode (low : Code) : Code := low ++ [1]

/-- The rational polynomial B is monic integral, with lower coefficients low.
    It will be applied to Y + shift(X). -/
structure Block where
  prime : ℕ
  low : List ℤ
  shift : Code
  deriving Repr

def blockOK (d : ℕ) (b : Block) : Bool :=
  decide (b.prime.Prime ∧ 0 < b.low.length ∧ ¬ b.low.length ∣ d ∧
    ¬ (b.prime : ℤ)^2 ∣ b.low.getD 0 0) &&
  b.low.all (fun a => decide ((b.prime : ℤ) ∣ a))

def eadd : Equation → Equation → Equation
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => plus a b :: eadd p q

def scale (a : Code) (q : Equation) : Equation := q.map (times a)

def emul : Equation → Equation → Equation
  | [], _ => []
  | a :: p, q => eadd (scale a q) ([] :: emul p q)

def eneg (p : Equation) : Equation := scale [-1] p

def same (p q : Equation) : Bool :=
  (eadd p (eneg q)).all (fun c => c.all (fun a => decide (a = 0)))

def translate (t : Code) : List ℤ → Equation
  | [] => []
  | a :: l => eadd [[(a : Rat)]] (emul [t,[1]] (translate t l))

def blocks : List Block → Equation
  | [] => [[1]]
  | b :: bs => emul (translate b.shift (b.low ++ [1])) (blocks bs)

def linears : List ProofCode → Equation
  | [] => [[1]]
  | c :: cs => emul [times [-1] c.1,[1]] (linears cs)

/-- The product of linear factors and excluded polynomials equals F H + m R. -/
structure CoverProof where
  excluded : List Block
  multiplier : Equation
  correction : Equation
  deriving Repr

def verifyCover (low : Code) (p : Equation) (menu : List ProofCode) (proof : CoverProof) :
    Bool :=
  menu.all (check (monicCode low) p) &&
  proof.excluded.all (blockOK low.length) &&
  same (emul (linears menu) (blocks proof.excluded))
    (eadd (emul p proof.multiplier) (scale (monicCode low) proof.correction))

inductive Verdict where
  | found (c : ProofCode)
  | absent
  | unknown
  deriving DecidableEq, Repr

/-- A hit needs only the old local identity. A miss needs a checked cover. -/
def resolve (low : Code) (p : Equation) (menu : List ProofCode)
    (proof : Option CoverProof) : Verdict :=
  match scan (monicCode low) p menu with
  | some c => .found c
  | none =>
    match proof with
    | none => .unknown
    | some cert => if verifyCover low p menu cert then .absent else .unknown

end AEC.RootCert

#print axioms AEC.RootCert.monicCode
#print axioms AEC.RootCert.blockOK
#print axioms AEC.RootCert.eadd
#print axioms AEC.RootCert.scale
#print axioms AEC.RootCert.emul
#print axioms AEC.RootCert.eneg
#print axioms AEC.RootCert.same
#print axioms AEC.RootCert.translate
#print axioms AEC.RootCert.blocks
#print axioms AEC.RootCert.linears
#print axioms AEC.RootCert.verifyCover
#print axioms AEC.RootCert.resolve
