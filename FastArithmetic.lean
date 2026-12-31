import CoverageKernel

set_option warningAsError true

namespace AEC.RootCert.Fast

/-- Arithmetic proposals use ascending coefficients and trim high zeroes after reduction. -/
def trim : Code → Code
  | [] => []
  | a :: p =>
    let t := trim p
    if a = 0 ∧ t = [] then [] else a :: t

def sub (p q : Code) : Code :=
  p.zipWithAll (fun a b => a.getD 0 - b.getD 0) q

def qsteps (g : Code) : ℕ → Code → Code × Code
  | 0, f => ([], f)
  | n+1, f =>
    if g.isEmpty || f.length < g.length then ([], f)
    else
      let t := List.replicate (f.length - g.length) 0 ++ [(f.getLast?.getD 0) / (g.getLast?.getD 0)]
      let (q,r) := qsteps g n (trim (sub f (times g t)))
      (plus t q,r)

def qdiv (f g : Code) := qsteps (trim g) f.length (trim f)

def reduce (m r : Code) := (qdiv r m).2

/-- Track the coefficient of the second argument in the extended Euclidean algorithm. -/
def bezout : ℕ → Code → Code → Code → Code → Code
  | 0, _, _, _, _ => []
  | n+1, a, b, u, v =>
    if b.isEmpty then
      match a with
      | [c] => u.map (· / c)
      | _ => []
    else
      let (q,r) := qdiv a b
      bezout n b r v (trim (sub u (times q v)))

def inverse (m x : Code) : Code :=
  match x with
  | [c] => [1/c]
  | _ => reduce m (bezout (m.length + 1) m x [] [1])

def normalize (m : Code) (p : Equation) : Equation :=
  ((p.map (reduce m)).reverse.dropWhile List.isEmpty).reverse

def makeMonic (m : Code) (f : Equation) : Equation :=
  if f.isEmpty then [] else normalize m (scale (inverse m (f.getLast?.getD [])) f)

/-- Division by a normalized field polynomial. The inverse is shared across all steps. -/
def ksteps (m : Code) (g : Equation) (inv : Code) : ℕ → Equation → Equation × Equation
  | 0, f => ([],f)
  | n+1, f =>
    if g.isEmpty || f.length < g.length then ([],f)
    else
      let c := reduce m (times (f.getLast?.getD []) inv)
      let t := List.replicate (f.length - g.length) ([] : Code)
      let rest := normalize m (eadd f (eneg (t ++ scale c g)))
      let (q,r) := ksteps m g inv n rest
      (eadd (t ++ [c]) q,r)

def kdiv (m : Code) (f g : Equation) : Equation × Equation :=
  let a := normalize m f
  let b := normalize m g
  ksteps m b (inverse m (b.getLast?.getD [])) a.length a

def gcdSteps (m : Code) : ℕ → Equation → Equation → Equation
  | 0, _, _ => []
  | n+1, f, g =>
    if g.isEmpty then makeMonic m f else gcdSteps m n g (kdiv m f g).2

def kgcd (m : Code) (f g : Equation) : Equation :=
  gcdSteps m (f.length + 2) f (kdiv m g f).2

/-- A row records a pivot, a vector in the quotient, and its expression in T. -/
abbrev Row := ℕ × Code × Code

def eliminate (rows : List Row) (v e : Code) : Code × Code :=
  rows.foldl (fun (x,y) (i,u,w) =>
    let c := x.getD i 0
    if c = 0 then (x,y) else (sub x (u.map (c * ·)), sub y (w.map (c * ·)))) (v,e)

/-- Search for a rational relation on 1,T,T²,… with T = Y + cX in
    ℚ[X,Y]/(m,F). Every coefficient occupies exactly deg m coordinates. -/
def powerSteps (m : Code) (f : Equation) (c : Rat) :
    ℕ → List Row → Equation → Code → Option Code
  | 0, _, _, _ => none
  | n+1, rows, r, expr =>
    let d := m.length - 1
    let v := r.flatMap fun a => a ++ List.replicate (d - a.length) 0
    let (x,y) := eliminate rows v expr
    let i := x.findIdx (· != 0)
    if i = x.length then some (trim y)
    else
      let pivot := x.getD i 0
      let row : Row := (i,x.map (· / pivot),y.map (· / pivot))
      let next := (kdiv m (eadd (scale [0,c] r) ([] :: r)) f).2
      powerSteps m f c n (rows ++ [row]) next (0 :: expr)

def relation (m : Code) (f : Equation) (c : Rat) : Option Code :=
  powerSteps m f c ((m.length - 1) * (f.length - 1) + 1) [] [[1]] [1]

end AEC.RootCert.Fast

#print axioms AEC.RootCert.Fast.trim
#print axioms AEC.RootCert.Fast.sub
#print axioms AEC.RootCert.Fast.qsteps
#print axioms AEC.RootCert.Fast.qdiv
#print axioms AEC.RootCert.Fast.reduce
#print axioms AEC.RootCert.Fast.bezout
#print axioms AEC.RootCert.Fast.inverse
#print axioms AEC.RootCert.Fast.normalize
#print axioms AEC.RootCert.Fast.makeMonic
#print axioms AEC.RootCert.Fast.ksteps
#print axioms AEC.RootCert.Fast.kdiv
#print axioms AEC.RootCert.Fast.gcdSteps
#print axioms AEC.RootCert.Fast.kgcd
#print axioms AEC.RootCert.Fast.Row
#print axioms AEC.RootCert.Fast.eliminate
#print axioms AEC.RootCert.Fast.powerSteps
#print axioms AEC.RootCert.Fast.relation
