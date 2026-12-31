import FastArithmetic
import Generate

set_option warningAsError true

namespace AEC.RootCert.Fast

/-- These bounds only govern the accelerator. Smaller limits can cause a miss. -/
structure Budget where
  quick : Bool := true
  dimension : ℕ := 12
  shifts : List ℚ := [0,1,-1,2,-2]
  radius : ℕ := 8
  height : ℕ := 2048
  branches : ℕ := 4096
  deriving Repr

/-- Horner division by a monic code. Retain at most deg m residue coefficients. -/
def byMonic (low : Code) : Code → Code × Code
  | [] => ([],[])
  | a :: l =>
    let (q,r) := byMonic low l
    let c := (a :: r).getD low.length 0
    (c :: q, (sub (a :: r) ((monicCode low).map (c * ·))).take low.length)

def localProof (low : Code) (p : Equation) (r : Code) : ProofCode :=
  (r, trim (byMonic low (substCode r p)).1)

def probes (low : Code) (p : Equation) : List Code :=
  match p with
  | [] => [[]]
  | [a,[1]] => [a.map (-·)]
  | _ => special low
where
  special (low : Code) : List Code :=
    let extra := match low with
      | [n,b] => match Exact.search ⟨-b,n⟩ with
        | some (x,y) => [[x,y]]
        | none => []
      | _ => []
    [[],[1],[-1],[0,1],[0,-1]] ++ extra

/-- Keep just the cheapest k points, breaking ties by their original order.
    Structural recursion also allows the kernel to reduce concrete samples. -/
def insertPoint (a : ℤ × ℕ) : ℕ → List (ℤ × ℕ) → List (ℤ × ℕ)
  | 0, _ => []
  | _+1, [] => [a]
  | k+1, b :: rest =>
    if a.2 ≤ b.2 then a :: (b :: rest).take k else b :: insertPoint a k rest

/-- Clear denominators and prefer points with few signed divisors. Avoid computing
    a divisor list until its sample has passed the height cutoff. -/
def samples (budget : Budget) (b : Code) : Option Witness := do
  let den := b.foldl (fun d a => Nat.lcm d a.den) 1
  let l := b.map (fun a => a.num * Int.ofNat (den / a.den))
  let points := (List.range (budget.radius + 1)).flatMap fun i : ℕ =>
    if i = 0 then [0] else [(i : ℤ),-(i : ℤ)]
  let ranked := points.filterMap fun x =>
    let v := atInt x l
    if v = 0 || v.natAbs > budget.height then none
    else some (x,(divisorsAt v).length)
  let best := ranked.foldr (fun a => insertPoint a (l.length - 1)) []
  guard (best.length + 1 = l.length)
  guard (best.foldl (fun n p => n * p.2) 1 ≤ budget.branches)
  return (l,(den : ℚ),best.map Prod.fst)

/-- A proper rational factor has a partner of complementary degree. Search for
    the smaller one, using only floor(n/2)+1 points and testing exact division. -/
def smallFactor (b : Code) (w : Witness) : Option Code :=
  let xs := w.2.2.take ((b.length - 1) / 2 + 1)
  (candidates w.1 xs).findSome? fun a =>
    let t := trim a
    if t.length < b.length && (qdiv b t).2.isEmpty then some t else none

inductive Step where
  | exclude (b : Exclusion)
  | split (g h : Equation)

def properSplit (m : Code) (f g : Equation) : Option Step := do
  let a := kgcd m f g
  guard (1 < a.length ∧ a.length < f.length)
  let (b,r) := kdiv m f a
  guard (r.isEmpty ∧ 1 < b.length ∧ b.length < f.length)
  return .split a b

/-- Collisions can make the relation too small or a putative split trivial.
    Try another shift in that case. -/
def tryShift (budget : Budget) (m : Code) (f : Equation) (c : ℚ) : Option Step := do
  let b ← relation m f c
  guard (1 < b.length)
  let w ← samples budget b
  match smallFactor b w with
  | some a => properSplit m f (shiftBy c a)
  | none =>
    guard (m.length < b.length)
    return .exclude (c,b.dropLast,w)

def derivative (f : Equation) : Equation :=
  f.tail.zipIdx.map fun (a,i) => a.map (fun x => x * (i + 1 : ℕ))

abbrev Pieces := List Code × List Exclusion

/-- Split off repeated factors first. Each recursive call consumes one level of
    fuel. Successful splits also strictly decrease both degrees. -/
def factor (budget : Budget) (m : Code) : ℕ → Equation → Option Pieces
  | 0, _ => none
  | n+1, f => do
    match f with
    | [] => none
    | [_] => return ([],[])
    | [a,_] => return ([a.map (-·)],[])
    | _ =>
      let step ← properSplit m f (derivative f) <|> budget.shifts.findSome? (tryShift budget m f)
      match step with
      | .exclude b => return ([],[b])
      | .split g h =>
        let (rs,bs) ← factor budget m n g
        let (ss,ds) ← factor budget m n h
        return (rs ++ ss, bs ++ ds)

/-- Recover the multiplier in K[Y], then the correction coefficientwise in ℚ[X].
    The final checker compares the entire bivariate identity before acceptance. -/
def propose (budget : Budget) (low : Code) (p : Equation) : Option GeneralProof := do
  let m := monicCode low
  let f := normalize m p
  guard (!f.isEmpty && low.length * (f.length - 1) ≤ budget.dimension)
  let (rs,bs) ← factor budget m f.length (makeMonic m f)
  let cs := rs.map (localProof low p)
  let (q,rem) := kdiv m (emul (linears cs) (product bs)) f
  guard rem.isEmpty
  let r := (residual p cs bs q).map (fun a => trim (byMonic low a).1)
  return (cs,bs,q,r)

def cover? (budget : Budget) (low : Code) (p : Equation) : Option GeneralProof :=
  (propose budget low p).filter (verifyGeneral low p)

def evidence? (budget : Budget) (low : Code) (p : Equation) : Option Evidence :=
  let m := monicCode low
  match (if budget.quick then probes low p else []).findSome? (fun r =>
      let c := localProof low p r
      if check m p c then some c else none) with
  | some c => some (.inl c)
  | none => (cover? budget low p).map Sum.inr

end AEC.RootCert.Fast

#print axioms AEC.RootCert.Fast.Budget
#print axioms AEC.RootCert.Fast.byMonic
#print axioms AEC.RootCert.Fast.localProof
#print axioms AEC.RootCert.Fast.probes.special
#print axioms AEC.RootCert.Fast.probes
#print axioms AEC.RootCert.Fast.insertPoint
#print axioms AEC.RootCert.Fast.samples
#print axioms AEC.RootCert.Fast.smallFactor
#print axioms AEC.RootCert.Fast.Step
#print axioms AEC.RootCert.Fast.properSplit
#print axioms AEC.RootCert.Fast.tryShift
#print axioms AEC.RootCert.Fast.derivative
#print axioms AEC.RootCert.Fast.Pieces
#print axioms AEC.RootCert.Fast.factor
#print axioms AEC.RootCert.Fast.propose
#print axioms AEC.RootCert.Fast.cover?
#print axioms AEC.RootCert.Fast.evidence?
