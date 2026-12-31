import FastGenerate

set_option warningAsError true

namespace AEC.RootCert.Adaptive
open Polynomial ComplexCase

abbrev Poly := ℚ[X][X]

noncomputable def raw (p : Equation) : Poly := ofCoeffList (p.map ofCoeffList)

theorem raw_cons (a : Code) (p : Equation) :
    raw (a :: p) = C (ofCoeffList a) + X * raw p := by
  rw [raw, List.map_cons, ofCoeffList_cons]; rfl

@[simp] theorem raw_nil : raw [] = 0 := rfl

theorem raw_add (p q : Equation) : raw (eadd p q) = raw p + raw q := by
  induction p generalizing q with
  | nil => simp [eadd]
  | cons a p ih =>
    cases q with
    | nil => simp [eadd]
    | cons b q =>
      rw [eadd, raw_cons, ih, raw_cons, raw_cons, plus, ofCoeffList_zipWithAll_add, map_add]
      ring

theorem raw_scale (a : Code) (p : Equation) :
    raw (scale a p) = C (ofCoeffList a) * raw p := by
  induction p with
  | nil => simp [scale]
  | cons b p ih =>
    change raw (times a b :: scale a p) = _
    rw [raw_cons, times_spec, map_mul, ih, raw_cons]
    ring

theorem raw_mul (p q : Equation) : raw (emul p q) = raw p * raw q := by
  induction p with
  | nil => simp [emul]
  | cons a p ih =>
    rw [emul, raw_add, raw_scale, raw_cons, ih, raw_cons]
    simp; ring

theorem raw_rat (a : ℚ) (p : Equation) : raw (scale [a] p) = a • raw p := by
  rw [raw_scale, Algebra.smul_def, Polynomial.algebraMap_apply]
  simp [ofCoeffList_cons]

theorem raw_same (p q : Equation) (hs : same p q = true) : raw p = raw q := by
  have hz : ∀ r : Equation, r.all (fun c => c.all (fun a => decide (a = 0))) = true →
      raw r = 0 := by
    intro r
    induction r with
    | nil => simp
    | cons a r ih =>
      rw [List.all_cons, Bool.and_eq_true, zero_spec]
      intro h
      simp [raw_cons, h.1, ih h.2]
  have h := hz _ hs
  rw [raw_add, eneg, raw_rat] at h
  simpa [← sub_eq_add_neg, sub_eq_zero] using h

/-- Payloads track the quotient, correction and a rational univariate relation. -/
structure Row where
  v : Equation
  h : Equation := []
  b : Code := []
  r : Equation := []

def entry (p : Equation) (ij : ℕ × ℕ) : ℚ := (p.getD ij.1 []).getD ij.2 0

noncomputable def coord (ij : ℕ × ℕ) (p : Poly) := (p.coeff ij.1).coeff ij.2

theorem entry_eq (p : Equation) (ij : ℕ × ℕ) : entry p ij = coord ij (raw p) := by
  simp only [coord, raw, coeff_ofCoeffList, entry, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases p[ij.1]? <;> simp

def positions (p : Equation) : List (ℕ × ℕ) :=
  (List.range p.length).flatMap fun i =>
    (List.range (p.getD i []).length).map fun j => (i,j)

def pivot (p : Equation) := (positions p).find? (fun k => entry p k != 0)

theorem no_pivot (p : Equation) (h : pivot p = none) : raw p = 0 := by
  ext i j
  change coord (i,j) (raw p) = 0
  rw [← entry_eq]
  by_cases hi : i < p.length
  · by_cases hj : j < (p.getD i []).length
    · have hm : (i,j) ∈ positions p :=
        List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,
          List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
      simpa using List.find?_eq_none.mp h (i,j) hm
    · unfold entry
      simp only
      rw [List.getD_eq_getElem?_getD (i := j),List.getElem?_eq_none (le_of_not_gt hj)]
      rfl
  · simp [entry,List.getD_eq_getElem?_getD,List.getElem?_eq_none (le_of_not_gt hi)]

def axpy (a : ℚ) (x y : Row) : Row :=
  ⟨eadd x.v (scale [a] y.v),eadd x.h (scale [a] y.h),plus x.b (times [a] y.b),
    eadd x.r (scale [a] y.r)⟩

def project (k : ℕ × ℕ) (y x : Row) : Row :=
  if entry x.v k = 0 then x else axpy (-(entry x.v k / entry y.v k)) x y

def solve : ℕ → List Row → Row → Row
  | 0, _, t | _, [], t => t
  | n+1, b :: bs, t =>
    match pivot b.v with
    | none => solve n bs t
    | some k => solve n (bs.map (project k b)) (project k b t)

noncomputable def space (bs : List Row) : Submodule ℚ Poly :=
  Submodule.span ℚ {f | ∃ b ∈ bs, raw b.v = f}

theorem col {b : Row} {bs : List Row} (hb : b ∈ bs) : raw b.v ∈ space bs :=
  Submodule.subset_span ⟨b,hb,rfl⟩

theorem project_spec (k : ℕ × ℕ) (b x : Row) :
    raw (project k b x).v =
      raw x.v + (-(coord k (raw x.v) / coord k (raw b.v))) • raw b.v := by
  rw [← entry_eq, ← entry_eq, project]
  split
  · rename_i h
    simp [h]
  · exact (raw_add _ _).trans (by rw [raw_rat])

theorem projected {bs : List Row} {b t : Row} {k : ℕ × ℕ}
    (hk : pivot b.v = some k) (ht : raw t.v ∈ space (b :: bs)) :
    raw (project k b t).v ∈ space (bs.map (project k b)) := by
  have hn : coord k (raw b.v) ≠ 0 := by
    rw [← entry_eq]
    simpa using List.find?_some hk
  rw [project_spec]
  let S := space (bs.map (project k b))
  unfold space at ht
  generalize raw t.v = x at ht ⊢
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,hu,rfl⟩ := hx
    rcases List.mem_cons.mp hu with rfl|hu
    · simp [div_self hn]
    · rw [← project_spec]
      exact col (List.mem_map_of_mem hu)
  | zero => simp [coord]
  | add x y _ _ ih jh =>
    have h := S.add_mem ih jh
    simp only [coord, coeff_add, add_div, neg_add, add_smul] at *
    convert h using 1
    abel
  | smul a x _ ih =>
    have h := S.smul_mem a ih
    simp only [coord, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_div_assoc, smul_add,
      smul_smul, mul_neg] at *
    exact h

theorem solve_zero (n : ℕ) (bs : List Row) (t : Row) (hn : bs.length ≤ n)
    (ht : raw t.v ∈ space bs) : raw (solve n bs t).v = 0 := by
  induction n generalizing bs t with
  | zero => simp at hn; subst bs; simpa [space,solve] using ht
  | succ n ih =>
    cases bs with
    | nil => simpa [space,solve] using ht
    | cons b bs =>
      rw [solve]
      simp only [List.length_cons,Nat.succ_le_succ_iff] at hn
      cases he : pivot b.v with
      | some k => exact ih _ _ (by simpa) (projected he ht)
      | none =>
        apply ih _ _ hn
        have le : space (b :: bs) ≤ space bs := by
          apply Submodule.span_le.mpr
          rintro f ⟨x,hx,rfl⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · rw [no_pivot _ he]; exact Submodule.zero_mem _
          · exact col hx
        exact le ht

theorem solve_keeps (P : Row → ℚ → Prop)
    (add : ∀ x y a d, P x d → P y 0 → P (axpy a x y) d)
    (n : ℕ) (bs : List Row) (t : Row) (hs : ∀ b ∈ bs, P b 0) (ht : P t 1) :
    P (solve n bs t) 1 := by
  induction n generalizing bs t with
  | zero => exact ht
  | succ n ih =>
    cases bs with
    | nil => exact ht
    | cons b bs =>
      rw [solve]
      have pr : ∀ k x d, P x d → P (project k b x) d := by
        intro k x d hx
        unfold project
        split
        · exact hx
        · exact add _ _ _ _ hx (hs b List.mem_cons_self)
      cases pivot b.v with
      | none => exact ih _ _ (fun x hx => hs x (List.mem_cons_of_mem _ hx)) ht
      | some k =>
        apply ih _ _ _ (pr k _ _ ht)
        intro x hx
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        exact pr k _ _ (hs y (List.mem_cons_of_mem _ hy))

def power (j : ℕ) : Code := List.replicate j 0 ++ [1]
def tile (i j : ℕ) : Equation := List.replicate i [] ++ [power j]

theorem power_eq (j : ℕ) : ofCoeffList (power j) = X^j := by
  induction j with
  | zero => simp [power,ofCoeffList_cons]
  | succ j ih =>
    change ofCoeffList (0 :: power j) = _
    rw [ofCoeffList_zero_cons, ih, pow_succ']

theorem tile_eq (i j : ℕ) : raw (tile i j) = C (X^j) * X^i := by
  induction i with
  | zero => simp [tile,raw_cons,power_eq]
  | succ i ih =>
    change raw ([] :: tile i j) = _
    rw [raw_cons, ih, pow_succ]; simp; ring

def multiples (n : ℕ) (g : Equation) (tag : Bool) : List Row :=
  (List.range n).flatMap fun i => (List.range n).map fun j =>
    ⟨emul g (tile i j), if tag then tile i j else [], [], if tag then [] else tile i j⟩

theorem multiple_mem (n : ℕ) (g : Equation) (tag : Bool) (bs : List Row)
    (hb : multiples n g tag ⊆ bs) (q : Poly)
    (hy : q.natDegree < n) (hx : ∀ i, (q.coeff i).natDegree < n) :
    raw g * q ∈ space bs := by
  rw [q.as_sum_range_C_mul_X_pow, Finset.mul_sum]
  apply Submodule.sum_mem
  intro i hi
  have hi' : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) hy
  rw [(q.coeff i).as_sum_range_C_mul_X_pow, map_sum, Finset.sum_mul, Finset.mul_sum]
  apply Submodule.sum_mem
  intro j hj
  have hj' : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) (hx i)
  have h := col (hb (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi',
    List.mem_map.mpr ⟨j,List.mem_range.mpr hj',rfl⟩⟩))
  dsimp only at h
  rw [raw_mul, tile_eq] at h
  convert (space bs).smul_mem ((q.coeff i).coeff j) h using 1
  rw [map_mul, Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
  ring

noncomputable def frame (q : Poly) :=
  q.natDegree + 1 + (Finset.range (q.natDegree+1)).sup (fun i => (q.coeff i).natDegree)

theorem fit_multiple {n : ℕ} {g : Equation} {tag : Bool} {bs : List Row} {q : Poly}
    (hb : multiples n g tag ⊆ bs) (hn : frame q ≤ n) : raw g * q ∈ space bs := by
  unfold frame at hn
  apply multiple_mem n g tag bs hb q (by omega)
  intro i
  by_cases hi : i < q.natDegree + 1
  · have le := Finset.le_sup (s := Finset.range (q.natDegree+1))
      (f := fun j => (q.coeff j).natDegree) (Finset.mem_range.mpr hi)
    omega
  rw [coeff_eq_zero_of_natDegree_lt (by omega), natDegree_zero]
  omega

def columns (low : Code) (p : Equation) (n : ℕ) :=
  multiples n p true ++ multiples n [monicCode low] false

theorem raw_residual (p : Equation) (cs : List ProofCode) (bs : List Exclusion) (q : Equation) :
    raw (residual p cs bs q) =
      raw (emul (linears cs) (product bs)) - raw p * raw q := by
  rw [residual,raw_add,eneg,raw_rat,raw_mul p]
  simp [sub_eq_add_neg]

theorem eventually_mem {z : ℂ} {low : Code} (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) {p v : Equation}
    (hd : equation z p ∣ equation z v) :
    ∃ N, ∀ n ≥ N, raw v ∈ space (columns low p n) := by
  obtain ⟨q,hq⟩ := hd
  obtain ⟨l,rfl⟩ := equation_surjective hz q
  have zero : equation z (eadd v (eneg (emul p l))) = 0 := by
    apply equation_ext
    intro y
    rw [← ev_spec, ev_add, eneg, ev_scale, ev_mul, map_zero, ev_spec, hq, map_mul,
      ev_spec, ev_spec]
    simp [val, ofCoeffList_cons]
  obtain ⟨r,hr⟩ := lift_correction hm _ zero
  have e := raw_same _ _ hr
  rw [raw_add,eneg,raw_rat,raw_mul,raw_scale] at e
  have e' : raw v = raw p * raw l + raw [monicCode low] * raw r := by
    simp [raw_cons, ← sub_eq_add_neg] at e ⊢
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp e
  refine ⟨max (frame (raw l)) (frame (raw r)), fun n hn => ?_⟩
  rw [e']
  exact Submodule.add_mem _ (fit_multiple (n := n) (g := p) (tag := true)
    (List.subset_append_left _ _) (le_trans (le_max_left _ _) hn)) (fit_multiple
      (n := n) (g := [monicCode low]) (tag := false) (List.subset_append_right _ _) (le_trans (le_max_right _ _) hn))

theorem zero_rows (l : Equation) :
    l.all (fun c => c.all (fun a => decide (a = 0))) = true ↔ raw l = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.all_cons, Bool.and_eq_true, zero_spec, ih, raw_cons]
    constructor
    · rintro ⟨h,e⟩; simp [h,e]
    · intro h
      have ha : ofCoeffList a = 0 := by simpa using congrArg (Polynomial.eval 0) h
      exact ⟨ha,by simpa [ha,X_ne_zero] using h⟩

theorem same_of_raw (p q : Equation) (h : raw p = raw q) : same p q = true := by
  rw [same, zero_rows, raw_add, eneg, raw_rat, h]
  simp

def attempt (low : Code) (p : Equation) (n : ℕ) (cs : List ProofCode)
    (bs : List Exclusion) : GeneralProof :=
  let l := columns low p n
  let s := solve l.length l { v := emul (linears cs) (product bs) }
  (cs,bs,eneg s.h,eneg s.r)

theorem raw_neg (a : Equation) : raw (eneg a) = -raw a := by
  rw [eneg,raw_rat]; simp

set_option maxHeartbeats 600000 in
theorem attempt_complete {z : ℂ} {low : Code} {p : Equation}
    (hz : IsAlgebraic ℚ z) (hm : ofCoeffList (monicCode low) = minpoly ℚ z)
    (cs : List ProofCode) (bs : List Exclusion)
    (hc : cs.all (check (monicCode low) p) = true) (hb : bs.all (excludes low.length) = true)
    (hd : equation z p ∣ equation z (linears cs) * equation z (product bs)) :
    ∃ N, ∀ n ≥ N, verifyGeneral low p (attempt low p n cs bs) = true := by
  rw [← equation_mul] at hd
  obtain ⟨N,hN⟩ := eventually_mem hz hm hd
  refine ⟨N,fun n hn => ?_⟩
  let l := columns low p n
  let v := emul (linears cs) (product bs)
  let t : Row := {v := v}
  let s := solve l.length l t
  let P := fun (x : Row) (d : ℚ) =>
    raw x.v = d • raw v + raw p * raw x.h + C (ofCoeffList (monicCode low)) * raw x.r
  have add : ∀ x y a d, P x d → P y 0 → P (axpy a x y) d := by
    intro x y a d hx hy
    simp only [P,axpy,raw_add,raw_rat,zero_smul,zero_add] at *
    rw [hx, hy]
    simp only [Algebra.smul_def]
    ring
  have cols : ∀ b ∈ l, P b 0 := by
    intro b h
    rcases List.mem_append.mp h with h|h <;>
      obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h <;>
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi <;>
      simp [P, raw_mul, raw_cons]
  have h : P s 1 := solve_keeps P add _ l t cols (by simp [P,t])
  have e : raw s.v = 0 := solve_zero _ _ t le_rfl (hN n hn)
  simp only [P, e, one_smul] at h
  change verifyGeneral low p (cs,bs,eneg s.h,eneg s.r) = true
  simp only [verifyGeneral,hc,hb,Bool.true_and]
  apply same_of_raw
  rw [raw_residual, raw_scale, raw_neg, raw_neg]
  change raw v - raw p * (-raw s.h) = C (ofCoeffList (monicCode low)) * (-raw s.r)
  linear_combination -h

end AEC.RootCert.Adaptive

#print axioms AEC.RootCert.Adaptive.Poly
#print axioms AEC.RootCert.Adaptive.raw
#print axioms AEC.RootCert.Adaptive.raw_cons
#print axioms AEC.RootCert.Adaptive.raw_add
#print axioms AEC.RootCert.Adaptive.raw_scale
#print axioms AEC.RootCert.Adaptive.raw_mul
#print axioms AEC.RootCert.Adaptive.raw_rat
#print axioms AEC.RootCert.Adaptive.raw_same
#print axioms AEC.RootCert.Adaptive.Row
#print axioms AEC.RootCert.Adaptive.entry
#print axioms AEC.RootCert.Adaptive.coord
#print axioms AEC.RootCert.Adaptive.entry_eq
#print axioms AEC.RootCert.Adaptive.positions
#print axioms AEC.RootCert.Adaptive.pivot
#print axioms AEC.RootCert.Adaptive.no_pivot
#print axioms AEC.RootCert.Adaptive.axpy
#print axioms AEC.RootCert.Adaptive.project
#print axioms AEC.RootCert.Adaptive.solve
#print axioms AEC.RootCert.Adaptive.space
#print axioms AEC.RootCert.Adaptive.col
#print axioms AEC.RootCert.Adaptive.project_spec
#print axioms AEC.RootCert.Adaptive.projected
#print axioms AEC.RootCert.Adaptive.solve_zero
#print axioms AEC.RootCert.Adaptive.solve_keeps
#print axioms AEC.RootCert.Adaptive.power
#print axioms AEC.RootCert.Adaptive.tile
#print axioms AEC.RootCert.Adaptive.power_eq
#print axioms AEC.RootCert.Adaptive.tile_eq
#print axioms AEC.RootCert.Adaptive.multiples
#print axioms AEC.RootCert.Adaptive.multiple_mem
#print axioms AEC.RootCert.Adaptive.frame
#print axioms AEC.RootCert.Adaptive.fit_multiple
#print axioms AEC.RootCert.Adaptive.columns
#print axioms AEC.RootCert.Adaptive.raw_residual
#print axioms AEC.RootCert.Adaptive.eventually_mem
#print axioms AEC.RootCert.Adaptive.zero_rows
#print axioms AEC.RootCert.Adaptive.same_of_raw
#print axioms AEC.RootCert.Adaptive.attempt
#print axioms AEC.RootCert.Adaptive.raw_neg
#print axioms AEC.RootCert.Adaptive.attempt_complete
