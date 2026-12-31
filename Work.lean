import Direct

set_option warningAsError true

namespace AEC.RootCert.Radix
open Adaptive

/-- Count calls to project, including the target. Empty pivot rows cost no projections. -/
def counted : ℕ → List Row → Row → Row × ℕ
  | 0, _, t | _, [], t => (t,0)
  | k+1, b :: bs, t =>
    match pivot b.v with
    | none => counted k bs t
    | some j =>
      let ans := counted k (bs.map (project j b)) (project j b t)
      (ans.1,bs.length+1+ans.2)

theorem counted_spec (k : ℕ) (bs : List Row) (t : Row) :
    (counted k bs t).1 = solve k bs t ∧
    2 * (counted k bs t).2 ≤ bs.length * (bs.length + 1) := by
  induction k generalizing bs t with
  | zero => simp [counted,solve]
  | succ k ih =>
    cases bs with
    | nil => simp [counted,solve]
    | cons b bs =>
      rw [counted,solve]
      cases he : pivot b.v with
      | none =>
        have h := ih bs t
        exact ⟨h.1,h.2.trans (Nat.mul_le_mul (by simp) (by simp))⟩
      | some j =>
        have h := ih (bs.map (project j b)) (project j b t)
        rw [List.length_map] at h
        refine ⟨h.1,?_⟩
        simp only [List.length_cons]
        nlinarith [h.2]

theorem pool_bound (d : ℕ) (l : List ℤ) :
    (pool d l).length ≤ 2 * (2 * (sample l).natAbs.sqrt + 1) := by
  unfold pool
  apply (List.length_filter_le _ _).trans
  rw [List.length_map]
  have two (xs : List ℤ) (v : ℤ) :
      (xs.flatMap fun a => [a,v/a]).length = 2 * xs.length := by
    induction xs <;> simp [*,Nat.mul_add,add_comm]; omega
  rw [pairs,two]
  apply Nat.mul_le_mul_left
  exact (List.length_filter_le _ _).trans (by simp [integers])

theorem multiples_length (g : Equation) (k : ℕ) (tag : Bool) :
    (multiples k g tag).length = k*k := by
  simp [multiples,List.length_flatMap]

theorem matrix_length (low : Code) (p g : Equation) (k : ℕ) :
    (matrix low p g k).length = 3*k*k+k := by
  simp only [matrix,columns,List.length_append,multiples_length,basis,List.length_map,List.length_range]
  ring

theorem relation_length (low : Code) (p : Equation) (i j : ℕ) (c : ℚ) :
    (columns low p i ++ powers c j).length = 2*i*i+j := by
  simp only [columns,List.length_append,multiples_length,powers,List.length_map,List.length_range]
  ring

def charge (bs : List Row) (t : Row) := (counted bs.length bs t).2

def rowCap (n : ℕ) := 3*n*n+n
def scanCap (n : ℕ) := 2*n^4+1
def cap (n : ℕ) := (n+1+2*scanCap n) * (rowCap n * (rowCap n+1))

theorem charge_le {bs : List Row} {n : ℕ} (h : bs.length ≤ rowCap n) (t : Row) :
    2 * charge bs t ≤ rowCap n * (rowCap n+1) :=
  (counted_spec _ bs t).2.trans (Nat.mul_le_mul h (Nat.add_le_add_right h 1))

theorem total_le {α : Type} (xs : List α) (f : α → ℕ) (b : ℕ)
    (h : ∀ x ∈ xs, 2 * f x ≤ b) : 2 * (xs.map f).sum ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    omega

/-- Charge every degree in the relation search, even after an early hit.
    Only charge recovery when the sample is admitted. -/
def work (low : Code) (p : Equation) (n : ℕ) (s : ℕ × ℕ) : ℕ :=
  let a := ((List.range (s.1+1)).map fun j =>
    charge (columns low p s.1 ++ powers s.2 j) (target s.2 j)).sum
  let t := match relation low p s.1 s.2 with
    | none => 0
    | some b =>
      if (sample (clear b)).natAbs.sqrt ≤ n^4 then
        ((pool low.length (clear b)).map fun u =>
          charge (matrix low p (shiftBy s.2 u) n) variableRow).sum
      else 0
  a + t

theorem work_le (low : Code) (p : Equation) (n : ℕ) (s : ℕ × ℕ)
    (hs : s ∈ jobs n) : 2 * work low p n s ≤ cap n := by
  have h : s.1 ≤ n := by simpa [jobs] using (List.mem_product.mp hs).1
  let b := rowCap n * (rowCap n+1)
  unfold work cap
  dsimp only
  rw [Nat.mul_add,Nat.add_mul]
  apply Nat.add_le_add
  · refine (total_le _ _ b ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro j hj
      apply charge_le
      rw [relation_length,rowCap]
      have hj' := List.mem_range.mp hj
      nlinarith
    simp [h]
  split
  · simp
  · rename_i l _
    split
    · rename_i ok
      refine (total_le _ _ b ?_).trans (Nat.mul_le_mul_right _ ?_)
      · intro u _
        exact charge_le (matrix_length _ _ _ _).le _
      exact (pool_bound _ _).trans (by unfold scanCap; omega)
    simp

def stageWork (low : Code) (p : Equation) (n : ℕ) :=
  ((jobs n).map (work low p n)).sum

theorem stage_bound (low : Code) (p : Equation) (n : ℕ) :
    2 * stageWork low p n ≤ (n+1)^2 * cap n := by
  simpa [jobs,pow_two,stageWork,List.product,List.length_flatMap] using total_le (jobs n) (work low p n) (cap n) (work_le low p n)


/-- Projection bound for the entire prefix up to and including stage N. -/
theorem prefix_bound (low : Code) (p : Equation) (N : ℕ) :
    2 * ((List.range (N+1)).map (stageWork low p)).sum ≤ (N+1)^3 * cap N := by
  have e := total_le (List.range (N+1)) (stageWork low p) ((N+1)^2 * cap N)
    (fun n hn => (stage_bound low p n).trans (by
      have h := Nat.le_of_lt_succ (List.mem_range.mp hn)
      unfold cap scanCap rowCap
      gcongr))
  rw [List.length_range] at e
  exact e.trans_eq (by ring)

theorem scan_bound (l : List ℤ) (n : ℕ) (h : (sample l).natAbs.sqrt ≤ n^4) :
    (integers (sample l).natAbs.sqrt).length ≤ scanCap n := by
  simp only [integers,List.length_map,List.length_range,scanCap]
  omega

theorem probe_bound (low : Code) (p f : Equation) :
    (centroid f :: Fast.probes low p).length + (offsets p.length).length ≤ 2*p.length+8 := by
  have e : (Fast.probes low p).length ≤ 6 := by
    unfold Fast.probes
    split
    · simp
    · simp
    unfold Fast.probes.special
    split <;> simp
    split <;> simp
  simp only [List.length_cons,offsets,integers,List.length_map,List.length_range]
  omega

end AEC.RootCert.Radix

#print axioms AEC.RootCert.Radix.counted
#print axioms AEC.RootCert.Radix.counted_spec
#print axioms AEC.RootCert.Radix.pool_bound
#print axioms AEC.RootCert.Radix.multiples_length
#print axioms AEC.RootCert.Radix.matrix_length
#print axioms AEC.RootCert.Radix.relation_length
#print axioms AEC.RootCert.Radix.charge
#print axioms AEC.RootCert.Radix.rowCap
#print axioms AEC.RootCert.Radix.scanCap
#print axioms AEC.RootCert.Radix.cap
#print axioms AEC.RootCert.Radix.charge_le
#print axioms AEC.RootCert.Radix.total_le
#print axioms AEC.RootCert.Radix.work
#print axioms AEC.RootCert.Radix.work_le
#print axioms AEC.RootCert.Radix.stageWork
#print axioms AEC.RootCert.Radix.stage_bound
#print axioms AEC.RootCert.Radix.prefix_bound
#print axioms AEC.RootCert.Radix.scan_bound
#print axioms AEC.RootCert.Radix.probe_bound
