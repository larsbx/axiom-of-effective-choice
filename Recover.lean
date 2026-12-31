import Radix
import Separate

set_option warningAsError true

namespace AEC.RootCert.Radix
open Polynomial ComplexCase Adaptive
variable {z : ℂ} {low : Code} {p : Equation}

def basis (n : ℕ) : List Row :=
  (List.range n).map fun j => { v := tile 0 j, b := power j }

def matrix (low : Code) (p g : Equation) (n : ℕ) :=
  (columns low p n ++ multiples n g true) ++ basis n

def variableRow : Row := {v := [[],[1]]}

def reduce (low : Code) (p g : Equation) (n : ℕ) :=
  let bs := matrix low p g n
  solve bs.length bs variableRow

theorem coordinates {bs : List Row} {n : ℕ} (hs : basis n ⊆ bs)
    (r : Code) (hr : (ofCoeffList r).natDegree < n) :
    raw [r] ∈ space bs := by
  simp only [raw_cons,raw_nil,mul_zero,add_zero]
  rw [(ofCoeffList r).as_sum_range_C_mul_X_pow,map_sum]
  apply Submodule.sum_mem
  intro i hi
  have hc := col (hs (List.mem_map.mpr ⟨i,List.mem_range.mpr
    (lt_of_lt_of_le (Finset.mem_range.mp hi) hr),rfl⟩))
  change raw (tile 0 i) ∈ space bs at hc
  rw [tile_eq,pow_zero,mul_one] at hc
  convert (space bs).smul_mem ((ofCoeffList r).coeff i) hc using 1
  rw [map_mul, Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.algebraMap_apply,
      Algebra.algebraMap_self_apply]

theorem eventually_reduced (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) {g : Equation}
    (lin : ∃ (r : Code) (a b : (GeneratedField z)[X]),
      X = C (coeffAt z r) + equation z p * a + equation z g * b) :
    ∃ N, ∀ n ≥ N, same (reduce low p g n).v [] = true := by
  obtain ⟨r,a,b,eq⟩ := lin
  obtain ⟨v,rfl⟩ := equation_surjective hz b
  let diff := eadd variableRow.v (eneg (eadd [r] (emul g v)))
  have dvd : equation z p ∣ equation z diff := by
    refine ⟨a,?_⟩
    apply equation_ext
    intro y
    have h := congrArg (aeval y) eq
    rw [aeval_X,map_add,map_add,aeval_C,map_mul,map_mul] at h
    rw [← ev_spec,ev_add,eneg,ev_scale,ev_add,ev_mul,ev_spec z y g,ev_spec z y v,map_mul]
    simp [variableRow,ev,val,ofCoeffList_cons]
    change y = (val z r + aeval y (equation z p) * aeval y a) +
      aeval y (equation z g) * aeval y (equation z v) at h
    unfold val at h
    linear_combination h
  obtain ⟨N,hN⟩ := eventually_mem hz hm dvd
  refine ⟨max N (max (frame (raw v)) ((ofCoeffList r).natDegree+1)),fun n hn => ?_⟩
  apply same_of_raw
  rw [raw_nil]
  apply solve_zero _ _ _ le_rfl
  let bs := matrix low p g n
  have sub : columns low p n ⊆ bs :=
    List.Subset.trans (List.subset_append_left _ _) (List.subset_append_left _ _)
  have ed : raw diff ∈ space bs := by
    apply Submodule.span_mono _ (hN n (by omega))
    rintro _ ⟨b,hb,rfl⟩
    exact ⟨b,sub hb,rfl⟩
  rw [raw_add,raw_neg,raw_add,raw_mul] at ed
  rw [← sub_eq_add_neg] at ed
  have er : raw [r] ∈ space bs := coordinates (n := n) (List.subset_append_right _ _) r (by omega)
  have em : raw g * raw v ∈ space bs := fit_multiple (n := n) (g := g) (tag := true)
    (List.Subset.trans (List.subset_append_right _ _) (List.subset_append_left _ _)) (by omega)
  exact (Submodule.sub_mem_iff_left _ (Submodule.add_mem _ er em)).mp ed

def solution (s : Row) : Code := times [-1] s.b

theorem solution_eq {g : Equation} {n : ℕ} {w : ℂ}
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z)
    (hp : aeval w (equation z p) = 0) (hg : aeval w (equation z g) = 0)
    (ok : same (reduce low p g n).v [] = true) :
    val z (solution (reduce low p g n)) = w := by
  let P := fun (x : Row) (d : ℚ) => ev z w x.v = (d : ℂ)*w + val z x.b
  have add : ∀ x y a d, P x d → P y 0 → P (axpy a x y) d := by
    intro x y a d hx hy
    simp only [P,axpy,ev_add,ev_scale,plus] at *
    simp [val,ofCoeffList_cons,hx,hy,times_spec]
    ring
  have cols : ∀ x ∈ matrix low p g n, P x 0 := by
    intro b hb
    rcases List.mem_append.mp hb with h|h
    · rcases List.mem_append.mp h with h|h
      · rcases List.mem_append.mp h with h|h <;>
          obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h <;>
          obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
        · simp [P,ev_mul,ev_spec z w p,hp,val]
        · simp [P,ev_mul,ev,val,hm,minpoly.aeval]
      obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      simp [P,ev_mul,ev_spec z w g,hg,val]
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    simp [P,tile,ev]
  have h : P (reduce low p g n) 1 := solve_keeps P add _ _ _ cols
    (by simp [P,variableRow,ev,val,ofCoeffList_cons])
  have zero := same_sound z w _ _ ok
  simp only [P,zero,ev,Rat.cast_one,one_mul] at h
  simp [solution,val,times_spec,ofCoeffList_cons]
  unfold val at h
  linear_combination h

end AEC.RootCert.Radix

#print axioms AEC.RootCert.Radix.basis
#print axioms AEC.RootCert.Radix.matrix
#print axioms AEC.RootCert.Radix.variableRow
#print axioms AEC.RootCert.Radix.reduce
#print axioms AEC.RootCert.Radix.coordinates
#print axioms AEC.RootCert.Radix.eventually_reduced
#print axioms AEC.RootCert.Radix.solution
#print axioms AEC.RootCert.Radix.solution_eq
