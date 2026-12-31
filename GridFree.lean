import Recover

set_option warningAsError true

namespace AEC.RootCert.Radix
open Polynomial ComplexCase Adaptive
variable {z : ℂ} {low : Code} {p : Equation}

def systems (low : Code) (p : Equation) (c : ℚ) (b : Code) (n : ℕ) : List Row :=
  (pool low.length (clear b)).map fun u => reduce low p (shiftBy c u) n

def test (low : Code) (p : Equation) (n : ℕ) (s : ℕ × ℕ) : Option (List ProofCode) :=
  match relation low p s.1 s.2 with
  | none => none
  | some b =>
    if (sample (clear b)).natAbs.sqrt ≤ n^4 then
      let rows := systems low p s.2 b n
      if rows.all (fun r => same r.v []) then
        some ((rows.map fun r => Fast.localProof low p (solution r)).filter (check (monicCode low) p))
      else none
    else none

def jobs (n : ℕ) := (List.range (n+1)).product (List.range (n+1))

def stage (low : Code) (p : Equation) (n : ℕ) :=
  (jobs n).findSome? (test low p n)

theorem test_covers (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) {n : ℕ} {s : ℕ × ℕ}
    {cs : List ProofCode} (h : test low p n s = some cs) :
    Covers z (monicCode low) p cs := by
  intro a ha
  have root := sound (by rw [hm,minpoly.aeval]) ha
  unfold test at h
  cases hb : relation low p s.1 s.2 with
  | none => simp [hb] at h
  | some b =>
    obtain ⟨nb,e⟩ := relation_spec hm root hb
    let t := val z a.1 + (s.2 : ℚ)*z
    have alg : IsAlgebraic ℚ t := ⟨_,nb,e⟩
    have mem : t ∈ GeneratedField z := (GeneratedField z).add_mem (val_mem z a.1)
      ((GeneratedField z).mul_mem (by simp) (IntermediateField.mem_adjoin_simple_self ℚ z))
    have dvd := degree_divides hz hm (minpoly.irreducible alg.isIntegral)
      (minpoly.monic alg.isIntegral) mem (minpoly.aeval ℚ t)
    have pos : 0 < low.length := by
      rw [← (monic_list low).2]; unfold monicCode at hm; rw [hm]
      exact minpoly.natDegree_pos hz.isIntegral
    obtain ⟨u,hu,du⟩ := pool_complete nb (minpoly.irreducible alg.isIntegral)
      (minpoly.dvd ℚ t e) (Nat.le_of_dvd pos dvd)
    have hg : aeval (val z a.1) (equation z (shiftBy (s.2 : ℚ) u)) = 0 := by
      rw [← ev_spec,shiftBy_spec]
      exact aeval_eq_zero_of_dvd_aeval_eq_zero du (minpoly.aeval ℚ t)
    let r := reduce low p (shiftBy (s.2 : ℚ) u) n
    have hr : r ∈ systems low p s.2 b n := List.mem_map.mpr ⟨u,hu,rfl⟩
    rw [hb] at h
    dsimp only at h
    split at h
    · split at h
      · rename_i hrows
        cases h
        have hv := solution_eq hm root hg (n := n) (List.all_eq_true.mp hrows r hr)
        have hd : minpoly ℚ z ∣ ofCoeffList (substCode (solution r) p) := by
          apply minpoly.dvd
          rw [subst_spec,show val z (solution r) = _ from hv,root]
        obtain ⟨q,hq⟩ := hd
        have hc := (Fast.local_complete low p (solution r)).mpr
          ⟨q.coeffList.reverse,(check_spec _ _ _).mpr
            (by simpa only [hm,ofCoeffList_reverse_coeffList] using hq)⟩
        exact ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r,hr,rfl⟩,hc⟩,hc,hv⟩
      contradiction
    contradiction

theorem uniform {α : Type} (l : List α) (P : α → ℕ → Prop)
    (h : ∀ a ∈ l, ∃ N, ∀ n ≥ N, P a n) : ∃ N, ∀ n ≥ N, ∀ a ∈ l, P a n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨N,hN⟩ := h a List.mem_cons_self
    obtain ⟨M,hM⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨max N M,fun n hn b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl|h'
    · exact hN n (by omega)
    exact hM n (by omega) b h'

theorem stage_complete (h : NonzeroInput low p) : ∃ n, (stage low p n).isSome = true := by
  obtain ⟨z,hz,hm,hp⟩ := h
  obtain ⟨c,sep⟩ := separating hz hp
  obtain ⟨i,hi⟩ := relation_exists hz hm hp c
  obtain ⟨b,hb⟩ := hi i le_rfl
  obtain ⟨N,hN⟩ := uniform (pool low.length (clear b))
    (fun u n => same (reduce low p (shiftBy (c : ℚ) u) n).v [] = true)
    (fun _ hu => eventually_reduced hz hm
      (linear_span hz hm sep (pool_small hu).1 (pool_small hu).2))
  let n := N + i + c + (sample (clear b)).natAbs.sqrt + 1
  have bound : (sample (clear b)).natAbs.sqrt ≤ n^4 :=
    le_trans (show _ ≤ n by unfold n; omega) (Nat.le_self_pow (by decide) n)
  have ok : (systems low p c b n).all (fun r => same r.v []) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    exact hN n (by unfold n; omega) u hu
  refine ⟨n,?_⟩
  cases he : stage low p n with
  | some => rfl
  | none =>
    have bad := List.findSome?_eq_none_iff.mp he (i,c) (by simp [jobs,n]; omega)
    simp only [test,hb,ite_eq_left bound,ok,ite_true] at bad
    contradiction

def generateCover (low : Code) (p : Equation) (h : NonzeroInput low p) : List ProofCode :=
  (first (stage low p) (stage_complete h) 0 (Nat.zero_le _)).1

theorem generated_covers (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) (h : NonzeroInput low p) :
    Covers z (monicCode low) p (generateCover low p h) := by
  obtain ⟨_,he⟩ := (first (stage low p) (stage_complete h) 0 (Nat.zero_le _)).2
  obtain ⟨_,_,ok⟩ := List.exists_of_findSome?_eq_some he
  exact test_covers hz hm ok

end AEC.RootCert.Radix

#print axioms AEC.RootCert.Radix.systems
#print axioms AEC.RootCert.Radix.test
#print axioms AEC.RootCert.Radix.jobs
#print axioms AEC.RootCert.Radix.stage
#print axioms AEC.RootCert.Radix.test_covers
#print axioms AEC.RootCert.Radix.uniform
#print axioms AEC.RootCert.Radix.stage_complete
#print axioms AEC.RootCert.Radix.generateCover
#print axioms AEC.RootCert.Radix.generated_covers
