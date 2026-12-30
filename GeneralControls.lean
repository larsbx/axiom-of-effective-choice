import Generate

set_option warningAsError true

namespace AEC.RootCert.Tests

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem rational_scale : kronecker [1/2,0,1/2] ([1,0,1],2,[0,1]) = true := by decide +kernel

theorem wrong_scale : kronecker [1/2,0,1/2] ([1,0,1],1,[0,1]) = false := by decide +kernel

theorem reducible : kronecker [-1,0,1] ([-1,0,1],1,[0,2]) = false := by decide +kernel

theorem duplicate_points : kronecker [-1,0,1] ([-1,0,1],1,[0,0]) = false := by decide +kernel

theorem too_short : kronecker [-1,0,1] ([-1,0,1],1,[0]) = false := by decide +kernel

theorem root_sample : kronecker [-1,0,1] ([-1,0,1],1,[0,1]) = false := by decide +kernel

theorem constant : kronecker [2,0] ([2],1,[]) = false := by decide +kernel

theorem valid_two : Valid [-2,0] :=
  (valid_iff _).mpr ⟨([-2,0,1],1,[1,-1]), by decide +kernel⟩

theorem linear_hit :
    verifyGeneral [-2,0] [[0,-1],[1]] ([([0,1],[])],[],[[1]],[]) = true := by decide +kernel

theorem missing_factor :
    verifyGeneral [-2,0] [[0,-1],[1]] ([],[],[[1]],[]) = false := by decide +kernel

theorem degree_too_small :
    excludes 2 (1,[-2,0],[-2,0,1],1,[1,-1]) = false := by decide +kernel

set_option maxHeartbeats 2400000 in
/-- The old bounded producer returns unknown on this input. -/
theorem shifted_quartic : verifyGeneral [-2,0] [[-3],[],[1]]
    ([],[(1,[1,0,-10,0],[1,0,-10,0,1],1,[0,2,-2,4])],
      [[-7,0,6],[0,4],[1]],[[10,0,1],[0,4]]) = true := by
  decide +kernel

open Polynomial ComplexCase

theorem sqrt_three_exclusion (z : ℂ) (hz : z^2 = 2) :
    ¬ ∃ w : ℂ, w^2 = 3 ∧ ∀ e : ℂ ≃+* ℂ, e z = z → e w = w := by
  have hi : Irreducible (ofCoeffList (monicCode [-2,0])) :=
    kronecker_sound (w := ([-2,0,1],1,[1,-1])) (by decide +kernel)
  have ha : aeval z (ofCoeffList (monicCode [-2,0])) = 0 := by
    norm_num [monicCode, ofCoeffList_cons]
    linear_combination hz
  have alg : IsAlgebraic ℚ z := ⟨_,hi.ne_zero,ha⟩
  have hm := minpoly.eq_of_irreducible_of_monic hi ha (monic_list [-2,0]).1
  let p : Equation := [[-3],[],[1]]
  have hp : equation z p ≠ 0 := by
    intro zero
    have h := ev_spec z 0 p
    rw [zero, map_zero] at h
    norm_num [p, ev, val, ofCoeffList_cons] at h
  rintro ⟨w,hw,fix⟩
  have root : aeval w (equation z p) = 0 := by
    rw [← ev_spec]
    norm_num [p, ev, val, ofCoeffList_cons]
    linear_combination hw
  obtain ⟨c,hc,_⟩ := general_field alg hm shifted_quartic (fixed_mem hp ⟨root,fix⟩) root
  exact List.not_mem_nil hc

end AEC.RootCert.Tests

#print axioms AEC.RootCert.Tests.rational_scale
#print axioms AEC.RootCert.Tests.wrong_scale
#print axioms AEC.RootCert.Tests.reducible
#print axioms AEC.RootCert.Tests.duplicate_points
#print axioms AEC.RootCert.Tests.too_short
#print axioms AEC.RootCert.Tests.root_sample
#print axioms AEC.RootCert.Tests.constant
#print axioms AEC.RootCert.Tests.valid_two
#print axioms AEC.RootCert.Tests.linear_hit
#print axioms AEC.RootCert.Tests.missing_factor
#print axioms AEC.RootCert.Tests.degree_too_small
#print axioms AEC.RootCert.Tests.shifted_quartic
#print axioms AEC.RootCert.Tests.sqrt_three_exclusion
