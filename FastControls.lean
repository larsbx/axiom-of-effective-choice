import GeneralControls
import FastGenerate

set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace AEC.RootCert.Fast.Tests

theorem valid_unit : Valid [1,-6] :=
  (valid_iff _).mpr ⟨([1,-6,1],1,[0,6]), by decide +kernel⟩

theorem valid_cubic : Valid [-2,0,0] :=
  (valid_iff _).mpr ⟨([-2,0,0,1],1,[1,0,-1]), by decide +kernel⟩

theorem positive : (evidence? {} [1,-6] [[0,-1],[],[1]]).bind Sum.getLeft? =
    some ([-1/2,1/2],[1/4]) := by decide +kernel

theorem field_inverse :
    (cover? {} [-2,0] [[-1,1],[0,1]]).map Prod.fst =
      some [([-1,1/2],[1/2])] := by decide +kernel

theorem rational_relation :
    relation [-2,0,1] [[-3],[],[1]] 1 = some [1,0,-10,0,1] := by decide +kernel

theorem cutoff_is_miss :
    evidence? {dimension := 3} [-2,0] [[-3],[],[1]] = none := by decide +kernel

theorem unshifted_relation :
    relation [-2,0,1] [[-3],[],[1]] 0 = some [-3,0,1] := by decide +kernel

theorem collision_only :
    cover? {shifts := [0],radius := 2} [-2,0] [[-3],[],[1]] = none := by decide +kernel

theorem generated_shift :
    (cover? {radius := 4} [-2,0] [[-3],[],[1]]).map (fun g => (g.1.length,g.2.1.map Prod.fst)) =
      some (0,[1]) := by decide +kernel

theorem zero_has_no_cover : cover? {} [-2,0] [[-2,0,1]] = none := by decide +kernel

theorem repeated :
    (cover? {} [-2,0] [[1],[-2],[1]]).map Prod.fst =
      some [([1],[]),([1],[])] := by decide +kernel

theorem fast_miss_falls_back (h : Valid [-2,0]) :
    generate {dimension := 3} [-2,0] [[-3],[],[1]] h =
      RootCert.generate [-2,0] [[-3],[],[1]] [] h := by
  rw [generate,cutoff_is_miss]

theorem split_input : NonzeroInput [-2,0] [[-2],[],[1]] := by
  obtain ⟨z,hz,hm⟩ := RootCert.Tests.valid_two
  refine ⟨z,hz,hm,fun h => ?_⟩
  have e := ev_spec z 0 [[-2],[],[1]]
  rw [h, map_zero] at e
  norm_num [ev, val, Polynomial.ofCoeffList_cons] at e

end AEC.RootCert.Fast.Tests

#print axioms AEC.RootCert.Fast.Tests.valid_unit
#print axioms AEC.RootCert.Fast.Tests.valid_cubic
#print axioms AEC.RootCert.Fast.Tests.positive
#print axioms AEC.RootCert.Fast.Tests.field_inverse
#print axioms AEC.RootCert.Fast.Tests.rational_relation
#print axioms AEC.RootCert.Fast.Tests.cutoff_is_miss
#print axioms AEC.RootCert.Fast.Tests.unshifted_relation
#print axioms AEC.RootCert.Fast.Tests.collision_only
#print axioms AEC.RootCert.Fast.Tests.generated_shift
#print axioms AEC.RootCert.Fast.Tests.zero_has_no_cover
#print axioms AEC.RootCert.Fast.Tests.repeated
#print axioms AEC.RootCert.Fast.Tests.fast_miss_falls_back
#print axioms AEC.RootCert.Fast.Tests.split_input
