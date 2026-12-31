import AdaptiveGenerate
import FastControls

set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace AEC.RootCert.Adaptive.Tests

theorem denominator_clear : clear [1/2,-2/3,1] = [3,-4,6] := by decide +kernel

theorem no_degree_gain : factors 2 0 [-211,0,1] = [] := by decide +kernel

theorem too_small : relation [-2,0] [[0,-1],[],[1]] 1 0 = none := by decide +kernel

theorem linear_relation : relation [-2,0] [[-1],[1]] 1 0 = some [-1,1] := by decide +kernel

theorem tiny_cover : (arithmetic [-2,0] [[2]] 1).map (verifyGeneral [-2,0] [[2]]) =
    some true := by decide +kernel

theorem widening : (budget [-2,0] (List.replicate 11 []) 0).dimension = 12 ∧
    (budget [-2,0] (List.replicate 11 []) 1).dimension = 20 := by decide +kernel

theorem valid_rational : Valid [0] :=
  (valid_iff _).mpr ⟨([0,1],1,[1]), by decide +kernel⟩

end AEC.RootCert.Adaptive.Tests

#print axioms AEC.RootCert.Adaptive.Tests.denominator_clear
#print axioms AEC.RootCert.Adaptive.Tests.no_degree_gain
#print axioms AEC.RootCert.Adaptive.Tests.too_small
#print axioms AEC.RootCert.Adaptive.Tests.linear_relation
#print axioms AEC.RootCert.Adaptive.Tests.tiny_cover
#print axioms AEC.RootCert.Adaptive.Tests.widening
#print axioms AEC.RootCert.Adaptive.Tests.valid_rational
