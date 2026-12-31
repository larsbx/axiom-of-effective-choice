import Work
import FastControls

set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace AEC.RootCert.Radix.Tests

theorem negative_digits : digits 4 4 (-694) = [-1,4,0,-1] := by decide +kernel

theorem recover_factor : [-1,1] ∈ pool 1 [-1,0,1] := by decide +kernel

theorem zero_budget : stage [0] [[-1],[1]] 0 = none := by decide +kernel

theorem repeated_mean :
    (direct [-2,0] [[9],[-6],[1]]).bind Sum.getLeft? = some ([3],[]) := by decide +kernel

theorem tiny_exclusion :
    (direct [0] [[-2],[],[1]]).map (validDirect [0] [[-2],[],[1]]) =
      some true := by decide +kernel

end AEC.RootCert.Radix.Tests

#print axioms AEC.RootCert.Radix.Tests.negative_digits
#print axioms AEC.RootCert.Radix.Tests.recover_factor
#print axioms AEC.RootCert.Radix.Tests.zero_budget
#print axioms AEC.RootCert.Radix.Tests.repeated_mean
#print axioms AEC.RootCert.Radix.Tests.tiny_exclusion
