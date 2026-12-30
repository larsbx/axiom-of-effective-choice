import CoverageFixtures

set_option warningAsError true
set_option maxHeartbeats 2000000

namespace AEC.CoverageTests
open AEC.RootCert

theorem missingEvidence : resolve [-2,0] [[0,-1],[],[1]] [] none = .unknown := by
  decide +kernel

theorem alteredMultiplier : resolve [-2,0] [[0,-1],[],[1]] []
    (some {negativeProof with multiplier := [[0,-1],[],[1]]}) = .unknown := by
  decide +kernel

theorem alteredCorrection : resolve [-2,0] [[0,-1],[],[1]] []
    (some {negativeProof with correction := [[2]]}) = .unknown := by
  decide +kernel

theorem wrongGenerator : resolve [1,-6] [[0,-1],[],[1]] []
    (some negativeProof) = .unknown := by decide +kernel

theorem missingSign : verifyCover [1,-6] [[0,-1],[],[1]] [([-1/2,1/2],[1/4])]
    positiveProof = false := by decide +kernel

theorem wrongQuotient : verifyCover [1,-6] [[0,-1],[],[1]]
    [([-1/2,1/2],[0]),([1/2,-1/2],[1/4])] positiveProof = false := by decide +kernel

theorem repeatedRootDropped : verifyCover [-2,0]
    [[0,0,0,-1],[0,0,2],[0,-1,1],[0,-2],[1]] [([0,1],[])] mixedProof = false := by
  decide +kernel

/-- The identity is exact, but the excluded polynomial actually has a root in K. -/
theorem dividingDegree : resolve [-2,0] [[-2],[],[1]] []
    (some ⟨[⟨2,[-2,0],[]⟩],[[1]],[]⟩) = .unknown := by decide +kernel

/-- A composite divisor must not certify the reducible polynomial Y³ - 8. -/
theorem composite : resolve [-2,0] [[-8],[],[],[1]] []
    (some ⟨[⟨4,[-8,0,0],[]⟩],[[1]],[]⟩) = .unknown := by decide +kernel

theorem squareDivides : blockOK 2 ⟨2,[-8,0,0],[]⟩ = false := by decide +kernel
theorem nondivisible : blockOK 2 ⟨2,[-2,1,0],[]⟩ = false := by decide +kernel
theorem zeroDegree : blockOK 2 ⟨2,[],[]⟩ = false := by decide +kernel

theorem badShift : resolve [-2,0] [[-2],[3],[3],[1]] []
    (some {translatedProof with excluded := [⟨3,[-3,0,0],[2]⟩]}) = .unknown := by
  decide +kernel

theorem validHitSurvives : resolve [1,-6] [[0,-1],[],[1]]
    [([-1/2,1/2],[0]),([1/2,-1/2],[1/4])] (some negativeProof) =
      .found ([1/2,-1/2],[1/4]) := by decide +kernel

end AEC.CoverageTests

#print axioms AEC.CoverageTests.missingEvidence
#print axioms AEC.CoverageTests.alteredMultiplier
#print axioms AEC.CoverageTests.alteredCorrection
#print axioms AEC.CoverageTests.wrongGenerator
#print axioms AEC.CoverageTests.missingSign
#print axioms AEC.CoverageTests.wrongQuotient
#print axioms AEC.CoverageTests.repeatedRootDropped
#print axioms AEC.CoverageTests.dividingDegree
#print axioms AEC.CoverageTests.composite
#print axioms AEC.CoverageTests.squareDivides
#print axioms AEC.CoverageTests.nondivisible
#print axioms AEC.CoverageTests.zeroDegree
#print axioms AEC.CoverageTests.badShift
#print axioms AEC.CoverageTests.validHitSurvives
