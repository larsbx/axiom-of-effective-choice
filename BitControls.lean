import BitSelect
import FastControls

set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
namespace AEC.RootCert.Bit.Tests

theorem signed_cube : bounded [-2,0] [[-(-8/27)],[],[],[1]] =
    .found ⟨-18,27,0⟩ := by decide +kernel

theorem marked_power : bounded [-2,0] (target ⟨8,6,2⟩) = .found ⟨2,1,2⟩ := by
  decide +kernel

theorem zero : bounded [-2,0] (target ⟨0,0,4⟩) = .found ⟨0,1,0⟩ := by
  decide +kernel

theorem marked_absent : bounded [-2,0] [[0,-1],[],[1]] = .absent := by decide +kernel

theorem odd_degree : bounded [-2,0,0] [[-2],[],[1]] = .absent := by decide +kernel

theorem outside : bounded [-2,0] [[-3],[],[1]] = .unknown := by decide +kernel

theorem inside : bounded [1,-6] [[0,-1],[],[1]] = .unknown := by decide +kernel

theorem altered_middle : bounded [-2,0] [[-8],[1],[],[1]] = .unknown := by decide +kernel

theorem tamper : check (monicCode [-2,0]) (target ⟨8,6,2⟩) (decode ⟨3,1,2⟩) = false := by
  decide +kernel

theorem unit_fallback : Bit.select [1,-6] [[0,-1],[],[1]] Fast.Tests.valid_unit =
    Radix.select [1,-6] [[0,-1],[],[1]] Fast.Tests.valid_unit := fallback _ inside

theorem regular_family (a : ℚ) (k t : ℕ) (h : Nat.Coprime 2 (t+1)) :
    bounded [-2,0] (target ⟨a,(t+1)*k,t⟩) ≠ .unknown :=
  decided ⟨_,rfl,.inl ⟨dvd_mul_right _ k,h,.inr (by decide +kernel)⟩⟩

end AEC.RootCert.Bit.Tests

#print axioms AEC.RootCert.Bit.Tests.signed_cube
#print axioms AEC.RootCert.Bit.Tests.marked_power
#print axioms AEC.RootCert.Bit.Tests.zero
#print axioms AEC.RootCert.Bit.Tests.marked_absent
#print axioms AEC.RootCert.Bit.Tests.odd_degree
#print axioms AEC.RootCert.Bit.Tests.outside
#print axioms AEC.RootCert.Bit.Tests.inside
#print axioms AEC.RootCert.Bit.Tests.altered_middle
#print axioms AEC.RootCert.Bit.Tests.tamper
#print axioms AEC.RootCert.Bit.Tests.unit_fallback
#print axioms AEC.RootCert.Bit.Tests.regular_family
