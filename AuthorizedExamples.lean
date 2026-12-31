import Authorized
import EvidenceGap
import Mathlib.Data.Finite.Perm

/-! Permissions for the interchangeable evidence of #10. -/
set_option warningAsError true

namespace AEC.Authorized.Examples
open MulAction Quantitative Gap

variable (n : ℕ) [NeZero n]

/-- A complete ordering of the n evidence values has trivial stabilizer.
This policy permits only complete orderings. -/
def rankings : Set (Scheme (Sym n)) :=
  cosets '' ({⊥} : Set (Subgroup (Sym n)))

/-- One named certificate has a larger stabilizer than a complete ordering
when there are at least three certificates. -/
def names : Set (Scheme (Sym n)) :=
  cosets '' ({stabilizer (Sym n) ((evidenceEquiv n).symm 0)} : Set (Subgroup (Sym n)))

theorem ranking_cost :
    IsLeast (Sizes (Pairs n) (rankings n)) n.factorial := by
  have card : Nat.card (Sym n) = n.factorial := by
    rw [Gap.Sym, Nat.card_perm, Nat.card_congr (evidenceEquiv n), Nat.card_fin]
  constructor
  · apply (index_spectrum (Pairs n) _ _).mpr
    exact ⟨⊥, rfl, ⟨(evidenceEquiv n).symm 0, bot_le⟩, Subgroup.index_bot.trans card⟩
  · intro k hk
    obtain ⟨H, hH, _, rfl⟩ := (index_spectrum (Pairs n) _ _).mp hk
    have e : H = ⊥ := hH
    rw [e, Subgroup.index_bot, card]

theorem naming_cost : IsLeast (Sizes (Pairs n) (names n)) n := by
  constructor
  · apply (index_spectrum (Pairs n) _ _).mpr
    let x := (evidenceEquiv n).symm 0
    refine ⟨stabilizer (Sym n) x, rfl, ⟨x, le_rfl⟩, ?_⟩
    rw [index_stabilizer, orbit_eq_univ, Set.ncard_univ, Nat.card_congr (evidenceEquiv n),
      Nat.card_fin]
  · intro k hk
    exact (exact_costs n).2.1.ge.trans (unrestricted_bound _ _ hk).1

/-- Even an arbitrarily large alphabet of invariant labels cannot select
a pair. A single fixed mark suffices to block the entire decoder. -/
theorem fixed_mark_blocks (hn : 1 < n) (P : Set (Scheme.{0,0} (Sym n)))
    (fixed : ∀ S ∈ P, ∃ m : S.Mark, ∀ g : Sym n, g • m = m) :
    ∀ b, ¬ Fits (Pairs n) P b := by
  apply (impossible_iff _ _).mpr
  intro S hs
  obtain ⟨m, hm⟩ := fixed S hs
  refine ⟨m, fun x hx => ?_⟩
  have z := (zero_bits_iff (Sym n) (Pairs n)).mpr
    ⟨x, fun g => mem_stabilizer_iff.mp (hx (mem_stabilizer_iff.mpr (hm g)))⟩
  rw [(exact_costs n).2.2] at z
  exact (Nat.clog_pos (by decide : 1 < 2) hn).ne' z

/-- Offering an invariant default as a cheaper alternative to a ranking
does not reduce the threshold. The policy choice precedes the mark. -/
theorem default_or_ranking (hn : 1 < n) (b : ℕ) :
    Fits (Pairs n) (cosets '' ({⊤, ⊥} : Set (Subgroup (Sym n)))) b ↔
      n.factorial ≤ 2^b := by
  have hr := minimum_values _ _ (ranking_cost n) (2^b)
  rw [← hr, ← fits_iff, rankings, coset_budget, coset_budget]
  constructor
  · rintro ⟨H, hH, c, e⟩
    rcases hH with h | h
    · have top : H = ⊤ := h
      subst H
      obtain ⟨x, hx⟩ := c
      have z := (zero_bits_iff (Sym n) (Pairs n)).mpr
        ⟨x, fun g => mem_stabilizer_iff.mp (hx (Subgroup.mem_top g))⟩
      rw [(exact_costs n).2.2] at z
      exact ((Nat.clog_pos (by decide : 1 < 2) hn).ne' z).elim
    · exact ⟨H, h, c, e⟩
  · rintro ⟨H, h, c, e⟩
    exact ⟨H, Or.inr h, c, e⟩

theorem factorial_lower (t : ℕ) : 2^t ≤ (t+1).factorial := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_comm, Nat.factorial_succ (t+1)]
    exact Nat.mul_le_mul (by omega) ih

/-- The cost of a ranking can exceed the cost of a name by more than
any prescribed number of bits, even though both policies permit selection. -/
theorem unbounded_overhead (b : ℕ) :
    ∃ (m : ℕ) (_ : NeZero m) (k : ℕ),
      Fits (Pairs m) (names m) k ∧ ¬ Fits (Pairs m) (rankings m) (k+b) ∧
      Fits (Pairs m) (rankings m) (Nat.clog 2 m.factorial) := by
  have growth : 2*b+4 ≤ 2^(b+2) := by
    induction b with
    | zero => decide
    | succ b ih => rw [Nat.pow_succ _ (b+2)]; omega
  let m := 2^(b+2)
  refine ⟨m, inferInstance, b+2, ?_⟩
  rw [Authorized.minimum_bits _ _ (naming_cost m),
    Authorized.minimum_bits _ _ (ranking_cost m),
    Authorized.minimum_bits _ _ (ranking_cost m)]
  refine ⟨(Nat.clog_pow 2 (b+2) (by decide)).le, not_le.mpr ?_, le_rfl⟩
  rw [Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
  have hm : b+2+b < m-1 := by unfold m; omega
  apply lt_of_lt_of_le ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hm)
  have h := factorial_lower (m-1)
  rwa [Nat.sub_add_cancel (show 1 ≤ m by unfold m; omega)] at h

theorem four_control :
    Fits (Pairs 4) (names 4) 2 ∧
    ¬ Fits (Pairs 4) (rankings 4) 4 ∧ Fits (Pairs 4) (rankings 4) 5 := by
  simp only [fits_iff, minimum_values _ _ (naming_cost 4), minimum_values _ _ (ranking_cost 4)]
  decide

end AEC.Authorized.Examples

#print axioms AEC.Authorized.Examples.rankings
#print axioms AEC.Authorized.Examples.names
#print axioms AEC.Authorized.Examples.ranking_cost
#print axioms AEC.Authorized.Examples.naming_cost
#print axioms AEC.Authorized.Examples.fixed_mark_blocks
#print axioms AEC.Authorized.Examples.default_or_ranking
#print axioms AEC.Authorized.Examples.factorial_lower
#print axioms AEC.Authorized.Examples.unbounded_overhead
#print axioms AEC.Authorized.Examples.four_control
