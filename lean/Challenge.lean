import RankSmoothingNOF

namespace Challenge

open RankSmoothingNOF.PersistentRank
open RankSmoothingNOF.SmoothingLadder
open RankSmoothingNOF.NOFAndMahaney

/-- 1. Persistent rank conservation + exponential-to-constant collapse (`7` vs `1` at `D = 3, a = 0`). -/
theorem persistent_rank_collapse :
    (∀ D f w a c : Nat, ∀ l : List Nat, Run D l f w a c →
      a + excess l = w ∧ c + l.sum = w ∧ a = c + l.length ∧ w ≤ D * f) ∧
    (∀ a D : Nat, 2 ≤ D → a + 1 < resetExp a D) ∧
    (resetExp 0 3 = 7) := by
  sorry

/-- 2. Recursive repeated-smoothing ladder (`1/6 → 3/17 → 18/97 → 108/557 → 648/3217 > 1/5 ↑ 1/4`)
    & universal hard `1/4` Chang wall. -/
theorem smoothing_ladder_chang_wall :
    (smoothTheta 0 = 1 / 6 ∧ smoothTheta 1 = 3 / 17 ∧ (1 / 5 : Rat) < smoothTheta 4) ∧
    (∀ r : Nat, smoothTheta r < smoothTheta (r + 1) ∧ smoothTheta r < 1 / 4) ∧
    (∀ ε : Rat, 0 < ε → ∃ r : Nat, 1 / 4 - ε < smoothTheta r ∧ smoothTheta r < 1 / 4) := by
  sorry

/-- 3. 3-Party NOF `Exactly-2M` corner-free lower bound + `E142-X-413` complexity transfer
    + Mahaney quadratic unary tally sparsity. -/
theorem nof_portal_and_mahaney_sparsity :
    (∀ M c R : Nat, NOFProtocol3 (2 * M + 1) (2 * M) c →
      (∀ S : Nat → Nat → Prop, [∀ x y, Decidable (S x y)] → IsCornerFree M S → countGrid M S ≤ R) →
      M * M ≤ 2 ^ c * R) ∧
    (∀ r : Nat → Nat, (∀ N, r N ≤ N) → ∀ L : Nat, tallyTotalCount r L ≤ (L + 1) * (L + 2) / 2) ∧
    (∀ L : Nat, 10 ≤ L → (L + 1) * (L + 2) / 2 < 2 ^ L) := by
  sorry

end Challenge
