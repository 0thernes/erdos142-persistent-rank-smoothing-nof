import RankSmoothingNOF

namespace Challenge

open RankSmoothingNOF.PersistentRank
open RankSmoothingNOF.SmoothingLadder
open RankSmoothingNOF.NOFAndMahaney

theorem persistent_rank_collapse :
    (∀ D f w a c : Nat, ∀ l : List Nat, Run D l f w a c →
      a + excess l = w ∧ c + l.sum = w ∧ a = c + l.length ∧ w ≤ D * f) ∧
    (∀ a D : Nat, 2 ≤ D → a + 1 < resetExp a D) ∧
    (resetExp 0 3 = 7) :=
  ⟨fun _ _ _ _ _ _ p =>
    let ⟨h1, h2, h3, _, h5⟩ := persistent_conservation p
    ⟨h1, h2, h3, h5⟩,
   fun a D hD => (reset_vs_persistent_exp_gap.2.1 a D hD).2,
   reset_vs_persistent_exp_gap.2.2.1⟩

theorem smoothing_ladder_chang_wall :
    (smoothTheta 0 = 1 / 6 ∧ smoothTheta 1 = 3 / 17 ∧ (1 / 5 : Rat) < smoothTheta 4) ∧
    (∀ r : Nat, smoothTheta r < smoothTheta (r + 1) ∧ smoothTheta r < 1 / 4) ∧
    (∀ ε : Rat, 0 < ε → ∃ r : Nat, 1 / 4 - ε < smoothTheta r ∧ smoothTheta r < 1 / 4) :=
  ⟨⟨repeated_smoothing_ladder_and_chang_wall.1.1,
    repeated_smoothing_ladder_and_chang_wall.1.2.1,
    repeated_smoothing_ladder_and_chang_wall.1.2.2.2.2.2.2⟩,
   repeated_smoothing_ladder_and_chang_wall.2.1,
   repeated_smoothing_ladder_and_chang_wall.2.2⟩

theorem nof_portal_and_mahaney_sparsity :
    (∀ M c R : Nat, NOFProtocol3 (2 * M + 1) (2 * M) c →
      (∀ S : Nat → Nat → Prop, [∀ x y, Decidable (S x y)] → IsCornerFree M S → countGrid M S ≤ R) →
      M * M ≤ 2 ^ c * R) ∧
    (∀ r : Nat → Nat, (∀ N, r N ≤ N) → ∀ L : Nat, tallyTotalCount r L ≤ (L + 1) * (L + 2) / 2) ∧
    (∀ L : Nat, 10 ≤ L → (L + 1) * (L + 2) / 2 < 2 ^ L) :=
  ⟨fun _ _ _ P hR => (cfl_nof_lower_bound_and_transfer P hR).1,
   mahaney_tally_quadratic_sparsity.2.1,
   mahaney_tally_quadratic_sparsity.2.2⟩

end Challenge
