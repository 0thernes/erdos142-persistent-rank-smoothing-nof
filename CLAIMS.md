# Claims Ledger — `RankSmoothingNOF`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomalies #02, #13, #36, and #38 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | Exact 2x2 block-triangular inversion, 5-part persistent rank conservation (a + excess l = w = c + sum l, a = c + |l|, |l| <= f, w <= Df), tight horizon max(a,c) <= D*T*d_0, exponential reset collapse (7 vs 1 at D=3, a=0), and exact iterated width-degree savings | Lean 4.35.0 kernel (`PersistentRank.blockTri_inv_and_preserve`..`persistent_iterated_degree_savings`) | Kernel-proved (3 theorems zero Classical.choice) |
| C2 | Dual recursive smoothing ladders with Bernoulli-proved Archimedean convergence: popular-vertex ladder (1/6 -> 3/17 -> 9/49 up to 1/5) and repeated-smoothing ladder (1/6 -> 3/17 -> 18/97 -> 108/557 -> 648/3217 > 1/5 up to hard 1/4 Chang wall), L^4 floor unbreachability, 164*3 < 29*17, and arbitrary m-zone entropy drift | Lean 4.35.0 kernel (`SmoothingLadder.bernoulli_rat`..`multi_zone_entropy_drift`) | Kernel-proved ([propext, Classical.choice, Quot.sound]) |
| C3 | Exact 3-party NOF Exactly-2M corner-free lower bound (M^2 <= 2^c * R), E142-X-413 complexity transfer (R * 2^L <= M^2 -> L <= c), exact converse 3-AP-free coloring -> 3-party NOF protocol for Exactly-N, and 3-AP-free -> corner-free embedding | Lean 4.35.0 kernel (`NOFAndMahaney.cfl_nof_slices_corner_free`..`threeAPFree_to_cornerFree`) | Kernel-proved (3 theorems zero Classical.choice) |
| C4 | Exact Mahaney quadratic unary tally sparsity (<= floor(L/2)+1 at length L, <= (L+1)(L+2)/2 at length <= L, < 2^L for all L >= 10) and effective Delta^0_2 modulus limit uniqueness | Lean 4.35.0 kernel (`NOFAndMahaney.mahaney_tally_quadratic_sparsity`, `effective_delta02_limit_unique`) | Kernel-proved (sparsity zero Classical.choice) |
| C5 | Independent Python oracle exhaustively checking NOF protocols on [0..N]^3 (N=1..9), smoothing ladders, persistent runs, and Mahaney counts | Independent Python oracle (`scripts/verify_rank_smoothing_nof_oracle.py`) | Computationally cross-checked (100% match) |
