# Statement Fidelity Audit — `RankSmoothingNOF`

This audit confirms that every Lean 4 theorem statement in `RankSmoothingNOF` and `lean/Challenge.lean` faithfully encodes the intended mathematical statement in `paper/main.tex` without vacuous hypotheses, division-by-zero junk values, or hidden axioms.

- `Run D l f w a c` permits arbitrary finite interleavings of births, `List.Perm` reorderings, rank cuts, and terminal stops without fixing any coordinate ordering.
- `NOFProtocol3 bound target c` explicitly separates Alice `(y, z)`, Bob `(x, z)`, and Charlie `(x, y)` cylinder predicates and requires both completeness and soundness on all triples `< bound`.
- `mahaney_tally_quadratic_sparsity` holds for every function `r : Nat -> Nat` obeying `r N <= N` (including `r_k(N)` for every `k >= 2`).

## Palomar Challenge / Solution Target Alignment
All targets declared with `sorry` in `lean/Challenge.lean` are discharged cleanly in `lean/Solution.lean` with `-DwarningAsError=true` and zero `sorry`:
- `Challenge.persistent_rank_collapse`
- `Challenge.smoothing_ladder_chang_wall`
- `Challenge.nof_portal_and_mahaney_sparsity`
