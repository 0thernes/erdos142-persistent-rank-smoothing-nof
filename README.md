# Persistent Rank Conservation, Smoothing Ladders & 3-Party NOF Portal

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-persistent-rank-smoothing-nof](https://github.com/0thernes/erdos142-persistent-rank-smoothing-nof)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomalies #02, #13, #36, and #38 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true RankSmoothingNOF/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh RankSmoothingNOF
```

Verbatim `#print axioms` output (`RankSmoothingNOF/VerifyAxioms.lean`):
```text
'RankSmoothingNOF.PersistentRank.blockTri_inv_and_preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankSmoothingNOF.PersistentRank.persistent_conservation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankSmoothingNOF.PersistentRank.persistent_horizon' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankSmoothingNOF.PersistentRank.resetExp_rec' depends on axioms: [propext, Quot.sound]
'RankSmoothingNOF.PersistentRank.reset_vs_persistent_exp_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankSmoothingNOF.PersistentRank.degree_majorant' depends on axioms: [propext, Quot.sound]
'RankSmoothingNOF.PersistentRank.degree_exact_diff' depends on axioms: [propext, Quot.sound]
'RankSmoothingNOF.PersistentRank.persistent_iterated_degree_savings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RankSmoothingNOF.SmoothingLadder.bernoulli_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankSmoothingNOF.SmoothingLadder.ratPow_archimedean' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankSmoothingNOF.SmoothingLadder.pop_vertex_ladder_to_one_fifth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RankSmoothingNOF.SmoothingLadder.repeated_smoothing_ladder_and_chang_wall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RankSmoothingNOF.SmoothingLadder.chang_L4_floor_and_ghost_collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RankSmoothingNOF.SmoothingLadder.multi_zone_entropy_drift' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankSmoothingNOF.NOFAndMahaney.cfl_nof_slices_corner_free' depends on axioms: [propext, Quot.sound]
'RankSmoothingNOF.NOFAndMahaney.cfl_nof_lower_bound_and_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RankSmoothingNOF.NOFAndMahaney.nofProtocolFrom3APColoring' depends on axioms: [propext, Quot.sound]
'RankSmoothingNOF.NOFAndMahaney.threeAPFree_to_cornerFree' depends on axioms: [propext, Quot.sound]
'RankSmoothingNOF.NOFAndMahaney.mahaney_tally_quadratic_sparsity' depends on axioms: [propext, Quot.sound]
'RankSmoothingNOF.NOFAndMahaney.effective_delta02_limit_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `RankSmoothingNOF.lean` and `RankSmoothingNOF/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_persistent_rank_smoothing_nof.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
