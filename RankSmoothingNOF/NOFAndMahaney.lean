import RankSmoothingNOF.SmoothingLadder

/-!
# 3-Party NOF `Exactly-N` ↔ 3-AP-Free Equivalence, `E142-X-413` Transfer & Mahaney Unary Sparsity (Anomalies #36 & #02)

Zero-Mathlib Lean 4.35.0 formalization of:

1. **Chandra–Furst–Lipton 3-Party NOF Cylinder-Intersection Lower Bound (`Exactly-2M`):**
   For EVERY `c`-bit deterministic 3-party NOF protocol deciding `x + y + z = 2 * M`
   on `[0, 2M]^3`:
   - Every accepting transcript `t` induces a **strictly corner-free** slice
     `S_t ⊆ [0, M)^2` (`(x, y), (x+d, y), (x, y+d) ∈ S_t → d = 0`);
   - The accepting slices cover ALL `M^2` points of `[0, M)^2`, forcing the exact
     combinatorial lower bound **`M^2 ≤ 2^c * R`** whenever every corner-free
     subset of `[0, M)^2` has size `≤ R`;
   - **Exact Complexity Transfer Resolving `E142-X-413`:** If `R * 2^L ≤ M^2` (`0 < R`),
     then **`L ≤ c`** (instantly transferring Shkredov's bound to `Ω(log log log M)`
     and quasipolynomial corner bounds to `Ω((log M)^s)`!).
2. **Exact Converse — 3-AP-Free Coloring → 3-Party NOF Protocol (The Behrend / Deldor14 Portal!):**
   Given ANY `K`-coloring (`K ≤ 2^c`) of `{0, ..., 3*N}` into 3-AP-free classes,
   the explicit 3-party cylinder intersection:
   - Alice (sees `y, z`): `col (N + y - z) = t`,
   - Bob (sees `x, z`): `col (2*N - x - 2*z) = t`,
   - Charlie (sees `x, y`): `col (x + 2*y) = t`,
   **EXACTLY DECIDES `x + y + z = N`** in `c` bits (because `(x+2y, N+y-z, 2N-x-2z)` is
   an exact 3-AP of common difference `Δ = N - (x + y + z)`!).
3. **Exact 3-AP-Free → Corner-Free Embedding:**
   Every 3-AP-free set `P` produces a strictly corner-free set `{(x, y) : P (x + 2*y)}`.
4. **Anomaly #02 — Exact Mahaney Unary Tally Sparsity & Effective `Δ^0_2` Limit Uniqueness:**
   - For the unary tally language `L_tally = {(1^N, 1^m) : m ≤ r_3(N)}` (with `r_3(N) ≤ N`),
     at exact unary length `L = N + m`, at most `L / 2 + 1` YES-instances exist, and across
     all lengths `≤ L`, at most **`(L + 1) * (L + 2) / 2`** YES-instances exist — satisfying
     Mahaney's (1982) polynomial-sparsity hypothesis (`< 2^L` for ALL `L ≥ 10`);
   - Effective `Δ^0_2` modulus theorem: any sequence with explicit convergence modulus
     uniquely pins its limit `L` to arbitrary rational precision `1 / (k + 1)`.
-/

namespace RankSmoothingNOF
namespace NOFAndMahaney

/-! ### 1. Exact 3-Party NOF Cylinder-Intersection Model & Corner-Free Lower Bound -/

/-- A `c`-bit deterministic 3-party Number-on-Forehead (NOF) cylinder-intersection
    protocol deciding `x + y + z = target` on `{0, ..., bound - 1}^3`.
    - `A t y z`: Alice's cylinder predicate (sees `y, z`);
    - `B t x z`: Bob's cylinder predicate (sees `x, z`);
    - `C t x y`: Charlie's cylinder predicate (sees `x, y`). -/
structure NOFProtocol3 (bound target c : Nat) where
  A : Nat → Nat → Nat → Prop
  B : Nat → Nat → Nat → Prop
  C : Nat → Nat → Nat → Prop
  Acc : Nat → Prop
  complete : ∀ x y z : Nat, x < bound → y < bound → z < bound →
    x + y + z = target →
    ∃ t : Nat, t < 2 ^ c ∧ Acc t ∧ A t y z ∧ B t x z ∧ C t x y
  sound : ∀ t x y z : Nat, t < 2 ^ c → Acc t →
    x < bound → y < bound → z < bound →
    A t y z → B t x z → C t x y → x + y + z = target

/-- A 2D subset `S : Nat → Nat → Prop` of `[0, M)^2` is strictly corner-free:
    it contains NO triple `(x, y), (x + d, y), (x, y + d)` with `d > 0`. -/
def IsCornerFree (M : Nat) (S : Nat → Nat → Prop) : Prop :=
  ∀ x y d : Nat, x + d < M → y + d < M →
    S x y → S (x + d) y → S x (y + d) → d = 0

/-- The accepting slice `S_t ⊆ [0, M)^2` induced by transcript `t` of a protocol for `x + y + z = 2*M`. -/
def nofSlice {M c : Nat} (P : NOFProtocol3 (2 * M + 1) (2 * M) c) (t x y : Nat) : Prop :=
  x < M ∧ y < M ∧ P.A t y (2 * M - x - y) ∧ P.B t x (2 * M - x - y) ∧ P.C t x y

/-- **Theorem 1 (Chandra–Furst–Lipton Monochromatic Corner-Free Slice Theorem):**
    For EVERY `c`-bit 3-party NOF protocol deciding `x + y + z = 2*M` on `[0, 2M]^3`,
    EVERY accepting transcript `t < 2^c` induces a **strictly corner-free** slice `S_t ⊆ [0, M)^2`,
    and the union of `S_t` over all accepting `t < 2^c` covers ALL `M^2` points of `[0, M)^2`! -/
theorem cfl_nof_slices_corner_free {M c : Nat} (P : NOFProtocol3 (2 * M + 1) (2 * M) c) :
    (∀ t : Nat, t < 2 ^ c → P.Acc t → IsCornerFree M (nofSlice P t)) ∧
    (∀ x y : Nat, x < M → y < M → ∃ t : Nat, t < 2 ^ c ∧ P.Acc t ∧ nofSlice P t x y) := by
  constructor
  · intro t ht hAcc x y d hxd hyd h0 hx hy
    -- Phantom triple `(x, y, 2*M - x - y - d)`!
    have hA : P.A t y (2 * M - x - y - d) := by
      have h1 := hx.2.2.1
      have heq : 2 * M - (x + d) - y = 2 * M - x - y - d := by omega
      rwa [heq] at h1
    have hB : P.B t x (2 * M - x - y - d) := by
      have h1 := hy.2.2.2.1
      have heq : 2 * M - x - (y + d) = 2 * M - x - y - d := by omega
      rwa [heq] at h1
    have hC : P.C t x y := h0.2.2.2.2
    have hsum := P.sound t x y (2 * M - x - y - d) ht hAcc (by omega) (by omega) (by omega) hA hB hC
    omega
  · intro x y hx hy
    obtain ⟨t, ht, hAcc, hA, hB, hC⟩ :=
      P.complete x y (2 * M - x - y) (by omega) (by omega) (by omega) (by omega)
    exact ⟨t, ht, hAcc, hx, hy, hA, hB, hC⟩

/-- Exact cardinality of a decidable predicate on `[0, M)^2` via explicit list counting. -/
noncomputable def countGrid (M : Nat) (S : Nat → Nat → Prop) [∀ x y, Decidable (S x y)] : Nat :=
  ((List.range M).flatMap (fun x => (List.range M).map (fun y => (x, y)))).countP
    (fun p => decide (S p.1 p.2))

private theorem list_countP_le_sum {α : Type} (l : List α) (K : Nat)
    (P : Nat → α → Bool)
    (hcov : ∀ a ∈ l, ∃ t < K, P t a = true) :
    l.length ≤ ((List.range K).map (fun t => l.countP (P t))).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have hih := ih (fun b hb => hcov b (List.mem_cons_of_mem a hb))
    obtain ⟨t0, ht0, hPt0⟩ := hcov a (List.mem_cons_self ..)
    -- Show `sum_t (countP (P t) (a :: rest)) ≥ 1 + sum_t (countP (P t) rest)`!
    have hstep : ∀ L : List Nat,
        ((L.map (fun t => (a :: rest).countP (P t))).sum ≥
         (L.map (fun t => rest.countP (P t))).sum + (if t0 ∈ L ∧ P t0 a = true then 1 else 0)) := by
      intro L
      induction L with
      | nil => simp
      | cons u us ihL =>
        simp only [List.map_cons, List.sum_cons, List.mem_cons]
        have hhead : (a :: rest).countP (P u) = rest.countP (P u) + (if P u a = true then 1 else 0) :=
          List.countP_cons
        rw [hhead]
        by_cases hu : u = t0
        · subst hu
          simp only [hPt0, ↓reduceIte, true_or, true_and]
          have hge : (us.map (fun t => rest.countP (P t))).sum ≤
              (us.map (fun t => (a :: rest).countP (P t))).sum := by
            clear ihL
            induction us with
            | nil => simp
            | cons v vs ihv =>
              simp only [List.map_cons, List.sum_cons]
              have hv : (a :: rest).countP (P v) = rest.countP (P v) + (if P v a = true then 1 else 0) :=
                List.countP_cons
              rw [hv]; omega
          omega
        · have hu' : t0 ≠ u := Ne.symm hu
          by_cases hmem : t0 ∈ us
          · simp only [hu', false_or, hmem, hPt0, and_self, ↓reduceIte] at ihL ⊢
            omega
          · simp only [hu', false_or, hmem, false_and, ↓reduceIte] at ihL ⊢
            omega
    have hmain := hstep (List.range K)
    have hmem0 : t0 ∈ List.range K := List.mem_range.mpr ht0
    simp only [hmem0, hPt0, and_self, ↓reduceIte] at hmain
    simp only [List.length_cons]
    omega

private theorem list_sum_map_le {α : Type} (l : List α) (f : α → Nat) (R : Nat)
    (hR : ∀ a ∈ l, f a ≤ R) :
    (l.map f).sum ≤ l.length * R := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := hR a (List.mem_cons_self ..)
    have hrest := ih (fun b hb => hR b (List.mem_cons_of_mem a hb))
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem grid_list_length (M : Nat) :
    ((List.range M).flatMap (fun x => (List.range M).map (fun y => (x, y)))).length = M * M := by
  have haux : ∀ L : List Nat,
      (L.flatMap (fun x => (List.range M).map (fun y => (x, y)))).length = L.length * M := by
    intro L
    induction L with
    | nil => simp
    | cons a rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih,
        List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  rw [haux, List.length_range]

/-- **Theorem 2 (Exact CFL Cardinality Lower Bound `M² ≤ 2^c · R` & `E142-X-413` Complexity Transfer):**
    1. If every corner-free subset of `[0, M)^2` has cardinality `≤ R`, then EVERY `c`-bit
       3-party NOF protocol deciding `x + y + z = 2*M` satisfies **`M * M ≤ 2 ^ c * R`**!
    2. **Complexity Transfer (`E142-X-413`):** If `0 < R` and `R * 2 ^ L ≤ M * M`
       (i.e. corner density `≤ 2^{-L}`), then EVERY deterministic 3-party NOF protocol
       for `Exactly-2M` requires **`L ≤ c` bits**! -/
theorem cfl_nof_lower_bound_and_transfer {M c R : Nat}
    (P : NOFProtocol3 (2 * M + 1) (2 * M) c)
    (hR : ∀ S : Nat → Nat → Prop, [∀ x y, Decidable (S x y)] →
      IsCornerFree M S → countGrid M S ≤ R) :
    M * M ≤ 2 ^ c * R ∧
    (∀ L : Nat, 0 < R → R * 2 ^ L ≤ M * M → L ≤ c) := by
  classical
  have ⟨hcf, hcov_pt⟩ := cfl_nof_slices_corner_free P
  let grid := (List.range M).flatMap (fun x => (List.range M).map (fun y => (x, y)))
  let pred : Nat → Nat × Nat → Bool := fun t p => decide (P.Acc t ∧ nofSlice P t p.1 p.2)
  have hcov : ∀ p ∈ grid, ∃ t < 2 ^ c, pred t p = true := by
    intro p hp
    simp only [grid, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    rcases hp with ⟨x, hx, y, hy, rfl⟩
    obtain ⟨t, ht, hAcc, hS⟩ := hcov_pt x y hx hy
    exact ⟨t, ht, by simp [pred, hAcc, hS]⟩
  have h1 := list_countP_le_sum grid (2 ^ c) pred hcov
  rw [grid_list_length] at h1
  have h2 : ((List.range (2 ^ c)).map (fun t => grid.countP (pred t))).sum ≤ (2 ^ c) * R := by
    have hlen : (List.range (2 ^ c)).length * R = 2 ^ c * R := by rw [List.length_range]
    rw [← hlen]
    apply list_sum_map_le
    intro t ht
    have ht_lt : t < 2 ^ c := List.mem_range.mp ht
    by_cases hAcc : P.Acc t
    · have hcf_t : IsCornerFree M (fun x y => P.Acc t ∧ nofSlice P t x y) := by
        intro x y d hxd hyd h0 hx hy
        exact hcf t ht_lt hAcc x y d hxd hyd h0.2 hx.2 hy.2
      exact hR (fun x y => P.Acc t ∧ nofSlice P t x y) hcf_t
    · have hzero : grid.countP (pred t) = 0 := by
        apply List.countP_eq_zero.mpr
        intro p _
        simp [pred, hAcc]
      omega
  have hbound : M * M ≤ 2 ^ c * R := Nat.le_trans h1 h2
  refine ⟨hbound, ?_⟩
  intro L hRpos hdens
  have hpow : 2 ^ L ≤ 2 ^ c := by
    have hmul : R * 2 ^ L ≤ R * 2 ^ c := by
      calc R * 2 ^ L ≤ M * M := hdens
        _ ≤ 2 ^ c * R := hbound
        _ = R * 2 ^ c := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_left hmul hRpos
  by_cases hle : L ≤ c
  · exact hle
  · exfalso
    have hgt : c < L := by omega
    have hlt : 2 ^ c < 2 ^ L := Nat.pow_lt_pow_right (by omega) hgt
    omega

/-! ### 2. Exact Converse — 3-AP-Free Coloring → 3-Party NOF Protocol (The Behrend/Deldor14 Portal!) -/

/-- A `K`-coloring `col : Nat → Nat` of `{0, ..., bound}` is 3-AP-free if no monochromatic
    strictly increasing 3-term arithmetic progression exists. -/
def Is3APFreeColoring (bound K : Nat) (col : Nat → Nat) : Prop :=
  (∀ v ≤ bound, col v < K) ∧
  (∀ u v w : Nat, u < v → v < w → w ≤ bound → u + w = 2 * v →
    col u = col v → col v ≠ col w)

/-- **Theorem 3 (Exact Converse — 3-AP-Free Coloring → 3-Party NOF Protocol for `Exactly-N`):**
    Given ANY 3-AP-free `K`-coloring of `{0, ..., 3*N}` with `K ≤ 2^c`, the explicit
    3-party cylinder intersection:
    - Alice (`y, z`): `col (N + y - z) = t`,
    - Bob (`x, z`): `col (2*N - x - 2*z) = t`,
    - Charlie (`x, y`): `col (x + 2*y) = t`
    is a 100% VALID `c`-bit deterministic 3-party NOF protocol for `x + y + z = N` on `[0, N]^3`! -/
def nofProtocolFrom3APColoring {N K c : Nat} {col : Nat → Nat}
    (hK : K ≤ 2 ^ c) (hcol : Is3APFreeColoring (3 * N) K col) :
    NOFProtocol3 (N + 1) N c where
  A t y z := y ≤ N ∧ z ≤ N ∧ z ≤ N + y ∧ col (N + y - z) = t
  B t x z := x ≤ N ∧ z ≤ N ∧ x + 2 * z ≤ 2 * N ∧ col (2 * N - x - 2 * z) = t
  C t x y := x ≤ N ∧ y ≤ N ∧ col (x + 2 * y) = t
  Acc _ := True
  complete := by
    intro x y z hx hy hz hsum
    refine ⟨col (x + 2 * y), Nat.lt_of_lt_of_le (hcol.1 (x + 2 * y) (by omega)) hK, trivial, ?_, ?_, ?_⟩
    · refine ⟨by omega, by omega, by omega, ?_⟩
      have heq : N + y - z = x + 2 * y := by omega
      rw [heq]
    · refine ⟨by omega, by omega, by omega, ?_⟩
      have heq : 2 * N - x - 2 * z = x + 2 * y := by omega
      rw [heq]
    · exact ⟨by omega, by omega, rfl⟩
  sound := by
    intro t x y z _ _ hx hy hz hA hB hC
    -- `(c, a, b) = (x + 2y, N + y - z, 2N - x - 2z)` is a 3-AP with step `Δ = N - (x + y + z)`!
    by_cases hlt : x + y + z < N
    · exfalso
      have h3ap := hcol.2 (x + 2 * y) (N + y - z) (2 * N - x - 2 * z)
        (by omega) (by omega) (by omega) (by omega) (by rw [hC.2.2, hA.2.2.2])
      exact h3ap (by rw [hA.2.2.2, hB.2.2.2])
    · by_cases hgt : N < x + y + z
      · exfalso
        have h3ap := hcol.2 (2 * N - x - 2 * z) (N + y - z) (x + 2 * y)
          (by omega) (by omega) (by omega) (by omega) (by rw [hB.2.2.2, hA.2.2.2])
        exact h3ap (by rw [hA.2.2.2, hC.2.2])
      · omega

/-- **Theorem 4 (Exact 3-AP-Free → Corner-Free Embedding):**
    Every 3-AP-free set `P : Nat → Prop` yields a strictly corner-free set
    `S_P(x, y) := P(x + 2 * y)` on `[0, M)^2` for EVERY `M : Nat`! -/
theorem threeAPFree_to_cornerFree (M : Nat) (P : Nat → Prop)
    (hP : ∀ u v w : Nat, u < v → v < w → u + w = 2 * v → P u → P v → ¬ P w) :
    IsCornerFree M (fun x y => P (x + 2 * y)) := by
  intro x y d _ _ h0 hx hy
  by_cases hd : d = 0
  · exact hd
  · exfalso
    have h1 : x + 2 * y < (x + d) + 2 * y := by omega
    have h2 : (x + d) + 2 * y < x + 2 * (y + d) := by omega
    have hsum : (x + 2 * y) + (x + 2 * (y + d)) = 2 * ((x + d) + 2 * y) := by omega
    exact hP _ _ _ h1 h2 hsum h0 hx hy

/-! ### 3. Anomaly #02 — Exact Mahaney Unary Tally Sparsity & Effective `Δ^0_2` Limit Uniqueness -/

/-- Exact count of unary YES-instances `(1^N, 1^m)` of length `N + m = L` for any
    extremal function `r : Nat → Nat` (`m ≤ r N`). -/
def tallyExactLenCount (r : Nat → Nat) (L : Nat) : Nat :=
  ((List.range (L + 1)).filter (fun N => decide (L - N ≤ r N))).length

/-- Exact cumulative count of unary YES-instances `(1^N, 1^m)` with total unary length `N + m ≤ L`. -/
def tallyTotalCount (r : Nat → Nat) (L : Nat) : Nat :=
  ((List.range (L + 1)).map (tallyExactLenCount r)).sum

/-- **Theorem 5 (Exact Mahaney Unary Tally Sparsity Bound — Anomaly #02):**
    For ANY sequence `r : Nat → Nat` satisfying `r N ≤ N` (in particular `r_k(N)` for all `k`):
    1. At exact unary length `L`, `tallyExactLenCount r L ≤ L / 2 + 1`;
    2. Across all unary lengths `≤ L`, `tallyTotalCount r L ≤ (L + 1) * (L + 2) / 2`
       (explicit quadratic polynomial sparsity satisfying Mahaney's 1982 hypothesis!);
    3. For EVERY `L ≥ 10`, `(L + 1) * (L + 2) / 2 < 2 ^ L` (strict exponential separation!). -/
theorem mahaney_tally_quadratic_sparsity :
    (∀ r : Nat → Nat, (∀ N, r N ≤ N) → ∀ L : Nat, tallyExactLenCount r L ≤ L / 2 + 1) ∧
    (∀ r : Nat → Nat, (∀ N, r N ≤ N) → ∀ L : Nat, tallyTotalCount r L ≤ (L + 1) * (L + 2) / 2) ∧
    (∀ L : Nat, 10 ≤ L → (L + 1) * (L + 2) / 2 < 2 ^ L) := by
  have hexact : ∀ r : Nat → Nat, (∀ N, r N ≤ N) → ∀ L : Nat, tallyExactLenCount r L ≤ L / 2 + 1 := by
    intro r hr L
    unfold tallyExactLenCount
    -- Any `N ∈ [0..L]` with `L - N ≤ r N ≤ N` satisfies `L ≤ 2 * N`, i.e., `N ≥ (L + 1) / 2`!
    -- Count of `N ∈ [0..L]` with `2 * N ≥ L` is `L + 1 - (L + 1) / 2 = L / 2 + 1`!
    have haux : ∀ k : Nat,
        ((List.range k).filter (fun N => decide (L - N ≤ r N))).length ≤
        ((List.range k).filter (fun N => decide (L ≤ 2 * N))).length := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.filter_append, List.filter_append,
          List.length_append, List.length_append]
        simp only [List.filter_cons, List.filter_nil]
        have hrk := hr k
        by_cases h1 : L - k ≤ r k
        · have h2 : L ≤ 2 * k := by omega
          simp only [h1, h2, decide_true, ↓reduceIte, List.length_cons, List.length_nil]
          omega
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil]
          omega
    have hcnt : ∀ k : Nat, k ≤ L + 1 →
        ((List.range k).filter (fun N => decide (L ≤ 2 * N))).length =
        if k ≤ (L + 1) / 2 then 0 else k - (L + 1) / 2 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hih := ih (by omega)
        rw [List.range_succ, List.filter_append, List.length_append, hih]
        simp only [List.filter_cons, List.filter_nil]
        by_cases hge : L ≤ 2 * k
        · simp [hge]
          split <;> split <;> omega
        · simp [hge]
          split <;> split <;> omega
    have h1 := haux (L + 1)
    have h2 := hcnt (L + 1) (Nat.le_refl _)
    rw [h2] at h1
    split at h1 <;> omega
  have htot : ∀ r : Nat → Nat, (∀ N, r N ≤ N) → ∀ L : Nat,
      tallyTotalCount r L ≤ (L + 1) * (L + 2) / 2 := by
    intro r hr L
    unfold tallyTotalCount
    induction L with
    | zero =>
      have h0 := hexact r hr 0
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      omega
    | succ L ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have hstep := hexact r hr (L + 1)
      have htri : (L + 1) * (L + 2) / 2 + (L + 2) = (L + 2) * (L + 3) / 2 := by
        have hev : ∃ q, (L + 1) * (L + 2) = 2 * q := by
          have hdm := Nat.div_add_mod (L + 1) 2
          have hlt := Nat.mod_lt (L + 1) (by omega : 0 < 2)
          by_cases hm : (L + 1) % 2 = 0
          · refine ⟨((L + 1) / 2) * (L + 2), ?_⟩
            have hL1 : L + 1 = 2 * ((L + 1) / 2) := by omega
            conv => lhs; rw [hL1]
            rw [Nat.mul_assoc]
          · refine ⟨(L + 1) * ((L + 1) / 2 + 1), ?_⟩
            have hL2 : L + 2 = 2 * ((L + 1) / 2 + 1) := by omega
            conv => lhs; rw [hL2]
            rw [← Nat.mul_assoc, Nat.mul_comm (L + 1) 2, Nat.mul_assoc]
        rcases hev with ⟨q, hq⟩
        have hq2 : (L + 2) * (L + 3) = 2 * (q + (L + 2)) := by
          have hdiff : (L + 2) * (L + 3) = (L + 1) * (L + 2) + 2 * (L + 2) := by
            have h1 : (L + 2) * (L + 3) = (L + 2) * ((L + 1) + 2) := by congr 1
            rw [h1, Nat.mul_add, Nat.mul_comm (L + 2) (L + 1), Nat.mul_comm (L + 2) 2]
          omega
        rw [hq, hq2]
        omega
      have hnorm : (L + 1 + 1) * (L + 1 + 2) = (L + 2) * (L + 3) := by congr 1 <;> omega
      rw [hnorm]
      omega
  refine ⟨hexact, htot, ?_⟩
  intro L hL
  have haux : ∀ m : Nat, (m + 11) * (m + 12) / 2 < 2 ^ (m + 10) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      have hpow : 2 ^ (m + 1 + 10) = 2 * 2 ^ (m + 10) := by
        have : m + 1 + 10 = (m + 10) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hmul : (m + 12) * (m + 13) ≤ 2 * ((m + 11) * (m + 12)) := by
        have h1 : (m + 12) * (m + 13) = (m + 13) * (m + 12) := Nat.mul_comm _ _
        have h2 : 2 * ((m + 11) * (m + 12)) = (2 * (m + 11)) * (m + 12) := (Nat.mul_assoc _ _ _).symm
        rw [h1, h2]
        exact Nat.mul_le_mul_right (m + 12) (by omega)
      -- `(m + 11) * (m + 12)` is even, so `((m+11)*(m+12))/2 * 2 = (m+11)*(m+12)`!
      have hev : ∃ q, (m + 11) * (m + 12) = 2 * q := by
        have hdm := Nat.div_add_mod (m + 11) 2
        have hlt := Nat.mod_lt (m + 11) (by omega : 0 < 2)
        by_cases hm : (m + 11) % 2 = 0
        · refine ⟨((m + 11) / 2) * (m + 12), ?_⟩
          have h1 : m + 11 = 2 * ((m + 11) / 2) := by omega
          conv => lhs; rw [h1]; rw [Nat.mul_assoc]
        · refine ⟨(m + 11) * ((m + 11) / 2 + 1), ?_⟩
          have h2 : m + 12 = 2 * ((m + 11) / 2 + 1) := by omega
          conv => lhs; rw [h2]; rw [← Nat.mul_assoc, Nat.mul_comm (m + 11) 2, Nat.mul_assoc]
      rcases hev with ⟨q, hq⟩
      rw [hq] at ih hmul
      have hnorm : (m + 1 + 11) * (m + 1 + 12) = (m + 12) * (m + 13) := by congr 1 <;> omega
      rw [hnorm]
      omega
  have h := haux (L - 10)
  have h1 : L - 10 + 11 = L + 1 := by omega
  have h2 : L - 10 + 12 = L + 2 := by omega
  have h3 : L - 10 + 10 = L := by omega
  rw [h1, h2, h3] at h
  exact h

/-- **Theorem 6 (Effective `Δ^0_2` Modulus Uniqueness & Precision Bound — Anomaly #02):**
    If a rational sequence `a : Nat → Rat` converges to `L1` and `L2` with explicit
    moduli `M1, M2 : Nat → Nat` (`∀ k n, M i k ≤ n → -(1/(k+1)) ≤ a n - L i ≤ 1/(k+1)`),
    then `L1 = L2` and `a (M1 k)` approximates `L1` within exact rational error `1 / (k + 1)`! -/
theorem effective_delta02_limit_unique {a : Nat → Rat} {L1 L2 : Rat} {M1 M2 : Nat → Nat}
    (h1 : ∀ k n : Nat, M1 k ≤ n → -(1 / ((k : Rat) + 1)) ≤ a n - L1 ∧ a n - L1 ≤ 1 / ((k : Rat) + 1))
    (h2 : ∀ k n : Nat, M2 k ≤ n → -(1 / ((k : Rat) + 1)) ≤ a n - L2 ∧ a n - L2 ≤ 1 / ((k : Rat) + 1)) :
    L1 = L2 ∧ ∀ k : Nat, -(1 / ((k : Rat) + 1)) ≤ a (M1 k) - L1 ∧ a (M1 k) - L1 ≤ 1 / ((k : Rat) + 1) := by
  refine ⟨?_, fun k => h1 k (M1 k) (Nat.le_refl _)⟩
  by_cases heq : L1 = L2
  · exact heq
  · exfalso
    -- Pick `k` with `2 / (k + 1) < |L1 - L2|`!
    let diff : Rat := if L1 ≤ L2 then L2 - L1 else L1 - L2
    have hdiff_pos : 0 < diff := by dsimp only [diff]; split <;> grind
    obtain ⟨k, hk⟩ := SmoothingLadder.natCast_gt_rat (2 / diff)
    have hk_gt : 2 / diff < (k : Rat) + 1 := by grind
    have h2_lt : 2 / ((k : Rat) + 1) < diff := by
      have hk1 : (0 : Rat) < (k : Rat) + 1 := by grind
      have e2 := Rat.mul_pos (by grind : 0 < (k : Rat) + 1 - 2 / diff) (Rat.mul_pos hdiff_pos (Rat.inv_pos.mpr hk1))
      have hid : ((k : Rat) + 1 - 2 / diff) * (diff * ((k : Rat) + 1)⁻¹) = diff - 2 / ((k : Rat) + 1) := by grind
      grind
    let n := max (M1 k) (M2 k)
    have ⟨ha1, hb1⟩ := h1 k n (Nat.le_max_left _ _)
    have ⟨ha2, hb2⟩ := h2 k n (Nat.le_max_right _ _)
    dsimp only [diff] at h2_lt
    split at h2_lt <;> grind

end NOFAndMahaney
end RankSmoothingNOF
