/-!
# Persistent Rational Value-Space Conservation & Exponential-to-Constant Rank Collapse (Anomaly #13)

Zero-Mathlib Lean 4.35.0 formalization of:

1. **Unimodular Block-Triangular Matrix Inversion (`T = [[I, 0], [B, L]]`):**
   Exact two-sided inversion `T * T⁻¹ = I = T⁻¹ * T` and rational value-space
   preservation under root compression (`L y + B x = w ↔ y = L⁻¹ (w - B x)`).
2. **Exact Persistent Rank Conservation Law (`Run D l f w a c`):**
   Across arbitrary finite traces of fresh-slot births (weights `1 ≤ h ≤ D`),
   arbitrary coordinate reorderings (`List.Perm`), rank cuts (`h+2 → h+1`), and
   terminal stops (`1 → ∅`):
   `a + excess l = w`, `c + l.sum = w`, **`a = c + l.length`**, and `w ≤ D * f`,
   yielding the tight horizon bound `max a c ≤ D * T * d₀` (and `c ≤ a ≤ c + f`).
3. **Exponential-to-Constant Ambient Exponent Collapse:**
   Compares OpenAI's reset exponent `resetExp a D = (a + 2) * 2^(D - 1) - 1`
   (proved to satisfy the exact doubling recursion `resetExp a (D+1) = 2 * resetExp a D + 1`)
   against the persistent exponent `a + 1`:
   - Exact gap `resetExp a D - (a + 1) = (a + 2) * (2^(D - 1) - 1) > 0` for ALL `D ≥ 2`;
   - Concrete landmark `resetExp 0 3 = 7` vs persistent `1` (7× collapse at `D = 3, a = 0`);
   - Exact closed-form iterated width-degree savings:
     `degree b y n = degree b x n + (y - x) * b^n`,
     giving `(D - 1) * b^(D + 1)` savings over linear reset `a + D` and
     `(a + 2) * (2^(D - 1) - 1) * b^(D + 1)` savings over full exponential reset!
-/

namespace RankSmoothingNOF
namespace PersistentRank

/-! ### 1. Block-Triangular Matrix Inversion & Rational Value-Space Preservation -/

/-- A 2×2 lower block-triangular transformation `[[1, 0], [b, l]]` over `Rat`. -/
structure BlockTri where
  b : Rat
  l : Rat

def BlockTri.id : BlockTri := ⟨0, 1⟩

def BlockTri.mul (X Y : BlockTri) : BlockTri :=
  ⟨X.b + X.l * Y.b, X.l * Y.l⟩

def BlockTri.inv (X : BlockTri) : BlockTri :=
  ⟨-(X.b / X.l), 1 / X.l⟩

def BlockTri.apply (X : BlockTri) (v : Rat × Rat) : Rat × Rat :=
  (v.1, X.b * v.1 + X.l * v.2)

/-- **Theorem 1 (Exact Block-Triangular Inversion & Value-Space Preservation):**
    Whenever `X.l ≠ 0`, `X.inv` is the exact two-sided inverse of `X`, and
    root compression preserves rational affine relations bijectively:
    `X.apply (x, y) = (x, w) ↔ y = (w - X.b * x) / X.l`. -/
theorem blockTri_inv_and_preserve (X : BlockTri) (hl : X.l ≠ 0) :
    X.mul X.inv = BlockTri.id ∧
    X.inv.mul X = BlockTri.id ∧
    (∀ v : Rat × Rat, X.apply (X.inv.apply v) = v ∧ X.inv.apply (X.apply v) = v) ∧
    (∀ x y w : Rat, X.b * x + X.l * y = w ↔ y = (w - X.b * x) / X.l) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold BlockTri.mul BlockTri.inv BlockTri.id; congr 1 <;> grind
  · unfold BlockTri.mul BlockTri.inv BlockTri.id; congr 1 <;> grind
  · intro ⟨x, y⟩
    unfold BlockTri.apply BlockTri.inv
    constructor <;> (apply Prod.ext <;> grind)
  · intro x y w
    constructor <;> intro h <;> grind

/-! ### 2. Exact Topological Conservation Law Across Arbitrary Persistent Traces -/

/-- Sum of `(h - 1)` over all live polynomial weight coordinates. -/
def excess : List Nat → Nat
  | [] => 0
  | h :: rest => (h - 1) + excess rest

theorem excess_perm {u v : List Nat} (p : u.Perm v) : excess u = excess v := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [excess, ih]
  | swap _ _ _ => simp only [excess]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem sum_perm {u v : List Nat} (p : u.Perm v) : u.sum = v.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp only [List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

/-- Finite execution trace of persistent rational value-space bookkeeping at max weight `D`.
    Parameters: `l` = live coordinate weights (`≥ 1`), `f` = fresh slots born,
    `w` = total weight of fresh slots born, `a` = ambient slots, `c` = rank cuts. -/
inductive Run (D : Nat) : List Nat → Nat → Nat → Nat → Nat → Prop where
  | empty : Run D [] 0 0 0 0
  | add {l f w a c h} : Run D l f w a c → 1 ≤ h → h ≤ D →
      Run D (h :: l) (f + 1) (w + h) (a + 1) c
  | reorder {l f w a c l'} : Run D l f w a c → l.Perm l' →
      Run D l' f w a c
  | cut {l f w a c h} : Run D ((h + 2) :: l) f w a c →
      Run D ((h + 1) :: l) f w (a + 1) (c + 1)
  | stop {l f w a c} : Run D (1 :: l) f w a c →
      Run D l f w a (c + 1)

/-- **Theorem 2 (Exact Persistent Rank Conservation Law):**
    Every finite trace `Run D l f w a c` obeys ALL FIVE exact invariants:
    1. `a + excess l = w` (ambient conservation),
    2. `c + l.sum = w` (rank-cut conservation),
    3. `a = c + l.length` (live-slot slack identity),
    4. `l.length ≤ f` (live count capped by fresh births),
    5. `w ≤ D * f` (total fresh weight capped by `D · f`). -/
theorem persistent_conservation {D f w a c : Nat} {l : List Nat}
    (p : Run D l f w a c) :
    a + excess l = w ∧
    c + l.sum = w ∧
    a = c + l.length ∧
    l.length ≤ f ∧
    w ≤ D * f := by
  induction p with
  | empty => simp [excess]
  | add _ hpos hD ih =>
    simp only [excess, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega
  | reorder _ perm ih =>
    rw [← excess_perm perm, ← sum_perm perm, ← perm.length_eq]
    exact ih
  | cut _ ih =>
    simp only [excess, List.sum_cons, List.length_cons] at ih ⊢
    omega
  | stop _ ih =>
    simp only [excess, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- **Theorem 3 (Tight Horizon Bound):**
    Under fresh-birth budget `f ≤ T * d₀`, both ambient dimension `a` and cumulative
    rank cuts `c` obey `max a c ≤ D * T * d₀` and `c ≤ a ≤ c + f`. -/
theorem persistent_horizon {D f w a c T d0 : Nat} {l : List Nat}
    (p : Run D l f w a c) (hbudget : f ≤ T * d0) :
    max a c ≤ D * T * d0 ∧ c ≤ a ∧ a ≤ c + f := by
  obtain ⟨ha, hc, hlen, hlf, hw⟩ := persistent_conservation p
  have hw' : w ≤ D * T * d0 := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans hw (Nat.mul_le_mul_left D hbudget)
  omega

/-! ### 3. Exponential-to-Constant Collapse & Exact Iterated Width-Degree Savings -/

/-- OpenAI reset-rule worst-case ambient exponent `(a + 2) * 2^(D - 1) - 1`. -/
def resetExp (a D : Nat) : Nat :=
  (a + 2) * 2 ^ (D - 1) - 1

/-- Exact doubling recursion satisfied by `resetExp`:
    `resetExp a 1 = a + 1` and `resetExp a (D + 1) = 2 * resetExp a D + 1` for `D ≥ 1`. -/
theorem resetExp_rec (a : Nat) :
    resetExp a 1 = a + 1 ∧
    (∀ D : Nat, 1 ≤ D → resetExp a (D + 1) = 2 * resetExp a D + 1) := by
  constructor
  · unfold resetExp; simp
  · intro D hD
    unfold resetExp
    have hpow : 2 ^ D = 2 * 2 ^ (D - 1) := by
      have : D = (D - 1) + 1 := by omega
      conv => lhs; rw [this]
      rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ (D - 1) := Nat.two_pow_pos (D - 1)
    have hge2 : 2 ≤ (a + 2) * 2 ^ (D - 1) := by
      have h1 : 2 * 1 ≤ (a + 2) * 2 ^ (D - 1) := Nat.mul_le_mul (by omega) hpos
      omega
    simp only [Nat.add_sub_cancel]
    rw [hpow]
    have hmul : (a + 2) * (2 * 2 ^ (D - 1)) = 2 * ((a + 2) * 2 ^ (D - 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (a + 2) 2, Nat.mul_assoc]
    rw [hmul]
    omega

/-- **Theorem 4 (Exponential-to-Constant Collapse):**
    For ALL `D ≥ 2` and ALL `a : Nat`:
    1. Exact excess: `resetExp a D = (a + 1) + (a + 2) * (2^(D - 1) - 1)`;
    2. Strict exponential lower bound on the gap: `2^D - 2 ≤ resetExp a D - (a + 1)` and `a + 1 < resetExp a D`;
    3. Concrete Anomaly #13 landmark at `D = 3, a = 0`: `resetExp 0 3 = 7` vs persistent `1`! -/
theorem reset_vs_persistent_exp_gap :
    (∀ a D : Nat, 1 ≤ D → resetExp a D = (a + 1) + (a + 2) * (2 ^ (D - 1) - 1)) ∧
    (∀ a D : Nat, 2 ≤ D → 2 ^ D - 2 ≤ resetExp a D - (a + 1) ∧ a + 1 < resetExp a D) ∧
    (resetExp 0 3 = 7 ∧ (0 + 1 : Nat) = 1) := by
  have hexact : ∀ a D : Nat, 1 ≤ D → resetExp a D = (a + 1) + (a + 2) * (2 ^ (D - 1) - 1) := by
    intro a D _
    unfold resetExp
    have hpos : 1 ≤ 2 ^ (D - 1) := Nat.two_pow_pos (D - 1)
    have hmul : (a + 2) * (2 ^ (D - 1) - 1) + (a + 2) = (a + 2) * 2 ^ (D - 1) := by
      calc (a + 2) * (2 ^ (D - 1) - 1) + (a + 2)
        _ = (a + 2) * (2 ^ (D - 1) - 1) + (a + 2) * 1 := by rw [Nat.mul_one]
        _ = (a + 2) * ((2 ^ (D - 1) - 1) + 1) := (Nat.mul_add _ _ _).symm
        _ = (a + 2) * 2 ^ (D - 1) := by congr 1; omega
    omega
  refine ⟨hexact, ?_, by decide⟩
  intro a D hD
  have heq := hexact a D (by omega)
  have hpow : 2 ^ D = 2 * 2 ^ (D - 1) := by
    have : D = (D - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hge2 : 2 ≤ 2 ^ (D - 1) := by
    have : 1 ≤ D - 1 := by omega
    have h1 : 2 ^ 1 ≤ 2 ^ (D - 1) := Nat.pow_le_pow_right (by omega) this
    simpa using h1
  have hmul : 2 * (2 ^ (D - 1) - 1) ≤ (a + 2) * (2 ^ (D - 1) - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2sub : 2 * (2 ^ (D - 1) - 1) = 2 ^ D - 2 := by
    rw [hpow, Nat.mul_sub]
  omega

/-- Iterated width-level degree recursion `degree b x 0 = x`, `degree b x (n+1) = 1 + b * degree b x n`. -/
def degree (b x : Nat) : Nat → Nat
  | 0 => x
  | n + 1 => 1 + b * degree b x n

theorem degree_majorant {P b x n : Nat} {v : Nat → Nat}
    (h0 : v 0 ≤ P ^ x) (hstep : ∀ i < n, v (i + 1) ≤ P * (v i) ^ b) :
    v n ≤ P ^ degree b x n := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    have prev := ih (fun i hi => hstep i (by omega))
    have st := Nat.le_trans (hstep n (by omega))
      (Nat.mul_le_mul_left P (Nat.pow_le_pow_left prev b))
    rw [degree, Nat.pow_add, Nat.pow_one, Nat.mul_comm b, Nat.pow_mul]
    exact st

/-- **Exact Closed-Form Difference of `degree`:**
    For ALL `x ≤ y`, `degree b y n = degree b x n + (y - x) * b ^ n`! -/
theorem degree_exact_diff (b : Nat) {x y : Nat} (hxy : x ≤ y) (n : Nat) :
    degree b y n = degree b x n + (y - x) * b ^ n := by
  induction n with
  | zero => simp [degree]; omega
  | succ n ih =>
    simp only [degree, ih, Nat.mul_add, Nat.pow_succ]
    have hmul : b * ((y - x) * b ^ n) = (y - x) * (b ^ n * b) := by
      rw [← Nat.mul_assoc, Nat.mul_comm b (y - x), Nat.mul_assoc, Nat.mul_comm b (b ^ n)]
    omega

/-- **Theorem 5 (Exact Iterated Density-Exponent Savings — Anomaly #13):**
    For ALL `b ≥ 1`, `D ≥ 2`, `a : Nat`:
    1. Against linear reset `a + D`: exact savings **`(D - 1) * b ^ (D + 1)`**;
    2. Against exponential reset `resetExp a D`: exact savings **`(a + 2) * (2^(D - 1) - 1) * b ^ (D + 1)`**! -/
theorem persistent_iterated_degree_savings (a D b : Nat) (hb : 1 ≤ b) (hD : 2 ≤ D) :
    degree b (a + D) (D + 1) = degree b (a + 1) (D + 1) + (D - 1) * b ^ (D + 1) ∧
    degree b (resetExp a D) (D + 1) =
      degree b (a + 1) (D + 1) + ((a + 2) * (2 ^ (D - 1) - 1)) * b ^ (D + 1) ∧
    degree b (a + 1) (D + 1) < degree b (a + D) (D + 1) ∧
    degree b (a + 1) (D + 1) < degree b (resetExp a D) (D + 1) := by
  have hlin := degree_exact_diff b (x := a + 1) (y := a + D) (by omega) (D + 1)
  have hsub1 : a + D - (a + 1) = D - 1 := by omega
  rw [hsub1] at hlin
  have hexp_eq := reset_vs_persistent_exp_gap.1 a D (by omega)
  have hexp_lt := (reset_vs_persistent_exp_gap.2.1 a D hD).2
  have hexp := degree_exact_diff b (x := a + 1) (y := resetExp a D) (by omega) (D + 1)
  have hsub2 : resetExp a D - (a + 1) = (a + 2) * (2 ^ (D - 1) - 1) := by omega
  rw [hsub2] at hexp
  have hbpos : 0 < b ^ (D + 1) := Nat.pos_of_ne_zero (by
    intro h0; have := (Nat.pow_eq_zero.mp h0).1; omega)
  have hpos1 : 0 < (D - 1) * b ^ (D + 1) := Nat.mul_pos (by omega) hbpos
  have hpos2 : 0 < ((a + 2) * (2 ^ (D - 1) - 1)) * b ^ (D + 1) := by
    have hge2 : 2 ≤ 2 ^ (D - 1) := by
      have h1 : 2 ^ 1 ≤ 2 ^ (D - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using h1
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hbpos
  exact ⟨hlin, hexp, by omega, by omega⟩

end PersistentRank
end RankSmoothingNOF
