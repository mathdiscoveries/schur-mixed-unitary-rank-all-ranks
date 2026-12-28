/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Palomar Challenge: Unconditional Quadratic Mixed-Unitary Rank `(r - 1)² + 1` at Every Choi Rank `r ≥ 3`

Definitions verbatim as in `SchurMixedUnitaryRankAllRanks/Defs.lean`; six compared
theorems matched by `Solution.lean` via `comparator.json`.

All six compared theorems are proved unconditionally in pure-kernel Lean 4 with zero
external hypotheses (`0 sorry` outside `Challenge.lean`, `0 native_decide`, standard
axioms `{propext, Classical.choice, Quot.sound}` only):
1. `schur_mixed_unitary_iff_toroidal` (Girard et al., arXiv:2003.14405, Prop. 12);
2. `lifted_atoms_unimodular_and_exhaustive` (unimodularity, exact exhaustiveness, and
   exact count `6 · 2^(r - 3)` of admissible phase rays for the lifted `p = 3` frame `T_r`);
3. `lifted_span_finrank_eq` (exact real span dimension `(r - 1)² + 1` of the `6 · 2^(r - 3)`
   rank-1 correlation atoms);
4. `liftedChannelMatrix_ranks` (exact Choi rank `r` and Kraus operator-system dimension
   `2r - 1` for every strictly positive mixture of the lifted atoms);
5. `schur_mixed_unitary_rank_all_ranks` (headline unconditional theorem: for every integer
   `r ≥ 3`, existence of strictly positive rational weights yielding a `2r × 2r` Schur
   correlation matrix of Choi rank `r`, operator-system dimension `2r - 1`, and exact
   mixed-unitary rank `(r - 1)² + 1`);
6. `r4_explicit_rank_ten` (explicit rational witness `(1, 2, …, 12) / 78` at the first
   composite Choi rank `r = 4`, attaining exact mixed-unitary rank `10`).
-/

@[expose] public section

namespace SchurMixedUnitaryRankAllRanks

open scoped BigOperators Matrix

/-- Entrywise (Hadamard / Schur) product of two `n × n` complex matrices. -/
def hadamard {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => A i j * B i j

/-- A complex `n × n` matrix `B` is a correlation matrix if it is Hermitian,
positive semidefinite, and has all diagonal entries equal to `1`. -/
def IsCorrelationMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Bᴴ = B ∧
  (∀ v : Fin n → ℂ, 0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (v i) * B i j * v j).re) ∧
  (∀ i : Fin n, B i i = 1)

/-- The Schur channel `X ↦ hadamard B X` admits a mixed-unitary decomposition
of length `N` with strictly positive weights summing to `1`. -/
def HasMixedUnitaryDecomp {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (N : ℕ) : Prop :=
  ∃ (w : Fin N → ℝ) (U : Fin N → Matrix (Fin n) (Fin n) ℂ),
    (∀ a, 0 < w a) ∧
    (∑ a : Fin N, w a = 1) ∧
    (∀ a, U a * (U a)ᴴ = 1 ∧ (U a)ᴴ * U a = 1) ∧
    (∀ X : Matrix (Fin n) (Fin n) ℂ,
      hadamard B X = ∑ a : Fin N, (w a : ℂ) • (U a * X * (U a)ᴴ))

/-- A toroidal decomposition of length `N` expresses `B` as a convex combination of
`N` outer products `x_a x_a^*` of unimodular vectors with strictly positive weights.
Each outer product has rank one for `n ≥ 1`. Under the empty-matrix convention
for `n = 0`, each has rank zero. -/
def HasToroidalDecomp {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (N : ℕ) : Prop :=
  ∃ (w : Fin N → ℝ) (x : Fin N → Fin n → ℂ),
    (∀ a, 0 < w a) ∧
    (∑ a : Fin N, w a = 1) ∧
    (∀ a i, ‖x a i‖ = 1) ∧
    B = ∑ a : Fin N, (w a : ℂ) • Matrix.vecMulVec (x a) (star (x a))

/-- `N` is the exact mixed-unitary rank of the Schur channel `X ↦ hadamard B X`. -/
def IsMixedUnitaryRank {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (N : ℕ) : Prop :=
  HasMixedUnitaryDecomp B N ∧ ∀ M, HasMixedUnitaryDecomp B M → N ≤ M

/-- Primitive cube root of unity `ζ₃ = exp(2πi / 3)`. -/
noncomputable def zeta3 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

/-- The six normalized quadratic-phase MUB chirps on `ℂ³`:
`z_{t, j}(ℓ) = ζ₃^{(t + 1) ℓ² + j ℓ}` for `t : Fin 2`, `j : Fin 3`. -/
noncomputable def seedChirp (t : Fin 2) (j : Fin 3) : Fin 3 → ℂ :=
  fun z => zeta3 ^ ((t.val + 1) * z.val ^ 2 + j.val * z.val)

/-- Distinct rational lifting parameters `t_k = (k + 1) / (r - 2) ∈ (0, 1)` for `k : Fin (r - 3)`. -/
noncomputable def liftParam (r : ℕ) (k : Fin (r - 3)) : ℝ :=
  ((k.val + 1 : ℕ) : ℝ) / ((r - 2 : ℕ) : ℝ)

/-- The `r × 2r` frame matrix `Q_r` whose conjugate transpose `T_r = Q_rᴴ : ℂ^r → ℂ^{2r}`
acts by `T_r(z, y) = (z, y, F₃^* z, (y_k + z_0 + t_k z_1)_{k=0}^{r-4})`. -/
noncomputable def liftedFrame (r : ℕ) : Matrix (Fin r) (Fin (2 * r)) ℂ :=
  Matrix.of fun i μ =>
    if μ.val < r then
      if i.val = μ.val then 1 else 0
    else if μ.val < r + 3 then
      if i.val < 3 then
        ((Real.sqrt 3 : ℂ))⁻¹ * zeta3 ^ ((μ.val - r) * i.val)
      else 0
    else
      let j := μ.val - (r + 3)
      if i.val = 0 then 1
      else if i.val = 1 then
        if h : j < r - 3 then (liftParam r ⟨j, h⟩ : ℂ) else 0
      else if i.val = 3 + j then 1
      else 0

/-- Linear form `L_k(t, j) = 1 + t_k · (seedChirp t j 1)` for lifted index `k : Fin (r - 3)`. -/
noncomputable def liftShift (r : ℕ) (t : Fin 2) (j : Fin 3) (k : Fin (r - 3)) : ℂ :=
  1 + (liftParam r k : ℂ) * seedChirp t j 1

/-- Orthogonal displacement `d_k = i · L_k · √(|L_k|⁻² - 1/4)` giving the two unit-circle
intersections `y_k = -L_k / 2 ± d_k` solving `|y_k| = |y_k + L_k| = 1`. -/
noncomputable def liftOffset (r : ℕ) (t : Fin 2) (j : Fin 3) (k : Fin (r - 3)) : ℂ :=
  Complex.I * liftShift r t j k *
    (Real.sqrt ((Complex.normSq (liftShift r t j k))⁻¹ - 1 / 4) : ℂ)

/-- Normalized admissible preimage vector `v(t, j, ε) = (z, y) ∈ ℂ^r` for seed `(t, j)`
and independent sign vector `ε : Fin (r - 3) → Bool`. -/
noncomputable def liftedPreimage (r : ℕ)
    (s : Fin 2 × Fin 3 × (Fin (r - 3) → Bool)) : Fin r → ℂ :=
  fun i =>
    if h3 : i.val < 3 then
      seedChirp s.1 s.2.1 ⟨i.val, h3⟩
    else if hk : i.val - 3 < r - 3 then
      -(liftShift r s.1 s.2.1 ⟨i.val - 3, hk⟩ / 2) +
        (if s.2.2 ⟨i.val - 3, hk⟩ then (1 : ℂ) else -1) *
          liftOffset r s.1 s.2.1 ⟨i.val - 3, hk⟩
    else 0

/-- The `2r`-component correlation atom vector `x_s = T_r v_s = (liftedFrame r)ᴴ v_s`. -/
noncomputable def liftedAtomVec (r : ℕ)
    (s : Fin 2 × Fin 3 × (Fin (r - 3) → Bool)) : Fin (2 * r) → ℂ :=
  (liftedFrame r)ᴴ.mulVec (liftedPreimage r s)

/-- The `2r × 2r` rank-1 correlation matrix atom `E_s = x_s x_s^*`. -/
noncomputable def liftedAtomMat (r : ℕ)
    (s : Fin 2 × Fin 3 × (Fin (r - 3) → Bool)) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
  Matrix.vecMulVec (liftedAtomVec r s) (star (liftedAtomVec r s))

/-- Weighted combination `B_w = ∑_s w_s E_s` of the `6 · 2^(r - 3)` lifted correlation atoms. -/
noncomputable def liftedChannelMatrix (r : ℕ)
    (w : Fin 2 × Fin 3 × (Fin (r - 3) → Bool) → ℝ) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
  ∑ s : Fin 2 × Fin 3 × (Fin (r - 3) → Bool), (w s : ℂ) • liftedAtomMat r s

/-- Explicit rational weight vector `(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12) / 78` on the
12 lifted phase rays at the first composite Choi rank `r = 4`. -/
noncomputable def r4WitnessWeights : Fin 2 × Fin 3 × (Fin (4 - 3) → Bool) → ℝ :=
  fun s =>
    (((2 * (3 * s.1.val + s.2.1.val) + (if s.2.2 ⟨0, Nat.zero_lt_one⟩ then 0 else 1) + 1 : ℕ) : ℝ)) / 78

/-- Theorem 1 (Girard et al., arXiv:2003.14405, Prop. 12 — proved unconditionally):
For every correlation matrix `B`, the Schur channel `X ↦ hadamard B X` admits a
mixed-unitary decomposition of length `N` if and only if `B` admits a toroidal
decomposition of length `N`. -/
theorem schur_mixed_unitary_iff_toroidal
    {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : IsCorrelationMatrix B) (N : ℕ) :
    HasMixedUnitaryDecomp B N ↔ HasToroidalDecomp B N := by
  sorry

/-- Theorem 2 (Unconditional phase-ray classification — zero external hypotheses):
For every integer `r ≥ 3`, every lifted atom vector `liftedAtomVec r s` is unimodular,
the map `s ↦ liftedAtomMat r s` is injective (so there are exactly `6 · 2^(r - 3)` distinct
atoms), and every unimodular vector `x ∈ 𝕋^{2r} ∩ range (liftedFrame r)ᴴ` has outer product
`x x^* = liftedAtomMat r s` for some `s`. -/
theorem lifted_atoms_unimodular_and_exhaustive (r : ℕ) (hr : 3 ≤ r) :
    (∀ s μ, ‖liftedAtomVec r s μ‖ = 1) ∧
    Function.Injective (liftedAtomMat r) ∧
    (∀ (x : Fin (2 * r) → ℂ) (v : Fin r → ℂ),
      (∀ μ, ‖x μ‖ = 1) →
      x = (liftedFrame r)ᴴ.mulVec v →
      ∃ s : Fin 2 × Fin 3 × (Fin (r - 3) → Bool),
        Matrix.vecMulVec x (star x) = liftedAtomMat r s) := by
  sorry

/-- Theorem 3 (Exact real span dimension — proved unconditionally for every `r ≥ 3`):
The real linear span of the `6 · 2^(r - 3)` rank-1 correlation atoms `liftedAtomMat r s`
has exact real dimension `(r - 1)² + 1`. -/
theorem lifted_span_finrank_eq (r : ℕ) (hr : 3 ≤ r) :
    Module.finrank ℝ
      (Submodule.span ℝ
        (Set.range fun s : Fin 2 × Fin 3 × (Fin (r - 3) → Bool) =>
          liftedAtomMat r s)) = (r - 1) ^ 2 + 1 := by
  sorry

/-- Theorem 4 (Exact Choi rank and operator-system dimension — proved unconditionally):
For every integer `r ≥ 3` and every strictly positive probability weight vector `w` on the
`6 · 2^(r - 3)` lifted rays, `B = liftedChannelMatrix r w` is a `2r × 2r` correlation matrix
of Choi rank `r` and Kraus operator-system dimension `rank(B ∘ B̄) = 2r - 1`. -/
theorem liftedChannelMatrix_ranks (r : ℕ) (hr : 3 ≤ r)
    (w : Fin 2 × Fin 3 × (Fin (r - 3) → Bool) → ℝ)
    (hw_pos : ∀ s, 0 < w s)
    (hw_sum : ∑ s, w s = 1) :
    IsCorrelationMatrix (liftedChannelMatrix r w) ∧
    (liftedChannelMatrix r w).rank = r ∧
    (hadamard (liftedChannelMatrix r w) ((liftedChannelMatrix r w).map star)).rank =
      2 * r - 1 := by
  sorry

/-- Theorem 5 (Headline unconditional theorem — every integer Choi rank `r ≥ 3`, zero external
hypotheses): For every integer `r ≥ 3`, there exists a strictly positive rational probability
weight vector `w` on the `6 · 2^(r - 3)` lifted phase rays whose `2r × 2r` correlation matrix
`liftedChannelMatrix r (fun s => (w s : ℝ))` has Choi rank `r`, operator-system dimension
`2r - 1`, and exact mixed-unitary rank `(r - 1)² + 1`. -/
theorem schur_mixed_unitary_rank_all_ranks (r : ℕ) (hr : 3 ≤ r) :
    ∃ w : Fin 2 × Fin 3 × (Fin (r - 3) → Bool) → ℚ,
      (∀ s, 0 < w s) ∧
      (∑ s, w s = 1) ∧
      IsCorrelationMatrix (liftedChannelMatrix r (fun s => (w s : ℝ))) ∧
      (liftedChannelMatrix r (fun s => (w s : ℝ))).rank = r ∧
      (hadamard (liftedChannelMatrix r (fun s => (w s : ℝ)))
        ((liftedChannelMatrix r (fun s => (w s : ℝ))).map star)).rank = 2 * r - 1 ∧
      IsMixedUnitaryRank (liftedChannelMatrix r (fun s => (w s : ℝ))) ((r - 1) ^ 2 + 1) := by
  sorry

/-- Theorem 6 (Explicit composite-rank witness at `r = 4` — proved unconditionally):
The explicit rational weight vector `(1, 2, …, 12) / 78` yields an `8 × 8` Schur correlation
matrix of Choi rank `4`, operator-system dimension `7`, and exact mixed-unitary rank `10`. -/
theorem r4_explicit_rank_ten :
    IsCorrelationMatrix (liftedChannelMatrix 4 r4WitnessWeights) ∧
    (liftedChannelMatrix 4 r4WitnessWeights).rank = 4 ∧
    (hadamard (liftedChannelMatrix 4 r4WitnessWeights)
      ((liftedChannelMatrix 4 r4WitnessWeights).map star)).rank = 7 ∧
    IsMixedUnitaryRank (liftedChannelMatrix 4 r4WitnessWeights) 10 := by
  sorry

end SchurMixedUnitaryRankAllRanks
