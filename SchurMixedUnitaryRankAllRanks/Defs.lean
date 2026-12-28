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
# Core Definitions for Unconditional Quadratic Mixed-Unitary Rank at Every Choi Rank `r ≥ 3`

Verbatim copies of all 16 specification definitions in `Challenge.lean`.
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

end SchurMixedUnitaryRankAllRanks
