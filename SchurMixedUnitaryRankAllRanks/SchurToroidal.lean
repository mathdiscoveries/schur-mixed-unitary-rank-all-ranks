/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import SchurMixedUnitaryRankAllRanks.Defs
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Zify

/-!
# Schur Channels, Toroidal Decompositions, Carathéodory Reduction, and Hyperplane Avoidance

Proves:
1. `schur_mixed_unitary_iff_toroidal` (Theorem 1 — Girard et al., arXiv:2003.14405, Prop. 12).
2. `isCorrelationMatrix_of_toroidal` (every toroidal convex combination is a correlation matrix).
3. `caratheodory_toroidal` (exact Carathéodory support reduction in any finite-dimensional real subspace).
4. `exists_rat_pos_sum_lt_avoid_hyperplanes` (rational positive tuple with sum `< 1` avoiding any
   finite list of proper real affine hyperplanes, via the moment curve).
-/

@[expose] public section

namespace SchurMixedUnitaryRankAllRanks

open scoped BigOperators Matrix
open Finset

/-! ### Elementary complex norm and star helpers -/

lemma mul_star_self_eq_normSq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj]

lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, mul_star_self_eq_normSq]

lemma mul_star_re (z : ℂ) : (z * star z).re = Complex.normSq z := by
  rw [mul_star_self_eq_normSq, Complex.ofReal_re]

lemma mul_star_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_star_self_eq_normSq, Complex.normSq_eq_norm_sq, hz]
  norm_num

lemma star_mul_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm, mul_star_eq_one_of_norm_eq_one hz]

lemma norm_eq_one_of_mul_star_eq_one {z : ℂ} (hz : z * star z = 1) : ‖z‖ = 1 := by
  have h1 : Complex.normSq z = 1 := by
    rw [← mul_star_re, hz, Complex.one_re]
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg z]

lemma norm_eq_one_iff_normSq_eq_one (z : ℂ) : ‖z‖ = 1 ↔ Complex.normSq z = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  constructor
  · intro h; rw [h]; norm_num
  · intro h; nlinarith [norm_nonneg z]

lemma real_smul_matrix_eq_complex_smul {m n : ℕ} (r : ℝ) (M : Matrix (Fin m) (Fin n) ℂ) :
    r • M = (r : ℂ) • M := by
  ext i j
  simp [Complex.real_smul]

/-! ### Theorem 1: Girard et al. Proposition 12 (Mixed-Unitary ↔ Toroidal) -/

private lemma diagonal_unit_mul {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (k i j : Fin n) :
    (U * Matrix.of (fun r s : Fin n => if r = k ∧ s = k then (1 : ℂ) else 0) * Uᴴ) i j =
      U i k * star (U j k) := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
  have hinner : ∀ x : Fin n,
      ∑ r : Fin n, U i r * (if r = k ∧ x = k then (1 : ℂ) else 0) =
        if x = k then U i k else 0 := by
    intro x
    by_cases hx : x = k
    · subst hx
      simp
    · simp [hx]
  simp_rw [hinner]
  simp

/-- Theorem 1 (Girard et al., arXiv:2003.14405, Prop. 12 — proved unconditionally):
For every correlation matrix `B`, the Schur channel `X ↦ hadamard B X` admits a
mixed-unitary decomposition of length `N` if and only if `B` admits a toroidal
decomposition of length `N`. -/
theorem schur_mixed_unitary_iff_toroidal
    {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : IsCorrelationMatrix B) (N : ℕ) :
    HasMixedUnitaryDecomp B N ↔ HasToroidalDecomp B N := by
  constructor
  · rintro ⟨w, U, hw_pos, hw_sum, hU, hEq⟩
    have hdiag : ∀ (a : Fin N) (i k : Fin n), i ≠ k → U a i k = 0 := by
      intro a i k hik
      let Ek : Matrix (Fin n) (Fin n) ℂ :=
        Matrix.of fun r s => if r = k ∧ s = k then (1 : ℂ) else 0
      have hBEk : hadamard B Ek = Ek := by
        ext r s
        simp only [hadamard, Matrix.of_apply, Ek]
        by_cases hrs : r = k ∧ s = k
        · rcases hrs with ⟨rfl, rfl⟩
          simp [hB.2.2 _]
        · simp [hrs]
      have hmat := hEq Ek
      rw [hBEk] at hmat
      have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i i).re) hmat
      have hlhs : (Ek i i).re = 0 := by
        simp [Ek, hik]
      rw [hlhs] at hentry
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Ek,
        diagonal_unit_mul] at hentry
      have hrhs :
          (∑ b : Fin N, (w b : ℂ) * (U b i k * star (U b i k))).re =
            ∑ b : Fin N, w b * Complex.normSq (U b i k) := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_star_self_eq_normSq, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hrhs] at hentry
      have hterm0 : w a * Complex.normSq (U a i k) = 0 := by
        have hnonneg : ∀ b ∈ (Finset.univ : Finset (Fin N)),
            0 ≤ w b * Complex.normSq (U b i k) := fun b _ =>
          mul_nonneg (le_of_lt (hw_pos b)) (Complex.normSq_nonneg _)
        exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hentry.symm a (Finset.mem_univ a)
      have hns : Complex.normSq (U a i k) = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt (hw_pos a))
      exact Complex.normSq_eq_zero.mp hns
    refine ⟨w, fun a i => U a i i, hw_pos, hw_sum, ?_, ?_⟩
    · intro a i
      have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) (hU a).1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hsum1 : ∑ k : Fin n, U a i k * star (U a i k) = U a i i * star (U a i i) := by
        rw [Finset.sum_eq_single i]
        · intro k _ hki
          rw [hdiag a i k hki.symm, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum1] at h1
      exact norm_eq_one_of_mul_star_eq_one h1
    · let J : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun _ _ => 1
      have hBJ : hadamard B J = B := by
        ext i j; simp [hadamard, J]
      have hmat := hEq J
      rw [hBJ] at hmat
      rw [hmat]
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J, Matrix.of_apply, mul_one]
      have hleft : ∀ r : Fin n, (∑ s : Fin n, U a i s) * star (U a j r) =
          U a i i * star (U a j r) := by
        intro r
        congr 1
        rw [Finset.sum_eq_single i]
        · intro s _ hsi; exact hdiag a i s hsi.symm
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hleft]
      rw [Finset.sum_eq_single j]
      · intro r _ hrj
        rw [hdiag a j r hrj.symm, star_zero, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
  · rintro ⟨w, x, hw_pos, hw_sum, hx, hB_eq⟩
    refine ⟨w, fun a => Matrix.diagonal (x a), hw_pos, hw_sum, ?_, ?_⟩
    · intro a
      constructor
      · ext i j
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
          Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte]
            exact mul_star_eq_one_of_norm_eq_one (hx a i)
          · intro k _ hki
            simp only [hki.symm, ↓reduceIte, zero_mul]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · simp only [hij, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hik : i = k
          · subst hik
            simp only [Ne.symm hij, ↓reduceIte, star_zero, mul_zero]
          · simp only [hik, ↓reduceIte, zero_mul]
      · ext i j
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
          Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte]
            exact star_mul_eq_one_of_norm_eq_one (hx a i)
          · intro k _ hki
            simp only [hki, ↓reduceIte, star_zero, zero_mul]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · simp only [hij, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hik : i = k
          · subst hik
            simp only [hij, ↓reduceIte, mul_zero]
          · simp only [Ne.symm hik, ↓reduceIte, star_zero, zero_mul]
    · intro X
      ext i j
      rw [hB_eq]
      simp only [hadamard, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hdiagmul :
          (Matrix.diagonal (x a) * X * (Matrix.diagonal (x a))ᴴ) i j =
            x a i * X i j * star (x a j) := by
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
        have h1 : ∀ r : Fin n,
            (∑ s : Fin n, (if i = s then x a i else 0) * X s r) = x a i * X i r := by
          intro r
          rw [Finset.sum_eq_single i]
          · simp
          · intro s _ hsi; simp [hsi.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        simp_rw [h1]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
        · intro r _ hrj
          simp only [hrj.symm, ↓reduceIte, star_zero, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hdiagmul]
      ring

/-! ### Correlation matrices from toroidal convex combinations -/

lemma isCorrelationMatrix_of_toroidal
    {n N : ℕ} (w : Fin N → ℝ) (x : Fin N → Fin n → ℂ)
    (hw_nonneg : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : Fin N, w a = 1)
    (hx : ∀ a i, ‖x a i‖ = 1) :
    IsCorrelationMatrix (∑ a : Fin N, (w a : ℂ) • Matrix.vecMulVec (x a) (star (x a))) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul',
      Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  · intro v
    have hrewrite :
        (∑ i : Fin n, ∑ j : Fin n,
            star (v i) *
              (∑ a : Fin N, (w a : ℂ) • Matrix.vecMulVec (x a) (star (x a))) i j * v j) =
          ∑ a : Fin N, (w a : ℂ) *
            ((∑ i : Fin n, star (v i) * x a i) * star (∑ i : Fin n, star (v i) * x a i)) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, Pi.star_apply]
      calc
        ∑ i : Fin n, ∑ j : Fin n,
            star (v i) * (∑ a : Fin N, (w a : ℂ) * (x a i * star (x a j))) * v j
            = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin N,
                (w a : ℂ) * ((star (v i) * x a i) * (star (x a j) * v j)) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ a : Fin N, ∑ i : Fin n, ∑ j : Fin n,
              (w a : ℂ) * ((star (v i) * x a i) * (star (x a j) * v j)) := by
              calc
                ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin N,
                    (w a : ℂ) * ((star (v i) * x a i) * (star (x a j) * v j))
                    = ∑ i : Fin n, ∑ a : Fin N, ∑ j : Fin n,
                        (w a : ℂ) * ((star (v i) * x a i) * (star (x a j) * v j)) := by
                      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ a : Fin N, ∑ i : Fin n, ∑ j : Fin n,
                      (w a : ℂ) * ((star (v i) * x a i) * (star (x a j) * v j)) :=
                      Finset.sum_comm
        _ = ∑ a : Fin N, (w a : ℂ) *
              ((∑ i : Fin n, star (v i) * x a i) * star (∑ i : Fin n, star (v i) * x a i)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              have hpull :
                  ∑ i : Fin n, ∑ j : Fin n,
                      (w a : ℂ) * ((star (v i) * x a i) * (star (x a j) * v j)) =
                    (w a : ℂ) * ∑ i : Fin n, ∑ j : Fin n,
                      (star (v i) * x a i) * (star (x a j) * v j) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
              rw [hpull]
              congr 1
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [star_mul', star_star]
              ring
    rw [hrewrite, Complex.re_sum]
    refine Finset.sum_nonneg fun a _ => ?_
    rw [mul_star_self_eq_normSq, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (hw_nonneg a) (Complex.normSq_nonneg _)
  · intro i
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Pi.star_apply]
    have h1 : ∀ a : Fin N, (w a : ℂ) * (x a i * star (x a i)) = (w a : ℂ) := by
      intro a
      rw [mul_star_eq_one_of_norm_eq_one (hx a i), mul_one]
    simp_rw [h1]
    rw [← Complex.ofReal_sum, hw_sum, Complex.ofReal_one]

/-! ### Carathéodory support reduction in a finite-dimensional real subspace -/

lemma caratheodory_toroidal
    {n K : ℕ} (hn : 0 < n)
    (S : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (hS : Module.finrank ℝ S ≤ K)
    {M : ℕ} (w : Fin M → ℝ) (x : Fin M → Fin n → ℂ)
    (hw_pos : ∀ a, 0 < w a) (hw_sum : ∑ a : Fin M, w a = 1)
    (hx : ∀ a i, ‖x a i‖ = 1)
    (hmem : ∀ a, Matrix.vecMulVec (x a) (star (x a)) ∈ S) :
    ∃ N : ℕ, N ≤ K ∧
      HasToroidalDecomp
        (∑ a : Fin M, (w a : ℂ) • Matrix.vecMulVec (x a) (star (x a))) N := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hMK : M ≤ K
    · exact ⟨M, hMK, ⟨w, x, hw_pos, hw_sum, hx, rfl⟩⟩
    · push Not at hMK
      have hcard_gt : Module.finrank ℝ S < Fintype.card (Fin M) := by
        simp only [Fintype.card_fin]
        exact lt_of_le_of_lt hS hMK
      let g : Fin M → S := fun a => ⟨Matrix.vecMulVec (x a) (star (x a)), hmem a⟩
      have hnotli : ¬ LinearIndependent ℝ g := by
        intro hli
        have hle := hli.fintype_card_le_finrank
        omega
      rw [Fintype.linearIndependent_iff] at hnotli
      push Not at hnotli
      rcases hnotli with ⟨γ, hγ_sum, a_nz, ha_nz⟩
      have hγ_mat : ∑ a : Fin M, γ a • Matrix.vecMulVec (x a) (star (x a)) = 0 := by
        have := congrArg (fun u : S => (u : Matrix (Fin n) (Fin n) ℂ)) hγ_sum
        simpa [g] using this
      have hγ_coeff_sum : ∑ a : Fin M, γ a = 0 := by
        have h00 := congrArg
          (fun A : Matrix (Fin n) (Fin n) ℂ => (A ⟨0, hn⟩ ⟨0, hn⟩).re) hγ_mat
        have hstep :
            ((∑ a : Fin M, γ a • Matrix.vecMulVec (x a) (star (x a))) ⟨0, hn⟩ ⟨0, hn⟩).re =
              ∑ a : Fin M, γ a := by
          rw [Matrix.sum_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.smul_apply, Complex.real_smul, Matrix.vecMulVec_apply, Pi.star_apply,
            mul_star_eq_one_of_norm_eq_one (hx a ⟨0, hn⟩), mul_one, Complex.ofReal_re]
        rw [hstep, Matrix.zero_apply, Complex.zero_re] at h00
        exact h00
      have hex_pos : ∃ a : Fin M, 0 < γ a := by
        by_contra hno
        push Not at hno
        have hall0 : ∀ a ∈ (Finset.univ : Finset (Fin M)), γ a = 0 :=
          (Finset.sum_eq_zero_iff_of_nonpos (fun a _ => hno a)).mp hγ_coeff_sum
        exact ha_nz (hall0 a_nz (Finset.mem_univ _))
      let P : Finset (Fin M) := Finset.univ.filter fun a => 0 < γ a
      have hP : P.Nonempty := by
        rcases hex_pos with ⟨a, ha⟩
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
      rcases Finset.exists_min_image P (fun a => w a / γ a) hP with ⟨a₀, ha₀P, ha₀_min⟩
      have hγ₀_pos : 0 < γ a₀ := (Finset.mem_filter.mp ha₀P).2
      let θ : ℝ := w a₀ / γ a₀
      have hθ_pos : 0 < θ := div_pos (hw_pos a₀) hγ₀_pos
      let w' : Fin M → ℝ := fun a => w a - θ * γ a
      have hw'_a₀ : w' a₀ = 0 := by
        dsimp [w', θ]
        field_simp [ne_of_gt hγ₀_pos]
        ring
      have hw'_nonneg : ∀ a : Fin M, 0 ≤ w' a := by
        intro a
        by_cases hγa : 0 < γ a
        · have haP : a ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγa⟩
          have hle : θ ≤ w a / γ a := ha₀_min a haP
          have hmul : θ * γ a ≤ w a := (le_div_iff₀ hγa).mp hle
          dsimp [w']
          linarith
        · push Not at hγa
          dsimp [w']
          nlinarith [hw_pos a]
      have hw'_sum : ∑ a : Fin M, w' a = 1 := by
        simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, hγ_coeff_sum,
          mul_zero, sub_zero]
      have hw'_mat :
          ∑ a : Fin M, (w' a : ℂ) • Matrix.vecMulVec (x a) (star (x a)) =
            ∑ a : Fin M, (w a : ℂ) • Matrix.vecMulVec (x a) (star (x a)) := by
        have hsub :
            ∑ a : Fin M, (w' a : ℂ) • Matrix.vecMulVec (x a) (star (x a)) =
              (∑ a : Fin M, (w a : ℂ) • Matrix.vecMulVec (x a) (star (x a))) -
                (θ : ℂ) • ∑ a : Fin M, (γ a : ℂ) • Matrix.vecMulVec (x a) (star (x a)) := by
          have hterm : ∀ a : Fin M,
              (w' a : ℂ) • Matrix.vecMulVec (x a) (star (x a)) =
                (w a : ℂ) • Matrix.vecMulVec (x a) (star (x a)) -
                  (θ : ℂ) • ((γ a : ℂ) • Matrix.vecMulVec (x a) (star (x a))) := by
            intro a
            rw [← real_smul_matrix_eq_complex_smul, ← real_smul_matrix_eq_complex_smul,
              ← real_smul_matrix_eq_complex_smul, ← real_smul_matrix_eq_complex_smul]
            dsimp [w']
            rw [sub_smul, mul_smul]
          simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.smul_sum]
        rw [hsub]
        have hγ_matC :
            ∑ a : Fin M, (γ a : ℂ) • Matrix.vecMulVec (x a) (star (x a)) = 0 := by
          rw [← hγ_mat]
          refine Finset.sum_congr rfl fun a _ => (real_smul_matrix_eq_complex_smul _ _).symm
        rw [hγ_matC, smul_zero, sub_zero]
      let T : Finset (Fin M) := Finset.univ.filter fun a => 0 < w' a
      have ha₀_not_T : a₀ ∉ T := by
        simp [T, hw'_a₀]
      have hT_lt : T.card < M := by
        have hss : T ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro heq
          have : a₀ ∈ T := heq ▸ Finset.mem_univ a₀
          exact ha₀_not_T this
        simpa using Finset.card_lt_card hss
      let eT : Fin T.card ≃ { a : Fin M // a ∈ T } :=
        (Finset.equivFin T).symm
      have hw'_zero_outside : ∀ a : Fin M, a ∉ T → w' a = 0 := by
        intro a ha
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
        exact le_antisymm ha (hw'_nonneg a)
      have hsum_T : ∑ b : Fin T.card, w' (eT b).val = 1 := by
        rw [← hw'_sum]
        calc
          ∑ b : Fin T.card, w' (eT b).val
              = ∑ a : { a : Fin M // a ∈ T }, w' a.val :=
                Fintype.sum_equiv eT _ (fun a => w' a.val) (fun _ => rfl)
          _ = ∑ a ∈ T, w' a := Finset.sum_coe_sort T w'
          _ = ∑ a : Fin M, w' a := by
                refine Finset.sum_subset (Finset.subset_univ T) fun a _ ha => ?_
                exact hw'_zero_outside a ha
      have hmat_T :
          ∑ b : Fin T.card,
              (w' (eT b).val : ℂ) • Matrix.vecMulVec (x (eT b).val) (star (x (eT b).val)) =
            ∑ a : Fin M, (w a : ℂ) • Matrix.vecMulVec (x a) (star (x a)) := by
        rw [← hw'_mat]
        calc
          ∑ b : Fin T.card,
              (w' (eT b).val : ℂ) • Matrix.vecMulVec (x (eT b).val) (star (x (eT b).val))
              = ∑ a : { a : Fin M // a ∈ T },
                  (w' a.val : ℂ) • Matrix.vecMulVec (x a.val) (star (x a.val)) :=
                Fintype.sum_equiv eT _ _ (fun _ => rfl)
          _ = ∑ a ∈ T, (w' a : ℂ) • Matrix.vecMulVec (x a) (star (x a)) :=
                Finset.sum_coe_sort T (fun a => (w' a : ℂ) • Matrix.vecMulVec (x a) (star (x a)))
          _ = ∑ a : Fin M, (w' a : ℂ) • Matrix.vecMulVec (x a) (star (x a)) := by
                refine Finset.sum_subset (Finset.subset_univ T) fun a _ ha => ?_
                rw [hw'_zero_outside a ha, Complex.ofReal_zero, zero_smul]
      rcases ih T.card hT_lt (fun b => w' (eT b).val) (fun b => x (eT b).val)
        (fun b => (Finset.mem_filter.mp (eT b).property).2)
        hsum_T
        (fun b => hx (eT b).val)
        (fun b => hmem (eT b).val) with ⟨N, hNK, hdec⟩
      rw [hmat_T] at hdec
      exact ⟨N, hNK, hdec⟩

/-! ### Avoiding finitely many proper real affine hyperplanes over `ℚ_{>0}^D` -/

lemma exists_rat_pos_sum_lt_avoid_hyperplanes
    {D : ℕ} (hD : 0 < D)
    (L : List ((Fin D → ℝ) × ℝ))
    (hL : ∀ p ∈ L, ∃ k : Fin D, p.1 k ≠ 0) :
    ∃ q : Fin D → ℚ,
      (∀ k : Fin D, 0 < q k) ∧
      (∑ k : Fin D, q k < 1) ∧
      (∀ p ∈ L, ∑ k : Fin D, p.1 k * (q k : ℝ) ≠ p.2) := by
  classical
  let polyOf : ((Fin D → ℝ) × ℝ) → Polynomial ℝ := fun p =>
    (∑ k : Fin D, Polynomial.C (p.1 k / (2 * (D : ℝ))) * Polynomial.X ^ (k.val + 1)) -
      Polynomial.C p.2
  have hpoly_ne : ∀ p ∈ L, polyOf p ≠ 0 := by
    intro p hp
    rcases hL p hp with ⟨k₀, hk₀⟩
    intro hzero
    have hcoeff := congrArg (fun P : Polynomial ℝ => P.coeff (k₀.val + 1)) hzero
    simp only [polyOf, Polynomial.coeff_zero, Polynomial.coeff_sub,
      Polynomial.coeff_C, Nat.succ_ne_zero, ↓reduceIte, sub_zero,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single k₀] at hcoeff
    · simp only [↓reduceIte] at hcoeff
      have h2D : (2 * (D : ℝ)) ≠ 0 := by positivity
      exact hk₀ ((div_eq_zero_iff.mp hcoeff).resolve_right h2D)
    · intro k _ hkne
      have hval : k₀.val + 1 ≠ k.val + 1 := by
        intro heq
        exact hkne (Fin.ext (Nat.succ.inj heq).symm)
      simp only [hval, ↓reduceIte]
    · intro hk; exact absurd (Finset.mem_univ k₀) hk
  let bad : Finset ℝ := L.toFinset.biUnion fun p => (polyOf p).roots.toFinset
  let fQ : ℕ → ℚ := fun n => (1 : ℚ) / ((n : ℚ) + 2)
  let f : ℕ → ℝ := fun n => (fQ n : ℝ)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hq : fQ a = fQ b := Rat.cast_injective hab
    dsimp [fQ] at hq
    have hlin : (a : ℚ) + 2 = (b : ℚ) + 2 := inv_injective (by simpa [one_div] using hq)
    exact Nat.cast_injective (add_right_cancel hlin)
  have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hf_inj
  rcases hinf.exists_notMem_finset bad with ⟨x, ⟨n, rfl⟩, hx_not_bad⟩
  let t : ℚ := (1 : ℚ) / ((n : ℚ) + 2)
  have ht_pos : (0 : ℚ) < t := by dsimp [t]; positivity
  have ht_lt_one : t < 1 := by
    dsimp [t]
    rw [div_lt_one (by positivity : (0 : ℚ) < (n : ℚ) + 2)]
    linarith [show (0 : ℚ) ≤ (n : ℚ) from Nat.cast_nonneg n]
  let q : Fin D → ℚ := fun k => ((1 : ℚ) / (2 * (D : ℚ))) * t ^ (k.val + 1)
  refine ⟨q, ?_, ?_, ?_⟩
  · intro k
    dsimp [q]
    have hD_pos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
    positivity
  · have hterm_lt : ∀ k : Fin D, q k < (1 : ℚ) / (2 * (D : ℚ)) := by
      intro k
      dsimp [q]
      have hpow : t ^ (k.val + 1) < 1 := pow_lt_one₀ (le_of_lt ht_pos) ht_lt_one (Nat.succ_ne_zero _)
      have hD_pos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
      have hc_pos : (0 : ℚ) < (1 : ℚ) / (2 * (D : ℚ)) := by positivity
      nlinarith
    have hsum_lt : ∑ k : Fin D, q k < ∑ _k : Fin D, ((1 : ℚ) / (2 * (D : ℚ))) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hD⟩⟩)
        (fun k _ => hterm_lt k)
    have hconst : ∑ _k : Fin D, ((1 : ℚ) / (2 * (D : ℚ))) = (1 : ℚ) / 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD)
      field_simp [hD_ne]
    linarith
  · intro p hp heq
    have heval0 : (polyOf p).eval (t : ℝ) = 0 := by
      simp only [polyOf, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      have hmatch :
          ∑ k : Fin D, p.1 k / (2 * (D : ℝ)) * (t : ℝ) ^ (k.val + 1) =
            ∑ k : Fin D, p.1 k * (q k : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [q]
        push_cast
        ring
      rw [hmatch, heq, sub_self]
    have hmem_root : (t : ℝ) ∈ (polyOf p).roots :=
      (Polynomial.mem_roots (hpoly_ne p hp)).mpr heval0
    have hmem_bad : (t : ℝ) ∈ bad := by
      refine Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, ?_⟩
      exact Multiset.mem_toFinset.mpr hmem_root
    exact hx_not_bad (by simpa [f, fQ, t] using hmem_bad)

end SchurMixedUnitaryRankAllRanks
