/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import SchurMixedUnitaryRankAllRanks.SchurToroidal

/-!
# Elementary `p = 3` Seed Classification, 5-Dimensional Seed Span, and Cross-Column Injectivity

Proves completely from scratch (zero external hypotheses):
1. Basic algebraic and analytic identities for `ζ₃ = exp(2πi / 3)` (`zeta3_pow_three`,
   `zeta3_sum_zero`, `zeta3_im`, `star_zeta3`).
2. `seedChirp_norm` and `seedChirp_fourier_norm` for all six `p = 3` chirps.
3. `p3_biunimodular_classification`: every `z : Fin 3 → ℂ` with `z 0 = 1`, `‖z i‖ = 1` for all `i`,
   and `‖(F₃^* z)_k‖ = 1` for all `k` equals `seedChirp t j` for some `(t, j) : Fin 2 × Fin 3`.
   By `seedChirp_injective`, different pairs `(t, j)` give different chirps, so the pair is unique.
4. `seedSpan5`: exact 5-dimensional real span of `{seedChirp t j ⊗ (seedChirp t j)^*}` in
   `M_3(ℂ)` (`finrank_seedSpan5`); every `M` in it is Hermitian with equal diagonal entries and
   `M 0 1 + M 1 2 + M 2 0 = 0` (`mem_seedSpan5_props`, this direction only); and
   `seedSpan5_mulVec_a_injective` for every `0 < t < 1` (`a = (1, t, 0)^T`).
-/

@[expose] public section

namespace SchurMixedUnitaryRankAllRanks

open scoped BigOperators Matrix
open Finset

/-! ### Section 1: Cube root of unity `zeta3` -/

lemma zeta3_eq_exp_ofReal_mul_I :
    zeta3 = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
  unfold zeta3
  congr 1
  push_cast
  ring

lemma zeta3_norm : ‖zeta3‖ = 1 := by
  rw [zeta3_eq_exp_ofReal_mul_I]
  exact Complex.norm_exp_ofReal_mul_I _

lemma zeta3_ne_zero : zeta3 ≠ 0 := by
  unfold zeta3
  exact Complex.exp_ne_zero _

lemma zeta3_pow_three : zeta3 ^ 3 = 1 := by
  rw [zeta3_eq_exp_ofReal_mul_I, ← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma zeta3_ne_one : zeta3 ≠ 1 := by
  rw [zeta3_eq_exp_ofReal_mul_I]
  intro h
  rcases Complex.exp_eq_one_iff.mp h with ⟨k, hk⟩
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hdiv : ((1 : ℂ) / 3) = (k : ℂ) := by
    apply mul_right_cancel₀ h2piI
    calc
      (1 : ℂ) / 3 * (2 * Real.pi * Complex.I) =
          (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
  have hR : (1 : ℝ) / 3 = (k : ℝ) := by
    have := congrArg Complex.re hdiv
    simpa using this
  have h3k : (3 : ℤ) * k = 1 := by
    have : (3 : ℝ) * (k : ℝ) = 1 := by linarith
    exact_mod_cast this
  omega

lemma zeta3_sum_zero : 1 + zeta3 + zeta3 ^ 2 = 0 := by
  have h : (zeta3 - 1) * (1 + zeta3 + zeta3 ^ 2) = 0 := by
    calc
      (zeta3 - 1) * (1 + zeta3 + zeta3 ^ 2) = zeta3 ^ 3 - 1 := by ring
      _ = 0 := by rw [zeta3_pow_three, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr zeta3_ne_one)

lemma star_zeta3 : star zeta3 = zeta3 ^ 2 := by
  have h1 : zeta3 * star zeta3 = 1 := mul_star_eq_one_of_norm_eq_one zeta3_norm
  have h2 : zeta3 * zeta3 ^ 2 = 1 := by
    calc zeta3 * zeta3 ^ 2 = zeta3 ^ 3 := by ring
    _ = 1 := zeta3_pow_three
  exact mul_left_cancel₀ zeta3_ne_zero (h1.trans h2.symm)

lemma star_zeta3_sq : star (zeta3 ^ 2) = zeta3 := by
  rw [star_pow, star_zeta3]
  calc (zeta3 ^ 2) ^ 2 = zeta3 ^ 3 * zeta3 := by ring
  _ = zeta3 := by rw [zeta3_pow_three, one_mul]

lemma zeta3_re : zeta3.re = -(1 / 2 : ℝ) := by
  rw [zeta3_eq_exp_ofReal_mul_I, Complex.exp_ofReal_mul_I_re]
  have h : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

lemma zeta3_im : zeta3.im = Real.sqrt 3 / 2 := by
  rw [zeta3_eq_exp_ofReal_mul_I, Complex.exp_ofReal_mul_I_im]
  have h : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

lemma zeta3_im_pos : 0 < zeta3.im := by
  rw [zeta3_im]
  positivity

lemma zeta3_sq_ne_one : zeta3 ^ 2 ≠ 1 := by
  intro h
  have : zeta3 = 1 := by
    calc zeta3 = zeta3 ^ 3 * zeta3 := by rw [zeta3_pow_three, one_mul]
    _ = (zeta3 ^ 2) ^ 2 := by ring
    _ = 1 := by rw [h, one_pow]
  exact zeta3_ne_one this

lemma zeta3_ne_sq : zeta3 ≠ zeta3 ^ 2 := by
  intro h
  have : zeta3 = 1 := mul_left_cancel₀ zeta3_ne_zero (by
    calc zeta3 * zeta3 = zeta3 ^ 2 := by ring
    _ = zeta3 := h.symm
    _ = zeta3 * 1 := (mul_one _).symm)
  exact zeta3_ne_one this

lemma eq_one_or_zeta3_of_cube_eq_one {u : ℂ} (hu : u ^ 3 = 1) :
    u = 1 ∨ u = zeta3 ∨ u = zeta3 ^ 2 := by
  have hfac : (u - 1) * (u - zeta3) * (u - zeta3 ^ 2) = 0 := by
    have h3 := zeta3_pow_three
    have hs := zeta3_sum_zero
    linear_combination hu - (u ^ 2 - u * zeta3) * hs - h3
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

/-! ### Section 2: Six `p = 3` chirps and exact bi-unimodular classification -/

lemma seedChirp_norm (t : Fin 2) (j : Fin 3) (i : Fin 3) : ‖seedChirp t j i‖ = 1 := by
  unfold seedChirp
  rw [norm_pow, zeta3_norm, one_pow]

lemma seedChirp_zero (t : Fin 2) (j : Fin 3) : seedChirp t j 0 = 1 := by
  simp [seedChirp]

lemma seedChirp_vals :
    (seedChirp 0 0 1 = zeta3 ∧ seedChirp 0 0 2 = zeta3) ∧
    (seedChirp 0 1 1 = zeta3 ^ 2 ∧ seedChirp 0 1 2 = 1) ∧
    (seedChirp 0 2 1 = 1 ∧ seedChirp 0 2 2 = zeta3 ^ 2) ∧
    (seedChirp 1 0 1 = zeta3 ^ 2 ∧ seedChirp 1 0 2 = zeta3 ^ 2) ∧
    (seedChirp 1 1 1 = 1 ∧ seedChirp 1 1 2 = zeta3) ∧
    (seedChirp 1 2 1 = zeta3 ∧ seedChirp 1 2 2 = 1) := by
  have h3 := zeta3_pow_three
  have h4 : zeta3 ^ 4 = zeta3 := by calc zeta3 ^ 4 = zeta3 ^ 3 * zeta3 := by ring
                                      _ = zeta3 := by rw [h3, one_mul]
  have h6 : zeta3 ^ 6 = 1 := by calc zeta3 ^ 6 = (zeta3 ^ 3) ^ 2 := by ring
                                  _ = 1 := by rw [h3, one_pow]
  have h8 : zeta3 ^ 8 = zeta3 ^ 2 := by calc zeta3 ^ 8 = (zeta3 ^ 3) ^ 2 * zeta3 ^ 2 := by ring
                                          _ = zeta3 ^ 2 := by rw [h3, one_pow, one_mul]
  have h10 : zeta3 ^ 10 = zeta3 := by calc zeta3 ^ 10 = (zeta3 ^ 3) ^ 3 * zeta3 := by ring
                                        _ = zeta3 := by rw [h3, one_pow, one_mul]
  have h12 : zeta3 ^ 12 = 1 := by calc zeta3 ^ 12 = (zeta3 ^ 3) ^ 4 := by ring
                                    _ = 1 := by rw [h3, one_pow]
  simp [seedChirp, h3, h4, h6, h8, h10, h12]

/-- The 3-point inverse DFT `(F₃^* z)_k = (√3)⁻¹ ∑_{i=0}^2 star(ζ₃^{k i}) z_i`. -/
noncomputable def dft3Adj (z : Fin 3 → ℂ) (k : Fin 3) : ℂ :=
  ((Real.sqrt 3 : ℂ))⁻¹ * ∑ i : Fin 3, star (zeta3 ^ (k.val * i.val)) * z i

private lemma inv_sqrt3_mul_self :
    ((Real.sqrt 3 : ℂ))⁻¹ * ((Real.sqrt 3 : ℂ))⁻¹ = (3 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma star_inv_sqrt3 : star ((Real.sqrt 3 : ℂ))⁻¹ = ((Real.sqrt 3 : ℂ))⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

lemma dft3Adj_mul_star_eq (z : Fin 3 → ℂ) (hz : ∀ i, ‖z i‖ = 1) (k : Fin 3) :
    dft3Adj z k * star (dft3Adj z k) =
      1 + (3 : ℂ)⁻¹ *
        ((zeta3 ^ k.val) * (z 0 * star (z 1) + z 1 * star (z 2) + z 2 * star (z 0)) +
         (star (zeta3 ^ k.val)) * (star (z 0) * z 1 + star (z 1) * z 2 + star (z 2) * z 0)) := by
  have h0 : z 0 * star (z 0) = 1 := mul_star_eq_one_of_norm_eq_one (hz 0)
  have h1 : z 1 * star (z 1) = 1 := mul_star_eq_one_of_norm_eq_one (hz 1)
  have h2 : z 2 * star (z 2) = 1 := mul_star_eq_one_of_norm_eq_one (hz 2)
  have h3 := zeta3_pow_three
  have hs1 := star_zeta3
  have hs2 := star_zeta3_sq
  have hsq := inv_sqrt3_mul_self
  unfold dft3Adj
  rw [star_mul, star_inv_sqrt3]
  fin_cases k
  · -- k = 0
    simp only [zero_mul, pow_zero, star_one, one_mul,
      Fin.sum_univ_three, star_add]
    calc
      ((Real.sqrt 3 : ℂ))⁻¹ * (z 0 + z 1 + z 2) *
          ((star (z 0) + star (z 1) + star (z 2)) * ((Real.sqrt 3 : ℂ))⁻¹)
          = (((Real.sqrt 3 : ℂ))⁻¹ * ((Real.sqrt 3 : ℂ))⁻¹) *
              ((z 0 + z 1 + z 2) * (star (z 0) + star (z 1) + star (z 2))) := by ring
      _ = (3 : ℂ)⁻¹ * ((z 0 + z 1 + z 2) * (star (z 0) + star (z 1) + star (z 2))) := by rw [hsq]
      _ = 1 + (3 : ℂ)⁻¹ *
            ((z 0 * star (z 1) + z 1 * star (z 2) + z 2 * star (z 0)) +
             (star (z 0) * z 1 + star (z 1) * z 2 + star (z 2) * z 0)) := by
            linear_combination (3 : ℂ)⁻¹ * (h0 + h1 + h2)
  · -- k = 1
    simp only [Fin.val_one, one_mul, Fin.sum_univ_three, Fin.val_zero,
      Fin.val_two, pow_zero, pow_one, star_one, hs1, hs2, star_add, star_mul]
    calc
      ((Real.sqrt 3 : ℂ))⁻¹ * (z 0 + zeta3 ^ 2 * z 1 + zeta3 * z 2) *
          ((star (z 0) + star (z 1) * zeta3 + star (z 2) * zeta3 ^ 2) * ((Real.sqrt 3 : ℂ))⁻¹)
          = (((Real.sqrt 3 : ℂ))⁻¹ * ((Real.sqrt 3 : ℂ))⁻¹) *
              ((z 0 + zeta3 ^ 2 * z 1 + zeta3 * z 2) *
                (star (z 0) + star (z 1) * zeta3 + star (z 2) * zeta3 ^ 2)) := by ring
      _ = (3 : ℂ)⁻¹ *
            ((z 0 + zeta3 ^ 2 * z 1 + zeta3 * z 2) *
              (star (z 0) + star (z 1) * zeta3 + star (z 2) * zeta3 ^ 2)) := by rw [hsq]
      _ = 1 + (3 : ℂ)⁻¹ *
            (zeta3 * (z 0 * star (z 1) + z 1 * star (z 2) + z 2 * star (z 0)) +
             zeta3 ^ 2 * (star (z 0) * z 1 + star (z 1) * z 2 + star (z 2) * z 0)) := by
            linear_combination
              (3 : ℂ)⁻¹ * (h0 + h1 + h2) +
              (3 : ℂ)⁻¹ * (z 1 * star (z 1) + z 2 * star (z 2) +
                z 1 * star (z 2) * zeta3 + z 2 * star (z 1) * zeta3 ^ 2) * h3 -
              (3 : ℂ)⁻¹ * z 2 * star (z 1) * zeta3 ^ 2 * h3
  · -- k = 2
    have h4 : zeta3 ^ 4 = zeta3 := by calc zeta3 ^ 4 = zeta3 ^ 3 * zeta3 := by ring
                                        _ = zeta3 := by rw [h3, one_mul]
    simp only [Fin.reduceFinMk, Fin.val_two, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
      mul_zero, mul_one, pow_zero, star_one, hs1, hs2, h4, star_add, star_mul,
      star_star, one_mul]
    calc
      ((Real.sqrt 3 : ℂ))⁻¹ * (z 0 + zeta3 * z 1 + zeta3 ^ 2 * z 2) *
          ((star (z 0) + star (z 1) * zeta3 ^ 2 + star (z 2) * zeta3) * ((Real.sqrt 3 : ℂ))⁻¹)
          = (((Real.sqrt 3 : ℂ))⁻¹ * ((Real.sqrt 3 : ℂ))⁻¹) *
              ((z 0 + zeta3 * z 1 + zeta3 ^ 2 * z 2) *
                (star (z 0) + star (z 1) * zeta3 ^ 2 + star (z 2) * zeta3)) := by ring
      _ = (3 : ℂ)⁻¹ *
            ((z 0 + zeta3 * z 1 + zeta3 ^ 2 * z 2) *
              (star (z 0) + star (z 1) * zeta3 ^ 2 + star (z 2) * zeta3)) := by rw [hsq]
      _ = 1 + (3 : ℂ)⁻¹ *
            (zeta3 ^ 2 * (z 0 * star (z 1) + z 1 * star (z 2) + z 2 * star (z 0)) +
             zeta3 * (star (z 0) * z 1 + star (z 1) * z 2 + star (z 2) * z 0)) := by
            linear_combination
              (3 : ℂ)⁻¹ * (h0 + h1 + h2) +
              (3 : ℂ)⁻¹ * (z 1 * star (z 1) + z 2 * star (z 2) +
                z 1 * star (z 2) * zeta3 ^ 2 + z 2 * star (z 1) * zeta3) * h3 -
              (3 : ℂ)⁻¹ * z 1 * star (z 2) * zeta3 ^ 2 * h3

lemma seedChirp_cyclic_sum_zero (t : Fin 2) (j : Fin 3) :
    seedChirp t j 0 * star (seedChirp t j 1) +
    seedChirp t j 1 * star (seedChirp t j 2) +
    seedChirp t j 2 * star (seedChirp t j 0) = 0 := by
  rcases seedChirp_vals with ⟨h00, h01, h02, h10, h11, h12⟩
  have hz0 := seedChirp_zero t j
  have hs1 := star_zeta3
  have hs2 := star_zeta3_sq
  have h3 := zeta3_pow_three
  have hs := zeta3_sum_zero
  fin_cases t <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, seedChirp_zero,
      h00.1, h00.2, h01.1, h01.2, h02.1, h02.2,
      h10.1, h10.2, h11.1, h11.2, h12.1, h12.2, hs1, hs2, star_one, mul_one, one_mul]
  · linear_combination hs + h3
  · linear_combination hs
  · linear_combination hs
  · linear_combination hs + h3
  · linear_combination hs
  · linear_combination hs

lemma seedChirp_fourier_norm (t : Fin 2) (j : Fin 3) (k : Fin 3) :
    ‖dft3Adj (seedChirp t j) k‖ = 1 := by
  apply norm_eq_one_of_mul_star_eq_one
  rw [dft3Adj_mul_star_eq _ (seedChirp_norm t j) k]
  have hS := seedChirp_cyclic_sum_zero t j
  have hSc : star (seedChirp t j 0) * seedChirp t j 1 +
      star (seedChirp t j 1) * seedChirp t j 2 +
      star (seedChirp t j 2) * seedChirp t j 0 = 0 := by
    have := congrArg star hS
    simp only [star_add, star_mul, star_star, star_zero] at this
    linear_combination this
  rw [hS, hSc]
  ring

lemma cyclic3_root_classification {u0 u1 u2 : ℂ}
    (h1 : u0 + u1 + u2 = 0)
    (h2 : u0 * u1 + u1 * u2 + u2 * u0 = 0)
    (h3 : u0 * u1 * u2 = 1) :
    (u0 = 1 ∨ u0 = zeta3 ∨ u0 = zeta3 ^ 2) ∧
    (u1 = 1 ∨ u1 = zeta3 ∨ u1 = zeta3 ^ 2) ∧
    (u2 = 1 ∨ u2 = zeta3 ∨ u2 = zeta3 ^ 2) ∧
    u0 ≠ u1 ∧ u1 ≠ u2 ∧ u0 ≠ u2 := by
  have hpoly : ∀ u : ℂ, (u - u0) * (u - u1) * (u - u2) = u ^ 3 - 1 := fun u => by
    linear_combination -u ^ 2 * h1 + u * h2 - h3
  have hc0 : u0 ^ 3 = 1 := sub_eq_zero.mp (by simpa using (hpoly u0).symm)
  have hc1 : u1 ^ 3 = 1 := sub_eq_zero.mp (by simpa using (hpoly u1).symm)
  have hc2 : u2 ^ 3 = 1 := sub_eq_zero.mp (by simpa using (hpoly u2).symm)
  have h01 : u0 ≠ u1 := by
    intro heq
    have hu2 : u2 = -2 * u0 := by rw [← heq] at h1; linear_combination h1
    have hcontra : (1 : ℂ) = -2 := by
      calc (1 : ℂ) = u0 * u1 * u2 := h3.symm
      _ = u0 * u0 * (-2 * u0) := by rw [← heq, hu2]
      _ = -2 * u0 ^ 3 := by ring
      _ = -2 := by rw [hc0]; ring
    norm_num at hcontra
  have h12 : u1 ≠ u2 := by
    intro heq
    have hu0 : u0 = -2 * u1 := by rw [← heq] at h1; linear_combination h1
    have hcontra : (1 : ℂ) = -2 := by
      calc (1 : ℂ) = u0 * u1 * u2 := h3.symm
      _ = (-2 * u1) * u1 * u1 := by rw [hu0, ← heq]
      _ = -2 * u1 ^ 3 := by ring
      _ = -2 := by rw [hc1]; ring
    norm_num at hcontra
  have h02 : u0 ≠ u2 := by
    intro heq
    have hu1 : u1 = -2 * u0 := by rw [← heq] at h1; linear_combination h1
    have hcontra : (1 : ℂ) = -2 := by
      calc (1 : ℂ) = u0 * u1 * u2 := h3.symm
      _ = u0 * (-2 * u0) * u0 := by rw [hu1, ← heq]
      _ = -2 * u0 ^ 3 := by ring
      _ = -2 := by rw [hc0]; ring
    norm_num at hcontra
  exact ⟨eq_one_or_zeta3_of_cube_eq_one hc0, eq_one_or_zeta3_of_cube_eq_one hc1,
    eq_one_or_zeta3_of_cube_eq_one hc2, h01, h12, h02⟩

/-- Elementary unconditional classification of normalized `p = 3` bi-unimodular vectors:
every `z ∈ 𝕋³` with `z 0 = 1` and `‖(F₃^* z)_k‖ = 1` for `k = 0, 1, 2` equals `seedChirp t j`
for some `(t, j) : Fin 2 × Fin 3`. -/
theorem p3_biunimodular_classification (z : Fin 3 → ℂ)
    (hz0 : z 0 = 1) (hz : ∀ i, ‖z i‖ = 1) (hdft : ∀ k, ‖dft3Adj z k‖ = 1) :
    ∃ (t : Fin 2) (j : Fin 3), z = seedChirp t j := by
  set S : ℂ := z 0 * star (z 1) + z 1 * star (z 2) + z 2 * star (z 0)
  set Sc : ℂ := star (z 0) * z 1 + star (z 1) * z 2 + star (z 2) * z 0
  have h0 : S + Sc = 0 := by
    have hd := mul_star_eq_one_of_norm_eq_one (hdft 0)
    rw [dft3Adj_mul_star_eq z hz 0] at hd
    simp only [Fin.val_zero, pow_zero, star_one, one_mul] at hd
    have hmul : (3 : ℂ)⁻¹ * (S + Sc) = 0 := by linear_combination hd
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have h1 : zeta3 * S + zeta3 ^ 2 * Sc = 0 := by
    have hd := mul_star_eq_one_of_norm_eq_one (hdft 1)
    rw [dft3Adj_mul_star_eq z hz 1] at hd
    simp only [Fin.val_one, pow_one, star_zeta3] at hd
    have hmul : (3 : ℂ)⁻¹ * (zeta3 * S + zeta3 ^ 2 * Sc) = 0 := by linear_combination hd
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hS0 : S = 0 := by
    have hcomb : (zeta3 - zeta3 ^ 2) * S = 0 := by
      linear_combination h1 - zeta3 ^ 2 * h0
    exact (mul_eq_zero.mp hcomb).resolve_left (sub_ne_zero.mpr zeta3_ne_sq)
  have hSc0 : Sc = 0 := by linear_combination h0 - hS0
  let u0 : ℂ := z 1 * star (z 0)
  let u1 : ℂ := z 2 * star (z 1)
  let u2 : ℂ := z 0 * star (z 2)
  have hu_sum : u0 + u1 + u2 = 0 := by
    change z 1 * star (z 0) + z 2 * star (z 1) + z 0 * star (z 2) = 0
    linear_combination hSc0
  have hu_prod : u0 * u1 * u2 = 1 := by
    change (z 1 * star (z 0)) * (z 2 * star (z 1)) * (z 0 * star (z 2)) = 1
    have n0 := mul_star_eq_one_of_norm_eq_one (hz 0)
    have n1 := mul_star_eq_one_of_norm_eq_one (hz 1)
    have n2 := mul_star_eq_one_of_norm_eq_one (hz 2)
    calc
      z 1 * star (z 0) * (z 2 * star (z 1)) * (z 0 * star (z 2))
          = (z 0 * star (z 0)) * (z 1 * star (z 1)) * (z 2 * star (z 2)) := by ring
      _ = 1 := by rw [n0, n1, n2]; ring
  have hu_pair : u0 * u1 + u1 * u2 + u2 * u0 = 0 := by
    change z 1 * star (z 0) * (z 2 * star (z 1)) +
      z 2 * star (z 1) * (z 0 * star (z 2)) +
      z 0 * star (z 2) * (z 1 * star (z 0)) = 0
    have n0 := mul_star_eq_one_of_norm_eq_one (hz 0)
    have n1 := mul_star_eq_one_of_norm_eq_one (hz 1)
    have n2 := mul_star_eq_one_of_norm_eq_one (hz 2)
    have hS0' : z 0 * star (z 1) + z 1 * star (z 2) + z 2 * star (z 0) = 0 := hS0
    linear_combination
      hS0' + z 2 * star (z 0) * n1 + z 0 * star (z 1) * n2 + z 1 * star (z 2) * n0 -
      (z 2 * star (z 0) + z 0 * star (z 1) + z 1 * star (z 2))
  rcases cyclic3_root_classification hu_sum hu_pair hu_prod with
    ⟨c0, c1, c2, hne01, hne12, hne02⟩
  have hz1_eq : z 1 = u0 := by
    change z 1 = z 1 * star (z 0)
    rw [hz0, star_one, mul_one]
  have hz2_eq : z 2 = u0 * u1 := by
    dsimp [u1]
    have n1 := star_mul_eq_one_of_norm_eq_one (hz 1)
    calc z 2 = z 2 * (star (z 1) * z 1) := by rw [n1, mul_one]
    _ = u0 * (z 2 * star (z 1)) := by rw [hz1_eq]; ring
  rcases seedChirp_vals with ⟨v00, v01, v02, v10, v11, v12⟩
  have mkEq : ∀ (t : Fin 2) (j : Fin 3),
      z 1 = seedChirp t j 1 → z 2 = seedChirp t j 2 →
      ∃ (t' : Fin 2) (j' : Fin 3), z = seedChirp t' j' := by
    intro t j e1 e2
    refine ⟨t, j, ?_⟩
    ext i
    fin_cases i
    · exact hz0.trans (seedChirp_zero t j).symm
    · exact e1
    · exact e2
  have h3 := zeta3_pow_three
  rcases c0 with e0 | e0 | e0 <;> rcases c1 with e1 | e1 | e1 <;> rcases c2 with e2 | e2 | e2
  · exact absurd (e0.trans e1.symm) hne01
  · exact absurd (e0.trans e1.symm) hne01
  · exact absurd (e0.trans e1.symm) hne01
  · exact absurd (e0.trans e2.symm) hne02
  · exact absurd (e1.trans e2.symm) hne12
  · exact mkEq 1 1 (by rw [hz1_eq, e0, v11.1]) (by rw [hz2_eq, e0, e1, one_mul, v11.2])
  · exact absurd (e0.trans e2.symm) hne02
  · exact mkEq 0 2 (by rw [hz1_eq, e0, v02.1]) (by rw [hz2_eq, e0, e1, one_mul, v02.2])
  · exact absurd (e1.trans e2.symm) hne12
  · exact absurd (e1.trans e2.symm) hne12
  · exact absurd (e0.trans e2.symm) hne02
  · exact mkEq 0 0 (by rw [hz1_eq, e0, v00.1]) (by rw [hz2_eq, e0, e1, mul_one, v00.2])
  · exact absurd (e0.trans e1.symm) hne01
  · exact absurd (e0.trans e1.symm) hne01
  · exact absurd (e0.trans e1.symm) hne01
  · exact mkEq 1 2 (by rw [hz1_eq, e0, v12.1])
      (by rw [hz2_eq, e0, e1, v12.2]; linear_combination h3)
  · exact absurd (e0.trans e2.symm) hne02
  · exact absurd (e1.trans e2.symm) hne12
  · exact absurd (e1.trans e2.symm) hne12
  · exact mkEq 1 0 (by rw [hz1_eq, e0, v10.1]) (by rw [hz2_eq, e0, e1, mul_one, v10.2])
  · exact absurd (e0.trans e2.symm) hne02
  · exact mkEq 0 1 (by rw [hz1_eq, e0, v01.1])
      (by rw [hz2_eq, e0, e1, v01.2]; linear_combination h3)
  · exact absurd (e1.trans e2.symm) hne12
  · exact absurd (e0.trans e2.symm) hne02
  · exact absurd (e0.trans e1.symm) hne01
  · exact absurd (e0.trans e1.symm) hne01
  · exact absurd (e0.trans e1.symm) hne01

lemma seedChirp_injective : Function.Injective (fun p : Fin 2 × Fin 3 => seedChirp p.1 p.2) := by
  rintro ⟨t₁, j₁⟩ ⟨t₂, j₂⟩ h
  rcases seedChirp_vals with ⟨v00, v01, v02, v10, v11, v12⟩
  have e1 := congrArg (fun f : Fin 3 → ℂ => f 1) h
  have e2 := congrArg (fun f : Fin 3 → ℂ => f 2) h
  fin_cases t₁ <;> fin_cases j₁ <;> fin_cases t₂ <;> fin_cases j₂
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at e1 e2 ⊢
  all_goals first
    | rfl
    | (simp only [v00, v01, v02, v10, v11, v12] at e1 e2;
       first
       | exact absurd e1 zeta3_ne_one
       | exact absurd e1.symm zeta3_ne_one
       | exact absurd e1 zeta3_sq_ne_one
       | exact absurd e1.symm zeta3_sq_ne_one
       | exact absurd e1 zeta3_ne_sq
       | exact absurd e1.symm zeta3_ne_sq
       | exact absurd e2 zeta3_ne_one
       | exact absurd e2.symm zeta3_ne_one
       | exact absurd e2 zeta3_sq_ne_one
       | exact absurd e2.symm zeta3_sq_ne_one
       | exact absurd e2 zeta3_ne_sq
       | exact absurd e2.symm zeta3_ne_sq)

lemma sum_seedChirp_outer (t : Fin 2) :
    ∑ j : Fin 3, Matrix.vecMulVec (seedChirp t j) (star (seedChirp t j)) =
      (3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rcases seedChirp_vals with ⟨v00, v01, v02, v10, v11, v12⟩
  have hs1 := star_zeta3
  have hs2 := star_zeta3_sq
  have h3 := zeta3_pow_three
  have hs := zeta3_sum_zero
  ext a b
  fin_cases t <;> fin_cases a <;> fin_cases b
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Fin.sum_univ_three, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      seedChirp_zero, v00, v01, v02, v10, v11, v12, hs1, hs2, star_one, ↓reduceIte, Fin.reduceEq]
  all_goals first | exact hs | (ring; done) | linear_combination hs | linear_combination h3 |
    linear_combination hs + h3 | linear_combination 2 * h3 |
    linear_combination hs + (zeta3 + 1) * h3 | linear_combination zeta3 * h3 + hs |
    linear_combination (1 + zeta3) * h3 + hs | linear_combination 3 * h3 |
    linear_combination (2 + zeta3) * h3 | linear_combination (1 + 2 * zeta3) * h3 |
    linear_combination (1 + zeta3 + zeta3 ^ 2) * h3 + hs | linear_combination zeta3 ^ 2 * h3 + hs |
    linear_combination (zeta3 + zeta3 ^ 2) * h3 + hs | linear_combination (1 + zeta3 ^ 2) * h3 + hs

/-! ### Section 3: 5-dimensional real seed span and injectivity of `M ↦ M a_j` -/

/-- The real linear span of the six `3 × 3` seed chirp outer products `z z^*`. -/
noncomputable def seedSpan5 : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℂ) :=
  Submodule.span ℝ
    (Set.range fun tj : Fin 2 × Fin 3 =>
      Matrix.vecMulVec (seedChirp tj.1 tj.2) (star (seedChirp tj.1 tj.2)))

lemma mem_seedSpan5_props {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M ∈ seedSpan5) :
    Mᴴ = M ∧
    M 0 0 = M 1 1 ∧
    M 1 1 = M 2 2 ∧
    (M 0 0).im = 0 ∧
    M 0 1 + M 1 2 + M 2 0 = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
  · rintro _ ⟨⟨t, j⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext a b
      simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    · simp only [Matrix.vecMulVec_apply, Pi.star_apply,
        mul_star_eq_one_of_norm_eq_one (seedChirp_norm t j _)]
    · simp only [Matrix.vecMulVec_apply, Pi.star_apply,
        mul_star_eq_one_of_norm_eq_one (seedChirp_norm t j _)]
    · simp [Matrix.vecMulVec_apply, seedChirp_zero]
    · simpa [Matrix.vecMulVec_apply] using seedChirp_cyclic_sum_zero t j
  · simp
  · rintro A B _ _ ⟨hAH, hA01, hA12, hAim, hAc⟩ ⟨hBH, hB01, hB12, hBim, hBc⟩
    refine ⟨by simp [hAH, hBH], ?_, ?_, ?_, ?_⟩
    · simp [hA01, hB01]
    · simp [hA12, hB12]
    · simp [hAim, hBim]
    · simp only [Matrix.add_apply]; linear_combination hAc + hBc
  · rintro r A _ ⟨hAH, hA01, hA12, hAim, hAc⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [real_smul_matrix_eq_complex_smul, Matrix.conjTranspose_smul, hAH,
        Complex.star_def, Complex.conj_ofReal]
    · simp [real_smul_matrix_eq_complex_smul, hA01]
    · simp [real_smul_matrix_eq_complex_smul, hA12]
    · simp [real_smul_matrix_eq_complex_smul, Complex.mul_im, hAim]
    · rw [real_smul_matrix_eq_complex_smul]
      simp only [Matrix.smul_apply, smul_eq_mul]
      linear_combination (r : ℂ) * hAc

/-- Five of the six seed chirp outer products (omitting `(1, 2)`) form an `ℝ`-basis of `seedSpan5`. -/
def seedIdx5 : Fin 5 → Fin 2 × Fin 3
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (0, 2)
  | ⟨3, _⟩ => (1, 0)
  | ⟨4, _⟩ => (1, 1)

lemma seedSpan5_five_linearIndependent :
    LinearIndependent ℝ (fun k : Fin 5 =>
      Matrix.vecMulVec (seedChirp (seedIdx5 k).1 (seedIdx5 k).2)
        (star (seedChirp (seedIdx5 k).1 (seedIdx5 k).2))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rcases seedChirp_vals with ⟨v00, v01, v02, v10, v11, _⟩
  have hs1 := star_zeta3
  have hs2 := star_zeta3_sq
  have h3 := zeta3_pow_three
  have hre := zeta3_re
  have him := zeta3_im
  have hre2 : (zeta3 ^ 2).re = -(1 / 2 : ℝ) := by
    have := congrArg Complex.re zeta3_sum_zero
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re, hre] at this
    linarith
  have him2 : (zeta3 ^ 2).im = -(Real.sqrt 3 / 2) := by
    have := congrArg Complex.im zeta3_sum_zero
    simp only [Complex.add_im, Complex.one_im, Complex.zero_im, him] at this
    linarith
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  -- Evaluate entries (0,0), (0,1), (0,2), (1,2)
  have e00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 0 0).re) hc
  have e01r := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 0 1).re) hc
  have e01i := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 0 1).im) hc
  have e02r := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 0 2).re) hc
  have e02i := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 0 2).im) hc
  have e12i := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 1 2).im) hc
  simp only [Fin.sum_univ_five, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, seedIdx5, seedChirp_zero, v00, v01, v02, v10, v11, hs1, hs2, star_one,
    mul_one, one_mul, Complex.real_smul, Complex.re_sum, Complex.im_sum, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, Matrix.zero_apply, Complex.zero_re, Complex.zero_im,
    hre, him, hre2, him2, zero_mul, sub_zero, add_zero, mul_zero] at e00 e01r e01i e02r e02i e12i
  -- For (1,2) entry we also simplify ζ₃ * ζ₃² = 1 and ζ₃² * ζ₃ = 1
  have h12_00 : zeta3 * zeta3 ^ 2 = 1 := by linear_combination h3
  have h12_10 : zeta3 ^ 2 * zeta3 = 1 := by linear_combination h3
  have e12r := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 1 2).re) hc
  simp only [Fin.sum_univ_five, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, seedIdx5, v00, v01, v02, v10, v11, hs1, hs2, star_one, mul_one, one_mul,
    h12_00, h12_10, Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, Matrix.zero_apply, Complex.zero_re,
    hre, hre2, zero_mul, sub_zero] at e12r
  -- Solve the 5×5 real linear system for c 0, c 1, c 2, c 3, c 4!
  have h01_im : -c 0 + c 1 + c 3 = 0 := by
    have : (-c 0 + c 1 + c 3) * (Real.sqrt 3 / 2) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right (by positivity)
  have h02_im : -c 0 + c 2 + c 3 - c 4 = 0 := by
    have : (-c 0 + c 2 + c 3 - c 4) * (Real.sqrt 3 / 2) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right (by positivity)
  -- Check: e00: c0 + c1 + c2 + c3 + c4 = 0
  --        e01r: -c0/2 - c1/2 + c2 - c3/2 + c4 = 0  => 3*(c2 + c4) = 0 => c2 + c4 = 0
  --        e02r: -c0/2 + c1 - c2/2 - c3/2 - c4/2 = 0 => 3*c1 = 0 => c1 = 0!
  --        e12r: c0 - c1/2 - c2/2 + c3 - c4/2 = 0 => 3*(c0 + c3) = 0 => c0 + c3 = 0!
  have hc1 : c 1 = 0 := by linarith
  have hc03 : c 0 + c 3 = 0 := by linarith
  have hc0 : c 0 = 0 := by linarith
  have hc3 : c 3 = 0 := by linarith
  have hc24 : c 2 + c 4 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  have hc4 : c 4 = 0 := by linarith
  intro i
  fin_cases i <;> assumption

lemma finrank_seedSpan5 : Module.finrank ℝ seedSpan5 = 5 := by
  let g : Fin 5 → Matrix (Fin 3) (Fin 3) ℂ := fun k =>
    Matrix.vecMulVec (seedChirp (seedIdx5 k).1 (seedIdx5 k).2)
      (star (seedChirp (seedIdx5 k).1 (seedIdx5 k).2))
  have hspan_eq : Submodule.span ℝ (Set.range g) = seedSpan5 := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨seedIdx5 k, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨t, j⟩, rfl⟩
      fin_cases t <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact Submodule.subset_span ⟨⟨0, by decide⟩, rfl⟩
      · exact Submodule.subset_span ⟨⟨1, by decide⟩, rfl⟩
      · exact Submodule.subset_span ⟨⟨2, by decide⟩, rfl⟩
      · exact Submodule.subset_span ⟨⟨3, by decide⟩, rfl⟩
      · exact Submodule.subset_span ⟨⟨4, by decide⟩, rfl⟩
      · -- (1, 2) = (0,0) + (0,1) + (0,2) - (1,0) - (1,1)
        have hsum0 := sum_seedChirp_outer 0
        have hsum1 := sum_seedChirp_outer 1
        have heq : Matrix.vecMulVec (seedChirp 1 2) (star (seedChirp 1 2)) =
            g 0 + g 1 + g 2 - g 3 - g 4 := by
          have h := hsum0.trans hsum1.symm
          simp only [Fin.sum_univ_three] at h
          dsimp [g, seedIdx5]
          ext a b
          have hab := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M a b) h
          simp only [Matrix.add_apply, Matrix.sub_apply] at hab ⊢
          linear_combination -hab
        change Matrix.vecMulVec (seedChirp 1 2) (star (seedChirp 1 2)) ∈ Submodule.span ℝ (Set.range g)
        rw [heq]
        refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩))
          (Submodule.subset_span ⟨2, rfl⟩)) (Submodule.subset_span ⟨3, rfl⟩))
          (Submodule.subset_span ⟨4, rfl⟩)
  rw [← hspan_eq, finrank_span_eq_card seedSpan5_five_linearIndependent, Fintype.card_fin]

/-- Key cross-column injectivity lemma: for any `0 < t < 1` and `a = (1, t, 0)^T`,
the linear map `M ↦ M a` is injective on the 5-dimensional real seed span `seedSpan5`. -/
lemma seedSpan5_mulVec_a_injective {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M ∈ seedSpan5)
    (hMa : M.mulVec ![1, (t : ℂ), 0] = 0) : M = 0 := by
  rcases mem_seedSpan5_props hM with ⟨hH, h01, h12, h00im, hcyc⟩
  have hstar : ∀ i j : Fin 3, star (M i j) = M j i := fun i j => by
    have := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => A j i) hH
    simpa [Matrix.conjTranspose_apply] using this
  have e0 : M 0 0 + (t : ℂ) * M 0 1 = 0 := by
    have := congrArg (fun v : Fin 3 → ℂ => v 0) hMa
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    linear_combination this
  have e1 : star (M 0 1) + (t : ℂ) * M 0 0 = 0 := by
    have := congrArg (fun v : Fin 3 → ℂ => v 1) hMa
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    rw [← h01, ← hstar 0 1] at this
    linear_combination this
  have e2 : M 2 0 + (t : ℂ) * star (M 1 2) = 0 := by
    have := congrArg (fun v : Fin 3 → ℂ => v 2) hMa
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    rw [← hstar 1 2] at this
    linear_combination this
  -- From e0 and e1: M 0 0 = 0 and M 0 1 = 0
  have h00_real : star (M 0 0) = M 0 0 := hstar 0 0
  have he0_star : M 0 0 + (t : ℂ) * star (M 0 1) = 0 := by
    have := congrArg star e0
    simp only [star_add, star_mul, star_zero, Complex.star_def, Complex.conj_ofReal] at this
    change star (M 0 0) + star (M 0 1) * (t : ℂ) = 0 at this
    rw [h00_real] at this
    linear_combination this
  have hdiff : ((1 : ℂ) - (t : ℂ) ^ 2) * M 0 0 = 0 := by
    linear_combination he0_star - (t : ℂ) * e1
  have ht2_ne : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    intro hz
    have hR := congrArg Complex.re hz
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re, sq, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hR
    nlinarith
  have hM00 : M 0 0 = 0 := (mul_eq_zero.mp hdiff).resolve_left ht2_ne
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
  have hM01 : M 0 1 = 0 := by
    rw [hM00, zero_add] at e0
    exact (mul_eq_zero.mp e0).resolve_left htC
  have hM12_eq : M 1 2 = -M 2 0 := by linear_combination hcyc - hM01
  have hM20_eq : M 2 0 = (t : ℂ) * star (M 2 0) := by
    rw [hM12_eq, star_neg] at e2
    linear_combination e2
  have hM20_norm : ‖M 2 0‖ = 0 := by
    have hn := congrArg norm hM20_eq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0), norm_star] at hn
    nlinarith [norm_nonneg (M 2 0)]
  have hM20 : M 2 0 = 0 := norm_eq_zero.mp hM20_norm
  have hM12 : M 1 2 = 0 := by rw [hM12_eq, hM20, neg_zero]
  have hM11 : M 1 1 = 0 := by rw [← h01, hM00]
  have hM22 : M 2 2 = 0 := by rw [← h12, hM11]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.zero_apply]
  · exact hM00
  · exact hM01
  · rw [← hstar 2 0, hM20, star_zero]
  · rw [← hstar 0 1, hM01, star_zero]
  · exact hM11
  · exact hM12
  · exact hM20
  · rw [← hstar 1 2, hM12, star_zero]
  · exact hM22

end SchurMixedUnitaryRankAllRanks
