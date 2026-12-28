/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import SchurMixedUnitaryRankAllRanks.SeedP3

/-!
# Lifted `p = 3` Frame: Exact Phase Classification, Span Dimension `(r - 1)² + 1`, and Matrix Ranks

Proves unconditionally for every integer `r ≥ 3` (zero external hypotheses):
1. `lifted_atoms_unimodular_and_exhaustive` (Theorem 2): all `6 · 2^(r - 3)` lifted phase rays
   are unimodular, distinct, and exhaust `𝕋^{2r} ∩ range (liftedFrame r)ᴴ`.
2. `lifted_span_finrank_eq` (Theorem 3): exact real span dimension `(r - 1)² + 1` of the
   `6 · 2^(r - 3)` lifted rank-1 correlation atoms via a 3-layer block filtration and
   a codimension bound of at least `2r - 2` from the column outer products.
3. `liftedChannelMatrix_ranks` (Theorem 4): every strictly positive probability mixture
   `B = liftedChannelMatrix r w` is a correlation matrix with `B.rank = r` and
   `(hadamard B (B.map star)).rank = 2 * r - 1`.
4. `toroidal_atom_in_range_liftedFrame`: every toroidal summand of `(liftedFrame r)ᴴ * Y * liftedFrame r`
   lies in `range (liftedFrame r)ᴴ`.
-/

@[expose] public section

namespace SchurMixedUnitaryRankAllRanks

open scoped BigOperators Matrix
open Finset

/-! ### Section 1: Lifting parameters, shifts, offsets, and unit-circle intersections -/

lemma liftParam_pos (r : ℕ) (hr : 3 ≤ r) (k : Fin (r - 3)) : 0 < liftParam r k := by
  unfold liftParam
  have hden : (0 : ℝ) < ((r - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum : (0 : ℝ) < ((k.val + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos hnum hden

lemma liftParam_lt_one (r : ℕ) (hr : 3 ≤ r) (k : Fin (r - 3)) : liftParam r k < 1 := by
  unfold liftParam
  have hden : (0 : ℝ) < ((r - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_lt_one hden]
  exact_mod_cast (show k.val + 1 < r - 2 by omega)

lemma liftParam_lt_of_lt {r : ℕ} (hr : 3 ≤ r) {j k : Fin (r - 3)} (hjk : j < k) :
    liftParam r j < liftParam r k := by
  unfold liftParam
  have hden : (0 : ℝ) < ((r - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_lt_div_of_pos_right (by exact_mod_cast (show j.val + 1 < k.val + 1 by omega)) hden

lemma liftShift_norm_bounds (r : ℕ) (hr : 3 ≤ r) (t : Fin 2) (j : Fin 3) (k : Fin (r - 3)) :
    1 - liftParam r k ≤ ‖liftShift r t j k‖ ∧ ‖liftShift r t j k‖ ≤ 1 + liftParam r k := by
  have ht0 := liftParam_pos r hr k
  have hz1 : ‖seedChirp t j 1‖ = 1 := seedChirp_norm t j 1
  have hterm : ‖(liftParam r k : ℂ) * seedChirp t j 1‖ = liftParam r k := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0), hz1, mul_one]
  unfold liftShift
  constructor
  · have hsub := norm_sub_norm_le (1 : ℂ) (-((liftParam r k : ℂ) * seedChirp t j 1))
    rw [sub_neg_eq_add, norm_one, norm_neg, hterm] at hsub
    exact hsub
  · calc
      ‖(1 : ℂ) + (liftParam r k : ℂ) * seedChirp t j 1‖
          ≤ ‖(1 : ℂ)‖ + ‖(liftParam r k : ℂ) * seedChirp t j 1‖ := norm_add_le _ _
      _ = 1 + liftParam r k := by rw [norm_one, hterm]

lemma liftShift_normSq_pos (r : ℕ) (hr : 3 ≤ r) (t : Fin 2) (j : Fin 3) (k : Fin (r - 3)) :
    0 < Complex.normSq (liftShift r t j k) := by
  have hb := (liftShift_norm_bounds r hr t j k).1
  have ht1 := liftParam_lt_one r hr k
  have hpos : 0 < ‖liftShift r t j k‖ := by linarith
  rw [Complex.normSq_eq_norm_sq]
  positivity

lemma liftShift_normSq_lt_four (r : ℕ) (hr : 3 ≤ r) (t : Fin 2) (j : Fin 3) (k : Fin (r - 3)) :
    Complex.normSq (liftShift r t j k) < 4 := by
  have hb := (liftShift_norm_bounds r hr t j k).2
  have ht1 := liftParam_lt_one r hr k
  have hlt2 : ‖liftShift r t j k‖ < 2 := by linarith
  have hnn : 0 ≤ ‖liftShift r t j k‖ := norm_nonneg _
  rw [Complex.normSq_eq_norm_sq]
  nlinarith

lemma liftShift_ne_zero (r : ℕ) (hr : 3 ≤ r) (t : Fin 2) (j : Fin 3) (k : Fin (r - 3)) :
    liftShift r t j k ≠ 0 := by
  intro h
  have hp := liftShift_normSq_pos r hr t j k
  rw [h, map_zero] at hp
  exact lt_irrefl 0 hp

/-- Real positive radical `s_k(t, j) = √(|L_k|⁻² - 1/4)`. -/
noncomputable def liftRad (r : ℕ) (t : Fin 2) (j : Fin 3) (k : Fin (r - 3)) : ℝ :=
  Real.sqrt ((Complex.normSq (liftShift r t j k))⁻¹ - 1 / 4)

lemma liftRad_sq_inner_pos {L : ℂ} (hpos : 0 < Complex.normSq L) (hlt : Complex.normSq L < 4) :
    0 < (Complex.normSq L)⁻¹ - 1 / 4 := by
  have h1 : (1 / 4 : ℝ) < (Complex.normSq L)⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by norm_num) hpos]
    exact hlt
  linarith

lemma liftRad_pos (r : ℕ) (hr : 3 ≤ r) (t : Fin 2) (j : Fin 3) (k : Fin (r - 3)) :
    0 < liftRad r t j k :=
  Real.sqrt_pos.mpr (liftRad_sq_inner_pos (liftShift_normSq_pos r hr t j k)
    (liftShift_normSq_lt_four r hr t j k))

lemma liftOffset_ne_zero (r : ℕ) (hr : 3 ≤ r) (t : Fin 2) (j : Fin 3) (k : Fin (r - 3)) :
    liftOffset r t j k ≠ 0 := by
  unfold liftOffset
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (liftShift_ne_zero r hr t j k))
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (liftRad_pos r hr t j k)))

lemma unit_circle_sol_norm {L : ℂ} (hpos : 0 < Complex.normSq L) (hlt : Complex.normSq L < 4)
    (b : Bool) :
    let rad : ℝ := Real.sqrt ((Complex.normSq L)⁻¹ - 1 / 4)
    let y : ℂ := -(L / 2) + (if b then (1 : ℂ) else -1) * (Complex.I * L * (rad : ℂ))
    ‖y‖ = 1 ∧ ‖y + L‖ = 1 := by
  intro rad y
  have hinner : 0 ≤ (Complex.normSq L)⁻¹ - 1 / 4 := le_of_lt (liftRad_sq_inner_pos hpos hlt)
  have hrad_sq : rad ^ 2 = (Complex.normSq L)⁻¹ - 1 / 4 := Real.sq_sqrt hinner
  let sR : ℝ := if b then 1 else -1
  have hsR_sq : sR ^ 2 = 1 := by cases b <;> norm_num [sR]
  have hsC : (if b then (1 : ℂ) else -1) = (sR : ℂ) := by cases b <;> simp [sR]
  have hy_fac : y = L * ((-1 / 2 : ℝ) + (sR * rad : ℝ) * Complex.I) := by
    dsimp [y]
    rw [hsC]
    push_cast
    ring
  have hyL_fac : y + L = L * ((1 / 2 : ℝ) + (sR * rad : ℝ) * Complex.I) := by
    rw [hy_fac]
    push_cast
    ring
  constructor
  · rw [norm_eq_one_iff_normSq_eq_one, hy_fac, map_mul]
    have hns : Complex.normSq (((-1 / 2 : ℝ) : ℂ) + ((sR * rad : ℝ) : ℂ) * Complex.I) =
        (Complex.normSq L)⁻¹ := by
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, zero_add,
        Complex.mul_im]
      calc
        (-1 / 2 : ℝ) * (-1 / 2) + sR * rad * (sR * rad)
            = 1 / 4 + sR ^ 2 * rad ^ 2 := by ring
        _ = 1 / 4 + 1 * ((Complex.normSq L)⁻¹ - 1 / 4) := by rw [hsR_sq, hrad_sq]
        _ = (Complex.normSq L)⁻¹ := by ring
    rw [hns, mul_inv_cancel₀ (ne_of_gt hpos)]
  · rw [norm_eq_one_iff_normSq_eq_one, hyL_fac, map_mul]
    have hns : Complex.normSq (((1 / 2 : ℝ) : ℂ) + ((sR * rad : ℝ) : ℂ) * Complex.I) =
        (Complex.normSq L)⁻¹ := by
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, zero_add,
        Complex.mul_im]
      calc
        (1 / 2 : ℝ) * (1 / 2) + sR * rad * (sR * rad)
            = 1 / 4 + sR ^ 2 * rad ^ 2 := by ring
        _ = 1 / 4 + 1 * ((Complex.normSq L)⁻¹ - 1 / 4) := by rw [hsR_sq, hrad_sq]
        _ = (Complex.normSq L)⁻¹ := by ring
    rw [hns, mul_inv_cancel₀ (ne_of_gt hpos)]

/-- Exact 2-point intersection of the unit circles `|y| = 1` and `|y + L| = 1` for `0 < |L| < 2`. -/
lemma unit_circle_intersection_eq {L y : ℂ}
    (hpos : 0 < Complex.normSq L) (hlt : Complex.normSq L < 4)
    (hy1 : ‖y‖ = 1) (hy2 : ‖y + L‖ = 1) :
    ∃ b : Bool,
      y = -(L / 2) + (if b then (1 : ℂ) else -1) *
        (Complex.I * L * (Real.sqrt ((Complex.normSq L)⁻¹ - 1 / 4) : ℂ)) := by
  have hLne : L ≠ 0 := by intro h; rw [h, map_zero] at hpos; exact lt_irrefl 0 hpos
  let u : ℂ := y / L
  have hu_mul : L * u = y := mul_div_cancel₀ y hLne
  have hu1 : Complex.normSq u = (Complex.normSq L)⁻¹ := by
    rw [show u = y / L from rfl, map_div₀, (norm_eq_one_iff_normSq_eq_one y).mp hy1, one_div]
  have hu2 : Complex.normSq (u + 1) = (Complex.normSq L)⁻¹ := by
    have hrew : u + 1 = (y + L) / L := by dsimp [u]; field_simp [hLne]
    rw [hrew, map_div₀, (norm_eq_one_iff_normSq_eq_one _).mp hy2, one_div]
  have hre : u.re = -(1 / 2 : ℝ) := by
    have hdiff := hu2.trans hu1.symm
    rw [Complex.normSq_apply, Complex.normSq_apply] at hdiff
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at hdiff
    linarith
  let rad : ℝ := Real.sqrt ((Complex.normSq L)⁻¹ - 1 / 4)
  have him_sq : u.im ^ 2 = rad ^ 2 := by
    have hns := hu1
    rw [Complex.normSq_apply, hre] at hns
    rw [Real.sq_sqrt (le_of_lt (liftRad_sq_inner_pos hpos hlt))]
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him_pos | him_neg
  · refine ⟨true, ?_⟩
    have hu_eq : u = ((-1 / 2 : ℝ) : ℂ) + (rad : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [hre]; ring
      · simp [him_pos]
    calc
      y = L * u := hu_mul.symm
      _ = L * (((-1 / 2 : ℝ) : ℂ) + (rad : ℂ) * Complex.I) := by rw [hu_eq]
      _ = -(L / 2) + (if true then (1 : ℂ) else -1) * (Complex.I * L * (rad : ℂ)) := by
            simp only [↓reduceIte, one_mul]; push_cast; ring
  · refine ⟨false, ?_⟩
    have hu_eq : u = ((-1 / 2 : ℝ) : ℂ) + ((-rad : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [hre]; ring
      · simp [him_neg]
    calc
      y = L * u := hu_mul.symm
      _ = L * (((-1 / 2 : ℝ) : ℂ) + ((-rad : ℝ) : ℂ) * Complex.I) := by rw [hu_eq]
      _ = -(L / 2) + (if false then (1 : ℂ) else -1) * (Complex.I * L * (rad : ℂ)) := by
            simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring

/-! ### Section 2: Action of `(liftedFrame r)ᴴ` and Theorem 2 -/

private def finSplitEquiv (r : ℕ) : Fin r ⊕ Fin r ≃ Fin (2 * r) where
  toFun := Sum.elim (fun z => ⟨z.val, by omega⟩) (fun k => ⟨r + k.val, by omega⟩)
  invFun := fun m =>
    if h : m.val < r then Sum.inl ⟨m.val, h⟩
    else Sum.inr ⟨m.val - r, by omega⟩
  left_inv := fun s => by
    cases s with
    | inl z => simp [z.isLt]
    | inr k =>
      have hnot : ¬ r + k.val < r := by omega
      simp [hnot]
  right_inv := fun m => by
    by_cases h : m.val < r
    · simp [h]
    · ext; simp [h]; omega

lemma liftedFrame_topLeft (r : ℕ) (i j : Fin r) :
    liftedFrame r i ⟨j.val, by omega⟩ = if i = j then 1 else 0 := by
  simp only [liftedFrame, Matrix.of_apply, j.isLt, ↓reduceIte]
  by_cases h : i = j
  · subst h; simp
  · have hv : i.val ≠ j.val := fun heq => h (Fin.ext heq)
    simp [h, hv]

lemma liftedFrame_mulVec_lt_r (r : ℕ) (v : Fin r → ℂ) (μ : Fin (2 * r)) (hμ : μ.val < r) :
    (liftedFrame r)ᴴ.mulVec v μ = v ⟨μ.val, hμ⟩ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single ⟨μ.val, hμ⟩]
  · simp [liftedFrame, hμ]
  · intro i _ hi
    have hne : i.val ≠ μ.val := fun h => hi (Fin.ext h)
    simp [liftedFrame, hμ, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma liftedFrame_mulVec_fourier (r : ℕ) (hr : 3 ≤ r) (v : Fin r → ℂ)
    (k : Fin 3) :
    (liftedFrame r)ᴴ.mulVec v ⟨r + k.val, by omega⟩ =
      dft3Adj (fun i : Fin 3 => v ⟨i.val, by omega⟩) k := by
  have hnot : ¬ r + k.val < r := by omega
  have hlt : r + k.val < r + 3 := by omega
  have hsub : r + k.val - r = k.val := by omega
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, liftedFrame, Matrix.of_apply,
    hnot, hlt, ↓reduceIte, hsub, dft3Adj]
  rw [Finset.mul_sum]
  -- Split sum over Fin r into i < 3 and i ≥ 3
  let emb : Fin 3 ↪ Fin r :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)⟩
  have hsupp : ∀ i : Fin r, i ∉ Finset.univ.map emb →
      star (if i.val < 3 then ((Real.sqrt 3 : ℂ))⁻¹ * zeta3 ^ (k.val * i.val) else 0) * v i = 0 := by
    intro i hi
    have hge : ¬ i.val < 3 := by
      intro hlt3
      apply hi
      exact Finset.mem_map.mpr ⟨⟨i.val, hlt3⟩, Finset.mem_univ _, by ext; rfl⟩
    simp [hge]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) (fun i _ hi => hsupp i hi),
    Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  change star (if i.val < 3 then ((Real.sqrt 3 : ℂ))⁻¹ * zeta3 ^ (k.val * i.val) else 0) *
      v ⟨i.val, by omega⟩ =
    ((Real.sqrt 3 : ℂ))⁻¹ * (star (zeta3 ^ (k.val * i.val)) * v ⟨i.val, by omega⟩)
  simp only [i.isLt, ↓reduceIte, star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.star_def]
  ring

lemma liftedFrame_mulVec_lift (r : ℕ) (hr : 3 ≤ r) (v : Fin r → ℂ)
    (k : Fin (r - 3)) :
    (liftedFrame r)ᴴ.mulVec v ⟨r + 3 + k.val, by omega⟩ =
      v ⟨0, by omega⟩ + (liftParam r k : ℂ) * v ⟨1, by omega⟩ + v ⟨3 + k.val, by omega⟩ := by
  have hnot1 : ¬ r + 3 + k.val < r := by omega
  have hnot2 : ¬ r + 3 + k.val < r + 3 := by omega
  have hsub : r + 3 + k.val - (r + 3) = k.val := by omega
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, liftedFrame, Matrix.of_apply,
    hnot1, hnot2, ↓reduceIte, hsub]
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  let ik : Fin r := ⟨3 + k.val, by omega⟩
  have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hne0k : i0 ≠ ik := by intro h; have := congrArg Fin.val h; dsimp [i0, ik] at this; omega
  have hne1k : i1 ≠ ik := by intro h; have := congrArg Fin.val h; dsimp [i1, ik] at this; omega
  let S3 : Finset (Fin r) := {i0, i1, ik}
  rw [← Finset.sum_subset (Finset.subset_univ S3)]
  · rw [Finset.sum_insert (by simp [hne01, hne0k]),
      Finset.sum_insert (by simp [hne1k]), Finset.sum_singleton]
    have h0 : star (if i0.val = 0 then (1 : ℂ) else if i0.val = 1 then
        if h : k.val < r - 3 then (liftParam r ⟨k.val, h⟩ : ℂ) else 0
        else if i0.val = 3 + k.val then 1 else 0) * v i0 = v i0 := by simp [i0]
    have h1 : star (if i1.val = 0 then (1 : ℂ) else if i1.val = 1 then
        if h : k.val < r - 3 then (liftParam r ⟨k.val, h⟩ : ℂ) else 0
        else if i1.val = 3 + k.val then 1 else 0) * v i1 = (liftParam r k : ℂ) * v i1 := by
      simp [i1, k.isLt]
    have hk : star (if ik.val = 0 then (1 : ℂ) else if ik.val = 1 then
        if h : k.val < r - 3 then (liftParam r ⟨k.val, h⟩ : ℂ) else 0
        else if ik.val = 3 + k.val then 1 else 0) * v ik = v ik := by
      have hne1 : 3 + k.val ≠ 1 := by omega
      simp [ik, hne1]
    rw [h0, h1, hk]
    ring
  · intro i _ hi
    have h0 : i.val ≠ 0 := fun h => hi (by simp [S3, Fin.ext (show i.val = i0.val from h)])
    have h1 : i.val ≠ 1 := fun h => hi (by simp [S3, Fin.ext (show i.val = i1.val from h)])
    have hk : i.val ≠ 3 + k.val := fun h => hi (by simp [S3, Fin.ext (show i.val = ik.val from h)])
    simp [h0, h1, hk]

lemma liftedPreimage_lt_three (r : ℕ) (s : Fin 2 × Fin 3 × (Fin (r - 3) → Bool))
    (i : Fin r) (hi : i.val < 3) :
    liftedPreimage r s i = seedChirp s.1 s.2.1 ⟨i.val, hi⟩ := by
  simp [liftedPreimage, hi]

lemma liftedPreimage_ge_three (r : ℕ) (hr : 3 ≤ r)
    (s : Fin 2 × Fin 3 × (Fin (r - 3) → Bool)) (k : Fin (r - 3)) :
    liftedPreimage r s ⟨3 + k.val, by omega⟩ =
      -(liftShift r s.1 s.2.1 k / 2) +
        (if s.2.2 k then (1 : ℂ) else -1) * liftOffset r s.1 s.2.1 k := by
  have hnot : ¬ 3 + k.val < 3 := by omega
  have hk : 3 + k.val - 3 < r - 3 := by omega
  have hfin : (⟨3 + k.val - 3, hk⟩ : Fin (r - 3)) = k := by
    ext; change 3 + k.val - 3 = k.val; omega
  unfold liftedPreimage
  simp only [hnot, ↓reduceDIte, hk, hfin]

lemma liftedPreimage_zero (r : ℕ) (hr : 3 ≤ r) (s : Fin 2 × Fin 3 × (Fin (r - 3) → Bool)) :
    liftedPreimage r s ⟨0, by omega⟩ = 1 := by
  rw [liftedPreimage_lt_three r s ⟨0, by omega⟩ (by show 0 < 3; decide)]
  exact seedChirp_zero s.1 s.2.1

lemma liftedAtomVec_unimodular (r : ℕ) (hr : 3 ≤ r)
    (s : Fin 2 × Fin 3 × (Fin (r - 3) → Bool)) (μ : Fin (2 * r)) :
    ‖liftedAtomVec r s μ‖ = 1 := by
  unfold liftedAtomVec
  by_cases h1 : μ.val < r
  · rw [liftedFrame_mulVec_lt_r r _ μ h1]
    by_cases h3 : μ.val < 3
    · rw [liftedPreimage_lt_three r s ⟨μ.val, h1⟩ h3]
      exact seedChirp_norm s.1 s.2.1 ⟨μ.val, h3⟩
    · let k : Fin (r - 3) := ⟨μ.val - 3, by omega⟩
      have hidx : (⟨μ.val, h1⟩ : Fin r) = ⟨3 + k.val, by omega⟩ := by ext; dsimp [k]; omega
      rw [hidx, liftedPreimage_ge_three r hr s k]
      exact (unit_circle_sol_norm (liftShift_normSq_pos r hr s.1 s.2.1 k)
        (liftShift_normSq_lt_four r hr s.1 s.2.1 k) (s.2.2 k)).1
  · by_cases h2 : μ.val < r + 3
    · let k : Fin 3 := ⟨μ.val - r, by omega⟩
      have hidx : μ = ⟨r + k.val, by omega⟩ := by ext; dsimp [k]; omega
      rw [hidx, liftedFrame_mulVec_fourier r hr _ k]
      have hfun : (fun i : Fin 3 => liftedPreimage r s ⟨i.val, by omega⟩) = seedChirp s.1 s.2.1 := by
        ext i; exact liftedPreimage_lt_three r s ⟨i.val, by omega⟩ i.isLt
      rw [hfun]
      exact seedChirp_fourier_norm s.1 s.2.1 k
    · let k : Fin (r - 3) := ⟨μ.val - (r + 3), by omega⟩
      have hidx : μ = ⟨r + 3 + k.val, by omega⟩ := by ext; dsimp [k]; omega
      rw [hidx, liftedFrame_mulVec_lift r hr _ k]
      rw [liftedPreimage_zero r hr s, liftedPreimage_lt_three r s ⟨1, by omega⟩ (by show 1 < 3; decide),
        liftedPreimage_ge_three r hr s k]
      have h1fin : (⟨(⟨1, by omega⟩ : Fin r).val, by show 1 < 3; decide⟩ : Fin 3) = 1 := rfl
      rw [h1fin]
      have hrew : (1 : ℂ) + (liftParam r k : ℂ) * seedChirp s.1 s.2.1 1 +
          (-(liftShift r s.1 s.2.1 k / 2) +
            (if s.2.2 k then (1 : ℂ) else -1) * liftOffset r s.1 s.2.1 k) =
          (-(liftShift r s.1 s.2.1 k / 2) +
            (if s.2.2 k then (1 : ℂ) else -1) * liftOffset r s.1 s.2.1 k) +
          liftShift r s.1 s.2.1 k := by
        unfold liftShift; ring
      rw [hrew]
      exact (unit_circle_sol_norm (liftShift_normSq_pos r hr s.1 s.2.1 k)
        (liftShift_normSq_lt_four r hr s.1 s.2.1 k) (s.2.2 k)).2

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
  refine ⟨liftedAtomVec_unimodular r hr, ?_, ?_⟩
  · -- Injectivity of s ↦ liftedAtomMat r s
    intro s₁ s₂ hEq
    have h0 : ∀ s, liftedAtomVec r s ⟨0, by omega⟩ = 1 := fun s => by
      unfold liftedAtomVec
      rw [liftedFrame_mulVec_lt_r r _ ⟨0, by omega⟩ (by show 0 < r; omega)]
      exact liftedPreimage_zero r hr s
    have hv : liftedPreimage r s₁ = liftedPreimage r s₂ := by
      ext i
      have hentry := congrArg (fun M : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ =>
        M ⟨i.val, by omega⟩ ⟨0, by omega⟩) hEq
      simp only [liftedAtomMat, Matrix.vecMulVec_apply, Pi.star_apply, h0, star_one, mul_one] at hentry
      unfold liftedAtomVec at hentry
      rwa [liftedFrame_mulVec_lt_r r _ ⟨i.val, by omega⟩ i.isLt,
        liftedFrame_mulVec_lt_r r _ ⟨i.val, by omega⟩ i.isLt] at hentry
    have hseed : seedChirp s₁.1 s₁.2.1 = seedChirp s₂.1 s₂.2.1 := by
      ext i
      have hi := congrArg (fun f : Fin r → ℂ => f ⟨i.val, by omega⟩) hv
      rwa [liftedPreimage_lt_three r s₁ ⟨i.val, by omega⟩ i.isLt,
        liftedPreimage_lt_three r s₂ ⟨i.val, by omega⟩ i.isLt] at hi
    have hpair : (s₁.1, s₁.2.1) = (s₂.1, s₂.2.1) := seedChirp_injective hseed
    rcases s₁ with ⟨t₁, j₁, ε₁⟩
    rcases s₂ with ⟨t₂, j₂, ε₂⟩
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    congr 1; congr 1
    ext k
    have hk := congrArg (fun f : Fin r → ℂ => f ⟨3 + k.val, by omega⟩) hv
    rw [liftedPreimage_ge_three r hr _ k, liftedPreimage_ge_three r hr _ k] at hk
    have hmul : ((if ε₁ k then (1 : ℂ) else -1) - (if ε₂ k then (1 : ℂ) else -1)) *
        liftOffset r t₁ j₁ k = 0 := by linear_combination hk
    have hsgn := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (liftOffset_ne_zero r hr t₁ j₁ k))
    cases h1 : ε₁ k <;> cases h2 : ε₂ k <;> simp [h1, h2] at hsgn ⊢
    · norm_num at hsgn
    · norm_num at hsgn
  · -- Exhaustiveness
    intro x v hx_unim hx_eq
    have hv0_norm : ‖v ⟨0, by omega⟩‖ = 1 := by
      have h := hx_unim ⟨0, by omega⟩
      rw [hx_eq, liftedFrame_mulVec_lt_r r v ⟨0, by omega⟩ (by show 0 < r; omega)] at h
      exact h
    let α : ℂ := star (v ⟨0, by omega⟩)
    have hα_norm : ‖α‖ = 1 := by rw [norm_star, hv0_norm]
    let v' : Fin r → ℂ := α • v
    let x' : Fin (2 * r) → ℂ := (liftedFrame r)ᴴ.mulVec v'
    have hx'_eq : x' = α • x := by
      dsimp [x', v']
      rw [hx_eq, Matrix.mulVec_smul]
    have hx'_unim : ∀ μ, ‖x' μ‖ = 1 := by
      intro μ
      rw [hx'_eq, Pi.smul_apply, smul_eq_mul, norm_mul, hα_norm, one_mul]
      exact hx_unim μ
    have hmat_eq : Matrix.vecMulVec x (star x) = Matrix.vecMulVec x' (star x') := by
      ext μ ν
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, hx'_eq, Pi.smul_apply, smul_eq_mul,
        star_mul]
      calc
        x μ * star (x ν)
            = (α * star α) * (x μ * star (x ν)) := by
              rw [mul_star_eq_one_of_norm_eq_one hα_norm, one_mul]
        _ = α * x μ * (star (x ν) * star α) := by ring
    have hv'0 : v' ⟨0, by omega⟩ = 1 := by
      simp only [v', Pi.smul_apply, smul_eq_mul, α]
      exact star_mul_eq_one_of_norm_eq_one hv0_norm
    have hv'_norm : ∀ i : Fin r, ‖v' i‖ = 1 := by
      intro i
      have h := hx'_unim ⟨i.val, by omega⟩
      dsimp [x'] at h
      rwa [liftedFrame_mulVec_lt_r r v' ⟨i.val, by omega⟩ i.isLt] at h
    let z : Fin 3 → ℂ := fun i => v' ⟨i.val, by omega⟩
    have hz0 : z 0 = 1 := hv'0
    have hz_norm : ∀ i : Fin 3, ‖z i‖ = 1 := fun i => hv'_norm ⟨i.val, by omega⟩
    have hz_dft : ∀ k : Fin 3, ‖dft3Adj z k‖ = 1 := by
      intro k
      have h := hx'_unim ⟨r + k.val, by omega⟩
      dsimp [x'] at h
      rwa [liftedFrame_mulVec_fourier r hr v' k] at h
    rcases p3_biunimodular_classification z hz0 hz_norm hz_dft with ⟨t, j, hz_eq⟩
    have hy_ex : ∀ k : Fin (r - 3), ∃ b : Bool,
        v' ⟨3 + k.val, by omega⟩ =
          -(liftShift r t j k / 2) + (if b then (1 : ℂ) else -1) * liftOffset r t j k := by
      intro k
      have hy1 : ‖v' ⟨3 + k.val, by omega⟩‖ = 1 := hv'_norm ⟨3 + k.val, by omega⟩
      have hy2 : ‖v' ⟨3 + k.val, by omega⟩ + liftShift r t j k‖ = 1 := by
        have h := hx'_unim ⟨r + 3 + k.val, by omega⟩
        dsimp [x'] at h
        rw [liftedFrame_mulVec_lift r hr v' k, hv'0] at h
        have hv1 : v' ⟨1, by omega⟩ = seedChirp t j 1 := by
          have := congrArg (fun f : Fin 3 → ℂ => f 1) hz_eq
          exact this
        rw [hv1] at h
        have hrew : (1 : ℂ) + (liftParam r k : ℂ) * seedChirp t j 1 + v' ⟨3 + k.val, by omega⟩ =
            v' ⟨3 + k.val, by omega⟩ + liftShift r t j k := by unfold liftShift; ring
        rwa [hrew] at h
      exact unit_circle_intersection_eq (liftShift_normSq_pos r hr t j k)
        (liftShift_normSq_lt_four r hr t j k) hy1 hy2
    choose ε hε using hy_ex
    refine ⟨(t, j, ε), ?_⟩
    rw [hmat_eq]
    have hv'_eq : v' = liftedPreimage r (t, j, ε) := by
      ext i
      by_cases h3 : i.val < 3
      · rw [liftedPreimage_lt_three r _ i h3]
        exact congrArg (fun f : Fin 3 → ℂ => f ⟨i.val, h3⟩) hz_eq
      · let k : Fin (r - 3) := ⟨i.val - 3, by omega⟩
        have hidx : i = ⟨3 + k.val, by omega⟩ := by ext; dsimp [k]; omega
        rw [hidx, liftedPreimage_ge_three r hr _ k]
        exact hε k
    unfold liftedAtomMat liftedAtomVec
    dsimp [x']
    rw [hv'_eq]

/-! ### Section 3: Span of the column outer products (`2r - 1`) and upper bound `dim H ≤ (r - 1)² + 1` -/

lemma liftedFrame_conj_vecMulVec (r : ℕ) (c : Fin r → ℂ) :
    (liftedFrame r)ᴴ * Matrix.vecMulVec c (star c) * liftedFrame r =
      Matrix.vecMulVec ((liftedFrame r)ᴴ.mulVec c) (star ((liftedFrame r)ᴴ.mulVec c)) := by
  ext m l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul, star_star]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => by ring

/-- Rank-1 preimage outer product `Y_s = v_s v_s^* ∈ M_r(ℂ)`. -/
noncomputable def liftedYMat (r : ℕ)
    (s : Fin 2 × Fin 3 × (Fin (r - 3) → Bool)) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.vecMulVec (liftedPreimage r s) (star (liftedPreimage r s))

lemma liftedAtomMat_eq_frame_conj (r : ℕ) (s : Fin 2 × Fin 3 × (Fin (r - 3) → Bool)) :
    liftedAtomMat r s = (liftedFrame r)ᴴ * liftedYMat r s * liftedFrame r := by
  rw [liftedYMat, liftedFrame_conj_vecMulVec]
  rfl

lemma liftedFrame_conj_topLeft (r : ℕ) (Y : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) :
    ((liftedFrame r)ᴴ * Y * liftedFrame r) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ = Y a b := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single b]
  · rw [liftedFrame_topLeft, ite_eq_left rfl, mul_one]
    rw [Finset.sum_eq_single a]
    · rw [liftedFrame_topLeft, ite_eq_left rfl, star_one, one_mul]
    · intro x _ hxa; rw [liftedFrame_topLeft, ite_eq_right hxa, star_zero, zero_mul]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro y _ hyb; rw [liftedFrame_topLeft, ite_eq_right hyb, mul_zero]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- The injective `ℝ`-linear map `Y ↦ (liftedFrame r)ᴴ * Y * liftedFrame r`. -/
noncomputable def liftedFrameConjLin (r : ℕ) :
    Matrix (Fin r) (Fin r) ℂ →ₗ[ℝ] Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ where
  toFun := fun Y => (liftedFrame r)ᴴ * Y * liftedFrame r
  map_add' := fun A B => by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' := fun c A => by
    simp only [RingHom.id_apply, real_smul_matrix_eq_complex_smul,
      Matrix.mul_smul, Matrix.smul_mul]

lemma liftedFrameConjLin_injective (r : ℕ) : Function.Injective (liftedFrameConjLin r) := by
  intro A B h
  ext a b
  have h1 := congrArg (fun M : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ =>
    M ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) h
  simpa [liftedFrameConjLin, liftedFrame_conj_topLeft] using h1

private lemma finrank_map_of_injective
    {R V W : Type*} [DivisionRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (f : V →ₗ[R] W) (hf : Function.Injective f) (S : Submodule R V) :
    Module.finrank R (S.map f) = Module.finrank R S := by
  have hrange : S.map f = LinearMap.range (f.comp S.subtype) := by
    ext x; simp [Submodule.mem_map, LinearMap.mem_range]
  rw [hrange]
  exact LinearMap.finrank_range_of_inj (hf.comp Subtype.val_injective)

/-- Real subspace of `r × r` Hermitian complex matrices. -/
def hermSubmodule (r : ℕ) : Submodule ℝ (Matrix (Fin r) (Fin r) ℂ) where
  carrier := { Y | Yᴴ = Y }
  add_mem' := fun {A B} hA hB => by
    change (A + B)ᴴ = A + B
    rw [Matrix.conjTranspose_add, hA, hB]
  zero_mem' := Matrix.conjTranspose_zero
  smul_mem' := fun c A hA => by
    change ((c : ℂ) • A)ᴴ = (c : ℂ) • A
    rw [Matrix.conjTranspose_smul, hA, Complex.star_def, Complex.conj_ofReal]

/-- Explicit `ℝ`-linear equivalence `hermSubmodule r ≃ₗ[ℝ] (Fin r × Fin r → ℝ)`. -/
noncomputable def hermEquiv (r : ℕ) :
    hermSubmodule r ≃ₗ[ℝ] (Fin r × Fin r → ℝ) where
  toFun := fun Y ab =>
    if ab.1.val ≤ ab.2.val then (Y.1 ab.1 ab.2).re else (Y.1 ab.1 ab.2).im
  map_add' := fun A B => by
    ext ⟨a, b⟩; dsimp; split_ifs <;> simp
  map_smul' := fun c A => by
    ext ⟨a, b⟩
    change (if a.val ≤ b.val then (((c : ℂ) * A.1 a b)).re else (((c : ℂ) * A.1 a b)).im) =
      c * (if a.val ≤ b.val then (A.1 a b).re else (A.1 a b).im)
    split_ifs <;> simp
  invFun := fun f =>
    ⟨Matrix.of fun a b =>
      if a.val < b.val then ((f (a, b) : ℂ) - (f (b, a) : ℂ) * Complex.I)
      else if a = b then (f (a, a) : ℂ)
      else ((f (b, a) : ℂ) + (f (a, b) : ℂ) * Complex.I), by
      ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hlt : b.val < a.val
      · have hnot : ¬ a.val < b.val := by omega
        have hne : a ≠ b := fun h => by subst h; omega
        simp only [hlt, hnot, hne, ↓reduceIte, star_sub, star_mul, Complex.star_def,
          Complex.conj_ofReal, Complex.conj_I]
        ring
      · by_cases heq : b = a
        · subst heq
          simp
        · have hgt : a.val < b.val := by
            have hne : b.val ≠ a.val := fun h => heq (Fin.ext h)
            omega
          simp only [hlt, heq, hgt, ↓reduceIte, star_add, star_mul, Complex.star_def,
            Complex.conj_ofReal, Complex.conj_I]
          ring⟩
  left_inv := fun Y => by
    apply Subtype.ext
    ext a b
    have hH : star (Y.1 b a) = Y.1 a b := by
      have := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M a b) Y.2
      simpa [Matrix.conjTranspose_apply] using this
    simp only [Matrix.of_apply]
    by_cases hlt : a.val < b.val
    · have hle : a.val ≤ b.val := le_of_lt hlt
      have hnot : ¬ b.val ≤ a.val := by omega
      simp only [hlt, hle, hnot, ↓reduceIte]
      have him : (Y.1 b a).im = -(Y.1 a b).im := by
        have := congrArg Complex.im hH
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      rw [him]
      apply Complex.ext <;> simp
    · by_cases heq : a = b
      · subst heq
        simp only [hlt, le_refl, ↓reduceIte]
        have him : (Y.1 a a).im = 0 := by
          have := congrArg Complex.im hH
          simp only [Complex.star_def, Complex.conj_im] at this
          linarith
        apply Complex.ext <;> simp [him]
      · have hgt : b.val < a.val := by
          have hne : a.val ≠ b.val := fun h => heq (Fin.ext h)
          omega
        have hnot : ¬ a.val ≤ b.val := by omega
        have hle : b.val ≤ a.val := le_of_lt hgt
        simp only [hlt, heq, hnot, hle, ↓reduceIte]
        have hre : (Y.1 b a).re = (Y.1 a b).re := by
          have := congrArg Complex.re hH
          simpa [Complex.star_def] using this
        rw [hre]
        apply Complex.ext <;> simp
  right_inv := fun f => by
    ext ⟨a, b⟩
    simp only [Matrix.of_apply]
    by_cases hlt : a.val < b.val
    · have hle : a.val ≤ b.val := le_of_lt hlt
      simp [hlt, hle]
    · by_cases heq : a = b
      · subst heq; simp
      · have hnot : ¬ a.val ≤ b.val := by
          have hne : a.val ≠ b.val := fun h => heq (Fin.ext h)
          omega
        simp [hlt, heq, hnot]

lemma finrank_hermSubmodule (r : ℕ) : Module.finrank ℝ (hermSubmodule r) = r * r := by
  rw [(hermEquiv r).finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]

/-- Rank-one Hermitian outer product `P_μ = q_μ q_μ^*` of column `μ` of `liftedFrame r`. -/
noncomputable def rowProj (r : ℕ) (μ : Fin (2 * r)) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.vecMulVec (fun i => liftedFrame r i μ) (star fun i => liftedFrame r i μ)

lemma rowProj_conjTranspose (r : ℕ) (μ : Fin (2 * r)) : (rowProj r μ)ᴴ = rowProj r μ := by
  ext a b
  simp [rowProj, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

/-- Complex linear span map `c ↦ ∑ μ, c μ • rowProj r μ`. -/
noncomputable def frameSpanMapC (r : ℕ) :
    (Fin (2 * r) → ℂ) →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ where
  toFun := fun c => ∑ μ : Fin (2 * r), c μ • rowProj r μ
  map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
  map_smul' := fun α c => by simp [smul_smul, Finset.smul_sum]

/-- Real linear span map `c ↦ ∑ μ, c μ • rowProj r μ` into `hermSubmodule r`. -/
noncomputable def frameSpanMapR (r : ℕ) :
    (Fin (2 * r) → ℝ) →ₗ[ℝ] hermSubmodule r where
  toFun := fun c =>
    ⟨∑ μ : Fin (2 * r), (c μ : ℂ) • rowProj r μ, by
      change (∑ μ : Fin (2 * r), (c μ : ℂ) • rowProj r μ)ᴴ = _
      simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, rowProj_conjTranspose]⟩
  map_add' := fun c₁ c₂ => by
    apply Subtype.ext
    change (∑ μ : Fin (2 * r), (((c₁ + c₂) μ : ℝ) : ℂ) • rowProj r μ) =
      (∑ μ : Fin (2 * r), (c₁ μ : ℂ) • rowProj r μ) +
      (∑ μ : Fin (2 * r), (c₂ μ : ℂ) • rowProj r μ)
    simp [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  map_smul' := fun α c => by
    apply Subtype.ext
    change (∑ μ : Fin (2 * r), (((α • c) μ : ℝ) : ℂ) • rowProj r μ) =
      α • (∑ μ : Fin (2 * r), (c μ : ℂ) • rowProj r μ)
    rw [real_smul_matrix_eq_complex_smul]
    simp [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul, Finset.smul_sum]

/-- Kernel generator vector `1` on `{0, 1, 2}`, `-1` on `{r, r + 1, r + 2}`, `0` elsewhere. -/
def liftedKerGenC (r : ℕ) : Fin (2 * r) → ℂ :=
  fun μ => if μ.val < 3 then 1 else if r ≤ μ.val ∧ μ.val < r + 3 then -1 else 0

def liftedKerGenR (r : ℕ) : Fin (2 * r) → ℝ :=
  fun μ => if μ.val < 3 then 1 else if r ≤ μ.val ∧ μ.val < r + 3 then -1 else 0

lemma liftedKerGenC_mem_ker (r : ℕ) (hr : 3 ≤ r) :
    liftedKerGenC r ∈ LinearMap.ker (frameSpanMapC r) := by
  rw [LinearMap.mem_ker]
  ext a b
  simp only [frameSpanMapC, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, rowProj, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
  -- Only μ ∈ {0,1,2,r,r+1,r+2} have nonzero liftedKerGenC
  let S6 : Finset (Fin (2 * r)) :=
    {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
     ⟨r, by omega⟩, ⟨r + 1, by omega⟩, ⟨r + 2, by omega⟩}
  rw [← Finset.sum_subset (Finset.subset_univ S6)]
  · have hsum_std :
        ∑ k : Fin 3,
            liftedKerGenC r ⟨k.val, by omega⟩ *
              (liftedFrame r a ⟨k.val, by omega⟩ * star (liftedFrame r b ⟨k.val, by omega⟩)) =
          if a.val < 3 ∧ a = b then 1 else 0 := by
      have hterm : ∀ k : Fin 3,
          liftedKerGenC r ⟨k.val, by omega⟩ *
            (liftedFrame r a ⟨k.val, by omega⟩ * star (liftedFrame r b ⟨k.val, by omega⟩)) =
          if a.val = k.val ∧ b.val = k.val then 1 else 0 := by
        intro k
        have hk3 : k.val < 3 := k.isLt
        have hkr : k.val < r := by omega
        simp only [liftedKerGenC, liftedFrame, Matrix.of_apply, hk3, hkr, ↓reduceIte, one_mul]
        by_cases ha : a.val = k.val <;> by_cases hb : b.val = k.val <;> simp [ha, hb]
      simp_rw [hterm]
      by_cases ha3 : a.val < 3
      · rw [Finset.sum_eq_single ⟨a.val, ha3⟩]
        · by_cases hab : a = b
          · subst hab; simp [ha3]
          · have hne : b.val ≠ a.val := fun h => hab (Fin.ext h.symm)
            simp [hab, hne]
        · intro k _ hk; have hne : a.val ≠ k.val := fun h => hk (Fin.ext h.symm); simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [ha3, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : a.val ≠ k.val := by omega
        simp [hne]
    have hsum_dft :
        ∑ k : Fin 3,
            liftedKerGenC r ⟨r + k.val, by omega⟩ *
              (liftedFrame r a ⟨r + k.val, by omega⟩ * star (liftedFrame r b ⟨r + k.val, by omega⟩)) =
          -(if a.val < 3 ∧ a = b then 1 else 0) := by
      by_cases ha3 : a.val < 3
      · by_cases hb3 : b.val < 3
        · have hterm : ∀ k : Fin 3,
              liftedKerGenC r ⟨r + k.val, by omega⟩ *
                (liftedFrame r a ⟨r + k.val, by omega⟩ * star (liftedFrame r b ⟨r + k.val, by omega⟩)) =
              -(3 : ℂ)⁻¹ * (zeta3 ^ (k.val * a.val) * star (zeta3 ^ (k.val * b.val))) := by
            intro k
            have hnot3 : ¬ r + k.val < 3 := by omega
            have hnotr : ¬ r + k.val < r := by omega
            have hlt : r + k.val < r + 3 := by omega
            have hge : r ≤ r + k.val := by omega
            have hsub : r + k.val - r = k.val := by omega
            simp only [liftedKerGenC, liftedFrame, Matrix.of_apply, hnot3, hnotr, hlt, hge,
              ha3, hb3, hsub, and_self, ↓reduceIte, star_mul, star_inv₀, Complex.star_def,
              Complex.conj_ofReal]
            rw [← Complex.star_def]
            have hsq : ((Real.sqrt 3 : ℂ))⁻¹ * ((Real.sqrt 3 : ℂ))⁻¹ = (3 : ℂ)⁻¹ := by
              rw [← mul_inv, ← Complex.ofReal_mul,
                Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
            calc
              -1 * (((Real.sqrt 3 : ℂ))⁻¹ * zeta3 ^ (k.val * a.val) *
                  (star (zeta3 ^ (k.val * b.val)) * ((Real.sqrt 3 : ℂ))⁻¹))
                  = -(((Real.sqrt 3 : ℂ))⁻¹ * ((Real.sqrt 3 : ℂ))⁻¹) *
                      (zeta3 ^ (k.val * a.val) * star (zeta3 ^ (k.val * b.val))) := by ring
              _ = -(3 : ℂ)⁻¹ * (zeta3 ^ (k.val * a.val) * star (zeta3 ^ (k.val * b.val))) := by
                    rw [hsq]
          simp_rw [hterm, ← Finset.mul_sum]
          have h3 := zeta3_pow_three
          have hs := zeta3_sum_zero
          have hs1 := star_zeta3
          have hs2 := star_zeta3_sq
          have h4 : zeta3 ^ 4 = zeta3 := by calc zeta3 ^ 4 = zeta3 ^ 3 * zeta3 := by ring
                                              _ = zeta3 := by rw [h3, one_mul]
          let a' : Fin 3 := ⟨a.val, ha3⟩
          let b' : Fin 3 := ⟨b.val, hb3⟩
          have hab_iff : a = b ↔ a' = b' := by
            constructor
            · intro h; subst h; rfl
            · intro h; exact Fin.ext (by simpa [a', b'] using congrArg Fin.val h)
          have hsum_val : ∀ x y : Fin 3,
              ∑ k : Fin 3, zeta3 ^ (k.val * x.val) * star (zeta3 ^ (k.val * y.val)) =
                if x = y then 3 else 0 := by
            intro x y
            fin_cases x <;> fin_cases y
            all_goals
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_three,
                Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, mul_zero, one_mul, mul_one,
                pow_zero, pow_one, star_one, hs1, hs2, h4, ↓reduceIte, Fin.reduceEq]
            all_goals first | exact hs | (ring; done) | linear_combination hs | linear_combination h3 |
              linear_combination hs + h3 | linear_combination 2 * h3 |
              linear_combination (1 + zeta3) * h3 | linear_combination hs + zeta3 * h3
          change -(3 : ℂ)⁻¹ * (∑ k : Fin 3, zeta3 ^ (k.val * a'.val) * star (zeta3 ^ (k.val * b'.val))) = _
          rw [hsum_val a' b']
          by_cases hab : a = b
          · have hab' : a' = b' := hab_iff.mp hab
            simp [hb3, hab, hab']
          · have hab' : a' ≠ b' := fun h => hab (hab_iff.mpr h)
            simp [hab, hab']
        · have hab : a ≠ b := fun h => hb3 (h ▸ ha3)
          simp only [ha3, hab, and_false, ↓reduceIte, neg_zero]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hnotr : ¬ r + k.val < r := by omega
          have hlt : r + k.val < r + 3 := by omega
          simp [liftedFrame, hnotr, hlt, hb3]
      · simp only [ha3, false_and, ↓reduceIte, neg_zero]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hnotr : ¬ r + k.val < r := by omega
        have hlt : r + k.val < r + 3 := by omega
        simp [liftedFrame, hnotr, hlt, ha3]
    -- Rewrite ∑ μ ∈ S6 as hsum_std + hsum_dft
    have hS6_eq : S6 =
        (Finset.univ.image fun k : Fin 3 => (⟨k.val, by omega⟩ : Fin (2 * r))) ∪
        (Finset.univ.image fun k : Fin 3 => (⟨r + k.val, by omega⟩ : Fin (2 * r))) := by
      ext μ
      simp only [S6, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl ⟨0, rfl⟩
        · exact Or.inl ⟨1, rfl⟩
        · exact Or.inl ⟨2, rfl⟩
        · exact Or.inr ⟨0, by ext; simp⟩
        · exact Or.inr ⟨1, rfl⟩
        · exact Or.inr ⟨2, rfl⟩
      · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
        · fin_cases k <;> simp
        · fin_cases k <;> simp
    rw [hS6_eq, Finset.sum_union]
    · rw [Finset.sum_image (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h)),
        Finset.sum_image (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
        hsum_std, hsum_dft, add_neg_cancel]
    · rw [Finset.disjoint_left]
      intro μ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨k1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨k2, _, hEq⟩
      have := congrArg Fin.val hEq
      dsimp at this
      omega
  · intro μ _ hμ
    have h1 : ¬ μ.val < 3 := by
      intro hlt
      apply hμ
      have : μ.val = 0 ∨ μ.val = 1 ∨ μ.val = 2 := by omega
      rcases this with h | h | h
      · rw [show μ = ⟨0, by omega⟩ from Fin.ext h]; simp [S6]
      · rw [show μ = ⟨1, by omega⟩ from Fin.ext h]; simp [S6]
      · rw [show μ = ⟨2, by omega⟩ from Fin.ext h]; simp [S6]
    have h2 : ¬ (r ≤ μ.val ∧ μ.val < r + 3) := by
      rintro ⟨hge, hlt⟩
      apply hμ
      have : μ.val = r ∨ μ.val = r + 1 ∨ μ.val = r + 2 := by omega
      rcases this with h | h | h
      · rw [show μ = ⟨r, by omega⟩ from Fin.ext h]; simp [S6]
      · rw [show μ = ⟨r + 1, by omega⟩ from Fin.ext h]; simp [S6]
      · rw [show μ = ⟨r + 2, by omega⟩ from Fin.ext h]; simp [S6]
    simp [liftedKerGenC, h1, h2]

/-- Exact characterization of `ker (frameSpanMapC r)` (1-dimensional, spanned by `liftedKerGenC r`). -/
lemma mem_ker_frameSpanMapC_iff (r : ℕ) (hr : 3 ≤ r) (c : Fin (2 * r) → ℂ) :
    c ∈ LinearMap.ker (frameSpanMapC r) ↔ ∃ α : ℂ, c = α • liftedKerGenC r := by
  constructor
  · intro hc
    rw [LinearMap.mem_ker] at hc
    -- Step 1: c (r + 3 + j) = 0 by entry (0, 3 + j)
    have hlift0 : ∀ j : Fin (r - 3), c ⟨r + 3 + j.val, by omega⟩ = 0 := by
      intro j
      have hentry := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ =>
        M ⟨0, by omega⟩ ⟨3 + j.val, by omega⟩) hc
      simp only [frameSpanMapC, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, rowProj, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.zero_apply] at hentry
      rw [Finset.sum_eq_single ⟨r + 3 + j.val, by omega⟩] at hentry
      · have hnot1 : ¬ r + 3 + j.val < r := by omega
        have hnot2 : ¬ r + 3 + j.val < r + 3 := by omega
        have hsub : r + 3 + j.val - (r + 3) = j.val := by omega
        have hne1 : 3 + j.val ≠ 1 := by omega
        simp [liftedFrame, hnot1, hnot2, hsub, hne1] at hentry
        exact hentry
      · intro μ _ hμne
        by_cases h1 : μ.val < r
        · by_cases h0 : (0 : ℕ) = μ.val
          · have hne : 3 + j.val ≠ μ.val := by omega
            simp [liftedFrame, h1, hne]
          · simp [liftedFrame, h1, h0]
        · by_cases h2 : μ.val < r + 3
          · have hnot3 : ¬ 3 + j.val < 3 := by omega
            simp [liftedFrame, h1, h2, hnot3]
          · have hne0 : 3 + j.val ≠ 0 := by omega
            have hne1 : 3 + j.val ≠ 1 := by omega
            have hnej : 3 + j.val ≠ 3 + (μ.val - (r + 3)) := by
              intro hEq
              apply hμne
              ext
              change μ.val = r + 3 + j.val
              omega
            simp only [liftedFrame, Matrix.of_apply, h1, h2, hne0, hne1, hnej, ↓reduceIte,
              star_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Step 2: c (3 + j) = 0 by entry (3 + j, 3 + j)
    have hcoord0 : ∀ j : Fin (r - 3), c ⟨3 + j.val, by omega⟩ = 0 := by
      intro j
      have hentry := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ =>
        M ⟨3 + j.val, by omega⟩ ⟨3 + j.val, by omega⟩) hc
      simp only [frameSpanMapC, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, rowProj, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.zero_apply] at hentry
      rw [Finset.sum_eq_single ⟨3 + j.val, by omega⟩] at hentry
      · have hlt : 3 + j.val < r := by omega
        simp [liftedFrame, hlt] at hentry
        exact hentry
      · intro μ _ hμne
        by_cases h1 : μ.val < r
        · have hne : 3 + j.val ≠ μ.val := fun h => hμne (Fin.ext h.symm)
          simp [liftedFrame, h1, hne]
        · by_cases h2 : μ.val < r + 3
          · have hnot3 : ¬ 3 + j.val < 3 := by omega
            simp [liftedFrame, h1, h2, hnot3]
          · let j' : Fin (r - 3) := ⟨μ.val - (r + 3), by omega⟩
            have hidx : μ = ⟨r + 3 + j'.val, by omega⟩ := by ext; dsimp [j']; omega
            rw [hidx, hlift0 j', zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Step 3: off-diagonal (0,1) and (0,2) give c r = c (r+1) = c (r+2)
    have h_off : ∀ (a b : Fin 3), a ≠ b →
        c ⟨r, by omega⟩ +
        c ⟨r + 1, by omega⟩ * (zeta3 ^ a.val * star (zeta3 ^ b.val)) +
        c ⟨r + 2, by omega⟩ * (zeta3 ^ (2 * a.val) * star (zeta3 ^ (2 * b.val))) = 0 := by
      intro a b hab
      have hentry := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ =>
        M ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) hc
      simp only [frameSpanMapC, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, rowProj, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.zero_apply] at hentry
      let S3 : Finset (Fin (2 * r)) := {⟨r, by omega⟩, ⟨r + 1, by omega⟩, ⟨r + 2, by omega⟩}
      rw [← Finset.sum_subset (Finset.subset_univ S3)] at hentry
      · have hne01 : (⟨r, by omega⟩ : Fin (2 * r)) ≠ ⟨r + 1, by omega⟩ := by intro h; simp only [Fin.mk.injEq] at h; omega
        have hne02 : (⟨r, by omega⟩ : Fin (2 * r)) ≠ ⟨r + 2, by omega⟩ := by intro h; simp only [Fin.mk.injEq] at h; omega
        have hne12 : (⟨r + 1, by omega⟩ : Fin (2 * r)) ≠ ⟨r + 2, by omega⟩ := by intro h; simp only [Fin.mk.injEq] at h; omega
        rw [Finset.sum_insert (by simp [hne01, hne02]),
          Finset.sum_insert (by simp [hne12]), Finset.sum_singleton] at hentry
        have hsq : ((Real.sqrt 3 : ℂ))⁻¹ * ((Real.sqrt 3 : ℂ))⁻¹ = (3 : ℂ)⁻¹ := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
        have hsimp : ∀ (k : ℕ) (hk : k < 3),
            liftedFrame r ⟨a.val, by omega⟩ ⟨r + k, by omega⟩ *
              star (liftedFrame r ⟨b.val, by omega⟩ ⟨r + k, by omega⟩) =
            (3 : ℂ)⁻¹ * (zeta3 ^ (k * a.val) * star (zeta3 ^ (k * b.val))) := by
          intro k hk
          have hnotr : ¬ r + k < r := by omega
          have hlt : r + k < r + 3 := by omega
          have hsub : r + k - r = k := by omega
          simp only [liftedFrame, Matrix.of_apply, hnotr, hlt, a.isLt, b.isLt, hsub, ↓reduceIte,
            star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
          rw [← Complex.star_def, ← hsq]; ring
        have t0 := hsimp 0 (by decide)
        have t1 := hsimp 1 (by decide)
        have t2 := hsimp 2 (by decide)
        simp only [add_zero, zero_mul, pow_zero, star_one, mul_one, one_mul] at t0 t1
        rw [t0, t1, t2] at hentry
        have hmul : (3 : ℂ)⁻¹ * (c ⟨r, by omega⟩ +
            c ⟨r + 1, by omega⟩ * (zeta3 ^ a.val * star (zeta3 ^ b.val)) +
            c ⟨r + 2, by omega⟩ * (zeta3 ^ (2 * a.val) * star (zeta3 ^ (2 * b.val)))) = 0 := by
          linear_combination hentry
        exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
      · intro μ _ hμ
        by_cases h1 : μ.val < r
        · by_cases ha : a.val = μ.val
          · have hb : b.val ≠ μ.val := fun h => hab (Fin.ext (ha.trans h.symm))
            simp [liftedFrame, h1, hb]
          · simp [liftedFrame, h1, ha]
        · by_cases h2 : μ.val < r + 3
          · exfalso; apply hμ
            have : μ.val = r ∨ μ.val = r + 1 ∨ μ.val = r + 2 := by omega
            rcases this with h | h | h
            · rw [show μ = ⟨r, by omega⟩ from Fin.ext h]; simp [S3]
            · rw [show μ = ⟨r + 1, by omega⟩ from Fin.ext h]; simp [S3]
            · rw [show μ = ⟨r + 2, by omega⟩ from Fin.ext h]; simp [S3]
          · let j' : Fin (r - 3) := ⟨μ.val - (r + 3), by omega⟩
            have hidx : μ = ⟨r + 3 + j'.val, by omega⟩ := by ext; dsimp [j']; omega
            rw [hidx, hlift0 j', zero_mul]
    have e01 := h_off 0 1 (by decide)
    have e02 := h_off 0 2 (by decide)
    have hs1 := star_zeta3
    have hs2 := star_zeta3_sq
    have h3 := zeta3_pow_three
    have hs := zeta3_sum_zero
    have h4 : zeta3 ^ 4 = zeta3 := by calc zeta3 ^ 4 = zeta3 ^ 3 * zeta3 := by ring
                                        _ = zeta3 := by rw [h3, one_mul]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, pow_zero, pow_one, mul_one,
      one_mul, hs1, hs2, h4] at e01 e02
    have hcr12 : c ⟨r + 1, by omega⟩ = c ⟨r + 2, by omega⟩ := by
      have hsub : (zeta3 ^ 2 - zeta3) * (c ⟨r + 1, by omega⟩ - c ⟨r + 2, by omega⟩) = 0 := by
        linear_combination e01 - e02
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr zeta3_ne_sq.symm))
    have hcr01 : c ⟨r, by omega⟩ = c ⟨r + 1, by omega⟩ := by
      rw [← hcr12] at e01
      linear_combination e01 - c ⟨r + 1, by omega⟩ * hs
    -- Step 4: diagonal entries (a, a) for a < 3 give c a = - c r
    have hdiag : ∀ a : Fin 3, c ⟨a.val, by omega⟩ = -c ⟨r, by omega⟩ := by
      intro a
      have hentry := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ =>
        M ⟨a.val, by omega⟩ ⟨a.val, by omega⟩) hc
      simp only [frameSpanMapC, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, rowProj, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.zero_apply] at hentry
      let S4 : Finset (Fin (2 * r)) :=
        {⟨a.val, by omega⟩, ⟨r, by omega⟩, ⟨r + 1, by omega⟩, ⟨r + 2, by omega⟩}
      rw [← Finset.sum_subset (Finset.subset_univ S4)] at hentry
      · have hne0 : (⟨a.val, by omega⟩ : Fin (2 * r)) ≠ ⟨r, by omega⟩ := by intro h; simp only [Fin.mk.injEq] at h; omega
        have hne1 : (⟨a.val, by omega⟩ : Fin (2 * r)) ≠ ⟨r + 1, by omega⟩ := by intro h; simp only [Fin.mk.injEq] at h; omega
        have hne2 : (⟨a.val, by omega⟩ : Fin (2 * r)) ≠ ⟨r + 2, by omega⟩ := by intro h; simp only [Fin.mk.injEq] at h; omega
        have hne01 : (⟨r, by omega⟩ : Fin (2 * r)) ≠ ⟨r + 1, by omega⟩ := by intro h; simp only [Fin.mk.injEq] at h; omega
        have hne02 : (⟨r, by omega⟩ : Fin (2 * r)) ≠ ⟨r + 2, by omega⟩ := by intro h; simp only [Fin.mk.injEq] at h; omega
        have hne12 : (⟨r + 1, by omega⟩ : Fin (2 * r)) ≠ ⟨r + 2, by omega⟩ := by intro h; simp only [Fin.mk.injEq] at h; omega
        rw [Finset.sum_insert (by simp [hne0, hne1, hne2]),
          Finset.sum_insert (by simp [hne01, hne02]),
          Finset.sum_insert (by simp [hne12]), Finset.sum_singleton] at hentry
        have ha_lt : a.val < r := by omega
        have hterm_a : liftedFrame r ⟨a.val, by omega⟩ ⟨a.val, by omega⟩ *
            star (liftedFrame r ⟨a.val, by omega⟩ ⟨a.val, by omega⟩) = 1 := by
          simp [liftedFrame, ha_lt]
        have hterm_f : ∀ (k : ℕ) (hk : k < 3),
            liftedFrame r ⟨a.val, by omega⟩ ⟨r + k, by omega⟩ *
              star (liftedFrame r ⟨a.val, by omega⟩ ⟨r + k, by omega⟩) = (3 : ℂ)⁻¹ := by
          intro k hk
          have hnotr : ¬ r + k < r := by omega
          have hlt : r + k < r + 3 := by omega
          have hsub : r + k - r = k := by omega
          simp only [liftedFrame, Matrix.of_apply, hnotr, hlt, a.isLt, hsub, ↓reduceIte,
            star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
          rw [← Complex.star_def]
          have hn1 : zeta3 ^ (k * a.val) * star (zeta3 ^ (k * a.val)) = 1 :=
            mul_star_eq_one_of_norm_eq_one (by rw [norm_pow, zeta3_norm, one_pow])
          have hsq : ((Real.sqrt 3 : ℂ))⁻¹ * ((Real.sqrt 3 : ℂ))⁻¹ = (3 : ℂ)⁻¹ := by
            rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
          calc
            ((Real.sqrt 3 : ℂ))⁻¹ * zeta3 ^ (k * a.val) *
                (star (zeta3 ^ (k * a.val)) * ((Real.sqrt 3 : ℂ))⁻¹)
                = (((Real.sqrt 3 : ℂ))⁻¹ * ((Real.sqrt 3 : ℂ))⁻¹) *
                    (zeta3 ^ (k * a.val) * star (zeta3 ^ (k * a.val))) := by ring
            _ = (3 : ℂ)⁻¹ := by rw [hsq, hn1, mul_one]
        have f0 := hterm_f 0 (by decide)
        have f1 := hterm_f 1 (by decide)
        have f2 := hterm_f 2 (by decide)
        simp only [add_zero] at f0
        rw [hterm_a, f0, f1, f2, ← hcr12, ← hcr01] at hentry
        linear_combination hentry
      · intro μ _ hμ
        by_cases h1 : μ.val < r
        · have hne : a.val ≠ μ.val := fun h => hμ (by
            rw [show μ = ⟨a.val, by omega⟩ from Fin.ext h.symm]; simp [S4])
          simp [liftedFrame, h1, hne]
        · by_cases h2 : μ.val < r + 3
          · exfalso; apply hμ
            have : μ.val = r ∨ μ.val = r + 1 ∨ μ.val = r + 2 := by omega
            rcases this with h | h | h
            · rw [show μ = ⟨r, by omega⟩ from Fin.ext h]; simp [S4]
            · rw [show μ = ⟨r + 1, by omega⟩ from Fin.ext h]; simp [S4]
            · rw [show μ = ⟨r + 2, by omega⟩ from Fin.ext h]; simp [S4]
          · let j' : Fin (r - 3) := ⟨μ.val - (r + 3), by omega⟩
            have hidx : μ = ⟨r + 3 + j'.val, by omega⟩ := by ext; dsimp [j']; omega
            rw [hidx, hlift0 j', zero_mul]
    refine ⟨-c ⟨r, by omega⟩, ?_⟩
    ext μ
    simp only [Pi.smul_apply, smul_eq_mul, liftedKerGenC]
    by_cases h3 : μ.val < 3
    · simp only [h3, ↓reduceIte, mul_one]
      have hidx : μ = ⟨(⟨μ.val, h3⟩ : Fin 3).val, by omega⟩ := by ext; rfl
      rw [hidx, hdiag ⟨μ.val, h3⟩]
    · by_cases hrlt : μ.val < r
      · have hnot : ¬ (r ≤ μ.val ∧ μ.val < r + 3) := by omega
        simp only [h3, hnot, ↓reduceIte, mul_zero]
        let j : Fin (r - 3) := ⟨μ.val - 3, by omega⟩
        have hidx : μ = ⟨3 + j.val, by omega⟩ := by ext; dsimp [j]; omega
        rw [hidx, hcoord0 j]
      · by_cases hrf : μ.val < r + 3
        · have hge : r ≤ μ.val := by omega
          simp only [h3, hge, hrf, and_self, ↓reduceIte, mul_neg, mul_one, neg_neg]
          have : μ.val = r ∨ μ.val = r + 1 ∨ μ.val = r + 2 := by omega
          rcases this with h | h | h
          · rw [show μ = ⟨r, by omega⟩ from Fin.ext h]
          · rw [show μ = ⟨r + 1, by omega⟩ from Fin.ext h, ← hcr01]
          · rw [show μ = ⟨r + 2, by omega⟩ from Fin.ext h, ← hcr12, ← hcr01]
        · have hnot : ¬ (r ≤ μ.val ∧ μ.val < r + 3) := by omega
          simp only [h3, hnot, ↓reduceIte, mul_zero]
          let j : Fin (r - 3) := ⟨μ.val - (r + 3), by omega⟩
          have hidx : μ = ⟨r + 3 + j.val, by omega⟩ := by ext; dsimp [j]; omega
          rw [hidx, hlift0 j]
  · rintro ⟨α, rfl⟩
    exact Submodule.smul_mem _ α (liftedKerGenC_mem_ker r hr)

lemma finrank_ker_frameSpanMapC (r : ℕ) (hr : 3 ≤ r) :
    Module.finrank ℂ (LinearMap.ker (frameSpanMapC r)) = 1 := by
  have hker : LinearMap.ker (frameSpanMapC r) = Submodule.span ℂ {liftedKerGenC r} := by
    ext c
    rw [mem_ker_frameSpanMapC_iff r hr c, Submodule.mem_span_singleton]
    simp only [eq_comm]
  rw [hker]
  have hne : liftedKerGenC r ≠ 0 := by
    intro h
    have := congrArg (fun f : Fin (2 * r) → ℂ => f ⟨0, by omega⟩) h
    simp [liftedKerGenC] at this
  exact finrank_span_singleton hne

lemma finrank_range_frameSpanMapC (r : ℕ) (hr : 3 ≤ r) :
    Module.finrank ℂ (LinearMap.range (frameSpanMapC r)) = 2 * r - 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (frameSpanMapC r)
  rw [Module.finrank_pi, Fintype.card_fin, finrank_ker_frameSpanMapC r hr] at hrn
  omega

lemma finrank_ker_frameSpanMapR (r : ℕ) (hr : 3 ≤ r) :
    Module.finrank ℝ (LinearMap.ker (frameSpanMapR r)) = 1 := by
  have hker : LinearMap.ker (frameSpanMapR r) = Submodule.span ℝ {liftedKerGenR r} := by
    ext c
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    have hiff : frameSpanMapR r c = 0 ↔ (fun μ => (c μ : ℂ)) ∈ LinearMap.ker (frameSpanMapC r) := by
      rw [LinearMap.mem_ker]
      constructor
      · intro h
        have hv : (frameSpanMapR r c).1 = 0 := congrArg Subtype.val h
        exact hv
      · intro h
        exact Subtype.ext h
    rw [hiff, mem_ker_frameSpanMapC_iff r hr]
    constructor
    · rintro ⟨α, hα⟩
      have hαre : α = (α.re : ℂ) := by
        have h0 := congrArg (fun f : Fin (2 * r) → ℂ => f ⟨0, by omega⟩) hα
        simp only [Pi.smul_apply, smul_eq_mul, liftedKerGenC, show (0 : ℕ) < 3 by decide,
          ↓reduceIte, mul_one] at h0
        have him := congrArg Complex.im h0
        simp only [Complex.ofReal_im] at him
        apply Complex.ext <;> simp [him.symm]
      refine ⟨α.re, ?_⟩
      ext μ
      have hμ := congrArg (fun f : Fin (2 * r) → ℂ => (f μ).re) hα
      rw [hαre] at hμ
      simp only [Pi.smul_apply, smul_eq_mul, liftedKerGenC, liftedKerGenR, Complex.ofReal_re] at hμ ⊢
      split_ifs at hμ ⊢ <;> simpa using hμ.symm
    · rintro ⟨α, hα⟩
      refine ⟨(α : ℂ), ?_⟩
      ext μ
      have hμ := congrArg (fun f : Fin (2 * r) → ℝ => f μ) hα.symm
      rw [hμ]
      simp only [Pi.smul_apply, smul_eq_mul, liftedKerGenC, liftedKerGenR, Complex.ofReal_mul]
      split_ifs <;> simp
  rw [hker]
  have hne : liftedKerGenR r ≠ 0 := by
    intro h
    have := congrArg (fun f : Fin (2 * r) → ℝ => f ⟨0, by omega⟩) h
    simp [liftedKerGenR] at this
  exact finrank_span_singleton hne

lemma finrank_range_frameSpanMapR (r : ℕ) (hr : 3 ≤ r) :
    Module.finrank ℝ (LinearMap.range (frameSpanMapR r)) = 2 * r - 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (frameSpanMapR r)
  rw [Module.finrank_pi, Fintype.card_fin, finrank_ker_frameSpanMapR r hr] at hrn
  omega

/-- Diagonal evaluation map `Y ↦ (μ ↦ ((liftedFrame r)ᴴ * Y * liftedFrame r) μ μ).re`. -/
noncomputable def diagEvalMap (r : ℕ) : hermSubmodule r →ₗ[ℝ] (Fin (2 * r) → ℝ) where
  toFun := fun Y μ => (((liftedFrame r)ᴴ * Y.1 * liftedFrame r) μ μ).re
  map_add' := fun A B => by ext μ; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' := fun c A => by
    ext μ
    change ((((liftedFrame r)ᴴ * ((c : ℂ) • A.1) * liftedFrame r) μ μ)).re =
      c * (((liftedFrame r)ᴴ * A.1 * liftedFrame r) μ μ).re
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma diagEvalMap_adjoint (r : ℕ) (c : Fin (2 * r) → ℝ) (Y : hermSubmodule r) :
    ∑ μ : Fin (2 * r), c μ * diagEvalMap r Y μ =
      (Matrix.trace ((frameSpanMapR r c).1 * Y.1)).re := by
  have hterm : ∀ μ : Fin (2 * r),
      ((liftedFrame r)ᴴ * Y.1 * liftedFrame r) μ μ = Matrix.trace (rowProj r μ * Y.1) := by
    intro μ
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      rowProj, Matrix.vecMulVec_apply, Pi.star_apply]
    calc
      ∑ b : Fin r, (∑ a : Fin r, star (liftedFrame r a μ) * Y.1 a b) * liftedFrame r b μ
          = ∑ b : Fin r, ∑ a : Fin r, (liftedFrame r b μ * star (liftedFrame r a μ)) * Y.1 a b := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a : Fin r, ∑ b : Fin r, liftedFrame r a μ * star (liftedFrame r b μ) * Y.1 b a :=
            rfl
  change ∑ μ : Fin (2 * r), c μ * (((liftedFrame r)ᴴ * Y.1 * liftedFrame r) μ μ).re =
    (Matrix.trace ((∑ μ : Fin (2 * r), (c μ : ℂ) • rowProj r μ) * Y.1)).re
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, hterm μ]

lemma ker_diagEval_comp_frameSpanR (r : ℕ) :
    LinearMap.ker ((diagEvalMap r).comp (frameSpanMapR r)) =
      LinearMap.ker (frameSpanMapR r) := by
  ext c
  constructor
  · intro hc
    rw [LinearMap.mem_ker, LinearMap.comp_apply] at hc
    rw [LinearMap.mem_ker]
    set X : hermSubmodule r := frameSpanMapR r c
    have htr : (Matrix.trace (X.1 * X.1)).re = 0 := by
      rw [← diagEvalMap_adjoint r c X, hc]
      simp
    have hsum : (Matrix.trace (X.1 * X.1)).re =
        ∑ a : Fin r, ∑ b : Fin r, Complex.normSq (X.1 a b) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hba : X.1 b a = star (X.1 a b) := by
        have := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M b a) X.2
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hba, mul_star_re]
    rw [hsum] at htr
    apply Subtype.ext
    ext a b
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (X.1 i j))).mp htr a (Finset.mem_univ a)
    have hab := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      Complex.normSq_nonneg (X.1 a j))).mp ha b (Finset.mem_univ b)
    exact Complex.normSq_eq_zero.mp hab
  · intro hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [LinearMap.comp_apply, hc, map_zero]

noncomputable def diffFromZeroMap (r : ℕ) (hr : 3 ≤ r) :
    (Fin (2 * r) → ℝ) →ₗ[ℝ] (Fin (2 * r) → ℝ) where
  toFun := fun v μ => v μ - v ⟨0, by omega⟩
  map_add' := fun u v => by ext μ; simp; ring
  map_smul' := fun c v => by ext μ; simp; ring

noncomputable def diagDiffMap (r : ℕ) (hr : 3 ≤ r) :
    hermSubmodule r →ₗ[ℝ] (Fin (2 * r) → ℝ) :=
  (diffFromZeroMap r hr).comp (diagEvalMap r)

lemma finrank_ker_diagDiffMap_le (r : ℕ) (hr : 3 ≤ r) :
    Module.finrank ℝ (LinearMap.ker (diagDiffMap r hr)) ≤ (r - 1) ^ 2 + 1 := by
  have hrange_diag : 2 * r - 1 ≤ Module.finrank ℝ (LinearMap.range (diagEvalMap r)) := by
    have hcomp_dim : Module.finrank ℝ (LinearMap.range ((diagEvalMap r).comp (frameSpanMapR r))) =
        2 * r - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ((diagEvalMap r).comp (frameSpanMapR r))
      rw [Module.finrank_pi, Fintype.card_fin, ker_diagEval_comp_frameSpanR,
        finrank_ker_frameSpanMapR r hr] at hrn
      omega
    calc
      2 * r - 1 = Module.finrank ℝ (LinearMap.range ((diagEvalMap r).comp (frameSpanMapR r))) :=
            hcomp_dim.symm
      _ ≤ Module.finrank ℝ (LinearMap.range (diagEvalMap r)) :=
            Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  let f : LinearMap.range (diagEvalMap r) →ₗ[ℝ] (Fin (2 * r) → ℝ) :=
    (diffFromZeroMap r hr).comp (LinearMap.range (diagEvalMap r)).subtype
  have hker_f_le : Module.finrank ℝ (LinearMap.ker f) ≤ 1 := by
    have hsub : (LinearMap.ker f).map (LinearMap.range (diagEvalMap r)).subtype ≤
        Submodule.span ℝ {fun _ : Fin (2 * r) => (1 : ℝ)} := by
      rintro _ ⟨⟨v, hv⟩, hker, rfl⟩
      have hker' : f ⟨v, hv⟩ = 0 := LinearMap.mem_ker.mp (SetLike.mem_coe.mp hker)
      rw [Submodule.mem_span_singleton]
      refine ⟨v ⟨0, by omega⟩, ?_⟩
      ext μ
      have hμ := congrArg (fun g : Fin (2 * r) → ℝ => g μ) hker'
      simp only [f, LinearMap.comp_apply, Submodule.coe_subtype, diffFromZeroMap,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hμ
      simp only [Pi.smul_apply, smul_eq_mul, mul_one, Submodule.coe_subtype]
      linarith
    have hones_ne : (fun _ : Fin (2 * r) => (1 : ℝ)) ≠ 0 := by
      intro h
      have := congrArg (fun g : Fin (2 * r) → ℝ => g ⟨0, by omega⟩) h
      norm_num at this
    calc
      Module.finrank ℝ (LinearMap.ker f)
          = Module.finrank ℝ ((LinearMap.ker f).map (LinearMap.range (diagEvalMap r)).subtype) :=
            (finrank_map_of_injective _ Subtype.val_injective _).symm
      _ ≤ Module.finrank ℝ (Submodule.span ℝ {fun _ : Fin (2 * r) => (1 : ℝ)}) :=
            Submodule.finrank_mono hsub
      _ = 1 := finrank_span_singleton hones_ne
  have hrange_diff_eq : LinearMap.range (diagDiffMap r hr) = LinearMap.range f := by
    ext w
    simp only [diagDiffMap, f, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype]
    constructor
    · rintro ⟨Y, rfl⟩; exact ⟨⟨diagEvalMap r Y, ⟨Y, rfl⟩⟩, rfl⟩
    · rintro ⟨⟨_, ⟨Y, rfl⟩⟩, rfl⟩; exact ⟨Y, rfl⟩
  have hrange_diff_ge : 2 * r - 2 ≤ Module.finrank ℝ (LinearMap.range (diagDiffMap r hr)) := by
    rw [hrange_diff_eq]
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    omega
  have hrn_main := LinearMap.finrank_range_add_finrank_ker (diagDiffMap r hr)
  rw [finrank_hermSubmodule r] at hrn_main
  have halg : r * r - (2 * r - 2) = (r - 1) ^ 2 + 1 := by
    zify [show 2 * r - 2 ≤ r * r by nlinarith, show 2 ≤ 2 * r by omega,
      show 1 ≤ r by omega]
    ring
  omega

/-- Real span of the `6 · 2^(r - 3)` preimage outer products `v_s v_s^*` in `M_r(ℂ)`. -/
noncomputable def liftedYSpan (r : ℕ) : Submodule ℝ (Matrix (Fin r) (Fin r) ℂ) :=
  Submodule.span ℝ (Set.range (liftedYMat r))

lemma liftedYMat_conjTranspose (r : ℕ) (s : Fin 2 × Fin 3 × (Fin (r - 3) → Bool)) :
    (liftedYMat r s)ᴴ = liftedYMat r s := by
  ext a b
  simp [liftedYMat, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

lemma finrank_liftedYSpan_le (r : ℕ) (hr : 3 ≤ r) :
    Module.finrank ℝ (liftedYSpan r) ≤ (r - 1) ^ 2 + 1 := by
  have hsub : liftedYSpan r ≤ (LinearMap.ker (diagDiffMap r hr)).map (hermSubmodule r).subtype := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    refine ⟨⟨liftedYMat r s, liftedYMat_conjTranspose r s⟩, SetLike.mem_coe.mpr ?_, rfl⟩
    rw [LinearMap.mem_ker]
    ext μ
    simp only [diagDiffMap, LinearMap.comp_apply, diffFromZeroMap, diagEvalMap,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    have hdiag_one : ∀ ν : Fin (2 * r),
        (((liftedFrame r)ᴴ * liftedYMat r s * liftedFrame r) ν ν).re = 1 := by
      intro ν
      rw [← liftedAtomMat_eq_frame_conj]
      simp only [liftedAtomMat, Matrix.vecMulVec_apply, Pi.star_apply,
        mul_star_eq_one_of_norm_eq_one (liftedAtomVec_unimodular r hr s ν), Complex.one_re]
    rw [hdiag_one μ, hdiag_one ⟨0, by omega⟩, sub_self]
  calc
    Module.finrank ℝ (liftedYSpan r)
        ≤ Module.finrank ℝ ((LinearMap.ker (diagDiffMap r hr)).map (hermSubmodule r).subtype) :=
          Submodule.finrank_mono hsub
    _ = Module.finrank ℝ (LinearMap.ker (diagDiffMap r hr)) :=
          finrank_map_of_injective _ Subtype.val_injective _
    _ ≤ (r - 1) ^ 2 + 1 := finrank_ker_diagDiffMap_le r hr

/-! ### Section 4: 3-layer lower bound `(r - 1)² + 1 ≤ dim H` and Theorem 3 -/

/-- Projection onto the top-left `3 × 3` seed block. -/
def seedBlockProj (r : ℕ) (hr : 3 ≤ r) :
    Matrix (Fin r) (Fin r) ℂ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℂ where
  toFun := fun M i j => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- Projection onto the `3 × (r - 3)` cross block (indexed by column `k : Fin (r - 3)` and row `i : Fin 3`). -/
def crossBlockProj (r : ℕ) (hr : 3 ≤ r) :
    Matrix (Fin r) (Fin r) ℂ →ₗ[ℝ] (Fin (r - 3) → Fin 3 → ℂ) where
  toFun := fun M k i => M ⟨i.val, by omega⟩ ⟨3 + k.val, by omega⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private def epsAllTrue (m : ℕ) : Fin m → Bool := fun _ => true

private def epsFlip1 {m : ℕ} (k : Fin m) : Fin m → Bool :=
  Function.update (epsAllTrue m) k false

private def epsFlip2 {m : ℕ} (j k : Fin m) : Fin m → Bool :=
  Function.update (epsFlip1 j) k false

private lemma seedIdx5_li :
    LinearIndependent ℝ (fun k : Fin 5 =>
      Matrix.vecMulVec (seedChirp (seedIdx5 k).1 (seedIdx5 k).2)
        (star (seedChirp (seedIdx5 k).1 (seedIdx5 k).2))) :=
  seedSpan5_five_linearIndependent

/-- Layer 1: `5 ≤ finrank ℝ ((liftedYSpan r).map (seedBlockProj r hr))`. -/
private lemma layer1_finrank_ge (r : ℕ) (hr : 3 ≤ r) :
    5 ≤ Module.finrank ℝ ((liftedYSpan r).map (seedBlockProj r hr)) := by
  have hsub : seedSpan5 ≤ (liftedYSpan r).map (seedBlockProj r hr) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨t, j⟩, rfl⟩
    refine ⟨liftedYMat r (t, j, epsAllTrue (r - 3)), Submodule.subset_span ⟨_, rfl⟩, ?_⟩
    ext a b
    change liftedYMat r (t, j, epsAllTrue (r - 3)) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ =
      Matrix.vecMulVec (seedChirp t j) (star (seedChirp t j)) a b
    simp only [liftedYMat, Matrix.vecMulVec_apply, Pi.star_apply,
      liftedPreimage_lt_three r _ ⟨a.val, by omega⟩ a.isLt,
      liftedPreimage_lt_three r _ ⟨b.val, by omega⟩ b.isLt]
  rw [← finrank_seedSpan5]
  exact Submodule.finrank_mono hsub

/-- Layer 2: `5 * (r - 3) ≤ finrank ℝ (((liftedYSpan r) ⊓ ker π₁).map π₂)`. -/
private lemma layer2_finrank_ge (r : ℕ) (hr : 3 ≤ r) :
    5 * (r - 3) ≤ Module.finrank ℝ
      (((liftedYSpan r) ⊓ LinearMap.ker (seedBlockProj r hr)).map (crossBlockProj r hr)) := by
  let gen : Fin (r - 3) × Fin 5 → Matrix (Fin r) (Fin r) ℂ := fun p =>
    let tj := seedIdx5 p.2
    ((2 * liftRad r tj.1 tj.2 p.1)⁻¹ : ℝ) •
      (liftedYMat r (tj.1, tj.2, epsAllTrue (r - 3)) -
       liftedYMat r (tj.1, tj.2, epsFlip1 p.1))
  have hmem_H : ∀ p, gen p ∈ liftedYSpan r := fun p =>
    Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩))
  have hmem_ker1 : ∀ p, gen p ∈ LinearMap.ker (seedBlockProj r hr) := by
    intro p
    rw [LinearMap.mem_ker]
    ext a b
    change gen p ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ = 0
    simp only [gen, real_smul_matrix_eq_complex_smul,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, liftedYMat, Matrix.vecMulVec_apply,
      Pi.star_apply, liftedPreimage_lt_three r _ ⟨a.val, by omega⟩ a.isLt,
      liftedPreimage_lt_three r _ ⟨b.val, by omega⟩ b.isLt, sub_self, mul_zero]
  -- Compute crossBlockProj r hr (gen (k, idx))
  have hcross : ∀ (k ℓ : Fin (r - 3)) (idx : Fin 5) (i : Fin 3),
      crossBlockProj r hr (gen (k, idx)) ℓ i =
        if ℓ = k then
          (-Complex.I) *
            ((Matrix.vecMulVec (seedChirp (seedIdx5 idx).1 (seedIdx5 idx).2)
              (star (seedChirp (seedIdx5 idx).1 (seedIdx5 idx).2))).mulVec
                ![1, (liftParam r k : ℂ), 0] i)
        else 0 := by
    intro k ℓ idx i
    set t := (seedIdx5 idx).1
    set j := (seedIdx5 idx).2
    change gen (k, idx) ⟨i.val, by omega⟩ ⟨3 + ℓ.val, by omega⟩ = _
    simp only [gen, real_smul_matrix_eq_complex_smul,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, liftedYMat, Matrix.vecMulVec_apply,
      Pi.star_apply, liftedPreimage_lt_three r _ ⟨i.val, by omega⟩ i.isLt,
      liftedPreimage_ge_three r hr _ ℓ]
    by_cases hlk : ℓ = k
    · subst hlk
      simp only [↓reduceIte, epsAllTrue, epsFlip1, Function.update_self, Bool.false_eq_true]
      have hrad_ne : (liftRad r t j ℓ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (liftRad_pos r hr t j ℓ))
      have hdiff :
          star (-(liftShift r t j ℓ / 2) + (1 : ℂ) * liftOffset r t j ℓ) -
            star (-(liftShift r t j ℓ / 2) + (-1 : ℂ) * liftOffset r t j ℓ) =
          -2 * Complex.I * (liftRad r t j ℓ : ℂ) * star (liftShift r t j ℓ) := by
        unfold liftOffset liftRad
        simp only [one_mul, neg_mul, star_add, star_neg, star_mul, Complex.star_def,
          Complex.conj_I, Complex.conj_ofReal]
        ring
      have hmulVec :
          (Matrix.vecMulVec (seedChirp t j) (star (seedChirp t j))).mulVec
            ![1, (liftParam r ℓ : ℂ), 0] i =
          seedChirp t j i * star (liftShift r t j ℓ) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecMulVec_apply,
          seedChirp_zero, liftShift]
        ring
      rw [hmulVec]
      have hlhs :
          seedChirp t j i * star (-(liftShift r t j ℓ / 2) + (1 : ℂ) * liftOffset r t j ℓ) -
            seedChirp t j i * star (-(liftShift r t j ℓ / 2) + (-1 : ℂ) * liftOffset r t j ℓ) =
          seedChirp t j i * (-2 * Complex.I * (liftRad r t j ℓ : ℂ) * star (liftShift r t j ℓ)) := by
        rw [← mul_sub, hdiff]
      change (((2 * liftRad r t j ℓ)⁻¹ : ℝ) : ℂ) *
          (seedChirp t j i * star (-(liftShift r t j ℓ / 2) + (1 : ℂ) * liftOffset r t j ℓ) -
            seedChirp t j i * star (-(liftShift r t j ℓ / 2) + (-1 : ℂ) * liftOffset r t j ℓ)) = _
      rw [hlhs]
      push_cast
      field_simp [hrad_ne]
    · simp only [hlk, ↓reduceIte, epsAllTrue, epsFlip1, Function.update_of_ne hlk, sub_self, mul_zero]
  -- Prove linear independence of p ↦ crossBlockProj r hr (gen p)
  have hli : LinearIndependent ℝ (fun p : Fin (r - 3) × Fin 5 => crossBlockProj r hr (gen p)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rintro ⟨k, idx⟩
    -- Evaluate hc at column k
    have hcol :
        ∑ idx' : Fin 5, c (k, idx') •
          ((Matrix.vecMulVec (seedChirp (seedIdx5 idx').1 (seedIdx5 idx').2)
            (star (seedChirp (seedIdx5 idx').1 (seedIdx5 idx').2))).mulVec
              ![1, (liftParam r k : ℂ), 0]) = 0 := by
      ext i
      have hi := congrArg (fun f : Fin (r - 3) → Fin 3 → ℂ => f k i) hc
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, hcross] at hi
      rw [Fintype.sum_prod_type] at hi
      rw [Finset.sum_eq_single k] at hi
      · simp only [↓reduceIte] at hi
        have hI : (-Complex.I) * (∑ idx' : Fin 5, (c (k, idx') : ℂ) *
            ((Matrix.vecMulVec (seedChirp (seedIdx5 idx').1 (seedIdx5 idx').2)
              (star (seedChirp (seedIdx5 idx').1 (seedIdx5 idx').2))).mulVec
                ![1, (liftParam r k : ℂ), 0] i)) = 0 := by
          rw [Finset.mul_sum]
          convert hi using 1
          refine Finset.sum_congr rfl fun idx' _ => ?_
          simp only [Complex.real_smul]; ring
        have hsum0 := (mul_eq_zero.mp hI).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
        simpa [Finset.sum_apply, Pi.smul_apply, Complex.real_smul] using hsum0
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun idx' _ => ?_
        simp [Ne.symm hk']
      · intro hk; exact absurd (Finset.mem_univ k) hk
    -- Pull sum inside mulVec and apply seedSpan5_mulVec_a_injective
    let M : Matrix (Fin 3) (Fin 3) ℂ :=
      ∑ idx' : Fin 5, c (k, idx') •
        Matrix.vecMulVec (seedChirp (seedIdx5 idx').1 (seedIdx5 idx').2)
          (star (seedChirp (seedIdx5 idx').1 (seedIdx5 idx').2))
    have hM_mem : M ∈ seedSpan5 :=
      Submodule.sum_mem _ fun idx' _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨seedIdx5 idx', rfl⟩)
    have hMa : M.mulVec ![1, (liftParam r k : ℂ), 0] = 0 := by
      ext i
      have hi := congrArg (fun v : Fin 3 → ℂ => v i) hcol
      simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul, Pi.zero_apply,
        Matrix.mulVec, dotProduct] at hi
      refine Eq.trans ?_ hi
      simp only [M, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
        Complex.real_smul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hM0 : M = 0 :=
      seedSpan5_mulVec_a_injective (liftParam_pos r hr k) (liftParam_lt_one r hr k) hM_mem hMa
    exact (Fintype.linearIndependent_iff.mp seedIdx5_li) (fun idx' => c (k, idx')) hM0 idx
  have hsub : Submodule.span ℝ (Set.range fun p => crossBlockProj r hr (gen p)) ≤
      ((liftedYSpan r) ⊓ LinearMap.ker (seedBlockProj r hr)).map (crossBlockProj r hr) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨gen p, ⟨hmem_H p, hmem_ker1 p⟩, rfl⟩
  calc
    5 * (r - 3) = Fintype.card (Fin (r - 3) × Fin 5) := by simp [mul_comm]
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range fun p => crossBlockProj r hr (gen p))) :=
          (finrank_span_eq_card hli).symm
    _ ≤ Module.finrank ℝ (((liftedYSpan r) ⊓ LinearMap.ker (seedBlockProj r hr)).map
          (crossBlockProj r hr)) := Submodule.finrank_mono hsub

/-- Ordered strictly increasing pairs `j < k` in `Fin m`. -/
private abbrev PairLT (m : ℕ) := { p : Fin m × Fin m // p.1 < p.2 }

private lemma card_pairLT_mul_two (m : ℕ) : 2 * Fintype.card (PairLT m) = m * (m - 1) := by
  let S_lt : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 < p.2
  let S_gt : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.2 < p.1
  let S_ne : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hcard_lt : Fintype.card (PairLT m) = S_lt.card := Fintype.card_subtype _
  have hdisj : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    exact lt_asymm h1' h2'
  have hunion : S_lt ∪ S_gt = S_ne := by
    ext p
    simp only [S_lt, S_gt, S_ne, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt.symm
  have hgt_eq : S_gt.card = S_lt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp; exact ⟨(p.2, p.1), by simpa [S_lt, S_gt] using hp, rfl⟩
  have hne_card : S_ne.card + m = m * m := by
    let S_eq : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 = p.2
    have hdisj2 : Disjoint S_ne S_eq := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion2 : S_ne ∪ S_eq = Finset.univ := by
      ext p; simp only [S_ne, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have heq_card : S_eq.card = m := by
      have : S_eq = Finset.univ.image (fun i : Fin m => (i, i)) := by
        ext ⟨a, b⟩; simp [S_eq, eq_comm]
      rw [this, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
        Finset.card_univ, Fintype.card_fin]
    have htot := Finset.card_union_of_disjoint hdisj2
    rw [hunion2, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, heq_card] at htot
    exact htot.symm
  have h1 := Finset.card_union_of_disjoint hdisj
  rw [hunion, hgt_eq] at h1
  rw [hcard_lt]
  cases m with
  | zero =>
    have : S_lt.card = 0 := by omega
    simp [this]
  | succ n =>
    simp only [Nat.add_sub_cancel]
    nlinarith

/-- Layer 3: `2 * C(r - 3, 2) ≤ finrank ℝ (H ⊓ ker π₁ ⊓ ker π₂)`. -/
private lemma layer3_finrank_ge (r : ℕ) (hr : 3 ≤ r) :
    2 * Fintype.card (PairLT (r - 3)) ≤
      Module.finrank ℝ ↥((liftedYSpan r) ⊓ LinearMap.ker (seedBlockProj r hr) ⊓
        LinearMap.ker (crossBlockProj r hr)) := by
  -- For b = false use seed (0, 2) [z₁ = 1]; for b = true use seed (0, 0) [z₁ = ζ₃]
  let seedOf : Bool → Fin 2 × Fin 3 := fun b => if b then (0, 0) else (0, 2)
  let gen : PairLT (r - 3) × Bool → Matrix (Fin r) (Fin r) ℂ := fun pb =>
    let tj := seedOf pb.2
    let j := pb.1.1.1
    let k := pb.1.1.2
    liftedYMat r (tj.1, tj.2, epsAllTrue (r - 3)) -
    liftedYMat r (tj.1, tj.2, epsFlip1 j) -
    liftedYMat r (tj.1, tj.2, epsFlip1 k) +
    liftedYMat r (tj.1, tj.2, epsFlip2 j k)
  have hmem_H : ∀ pb, gen pb ∈ liftedYSpan r := fun pb =>
    Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
      (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.subset_span ⟨_, rfl⟩)) (Submodule.subset_span ⟨_, rfl⟩)
  have hmem_ker1 : ∀ pb, gen pb ∈ LinearMap.ker (seedBlockProj r hr) := by
    intro pb
    rw [LinearMap.mem_ker]
    ext a b
    change gen pb ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ = 0
    simp only [gen, Matrix.add_apply, Matrix.sub_apply, liftedYMat, Matrix.vecMulVec_apply,
      Pi.star_apply, liftedPreimage_lt_three r _ ⟨a.val, by omega⟩ a.isLt,
      liftedPreimage_lt_three r _ ⟨b.val, by omega⟩ b.isLt]
    ring
  have hmem_ker2 : ∀ pb, gen pb ∈ LinearMap.ker (crossBlockProj r hr) := by
    rintro ⟨⟨⟨j, k⟩, hjk_lt⟩, b⟩
    rw [LinearMap.mem_ker]
    ext ℓ i
    have hjk : j ≠ k := ne_of_lt hjk_lt
    change gen (⟨(j, k), hjk_lt⟩, b) ⟨i.val, by omega⟩ ⟨3 + ℓ.val, by omega⟩ = 0
    simp only [gen, Matrix.add_apply, Matrix.sub_apply, liftedYMat, Matrix.vecMulVec_apply,
      Pi.star_apply, liftedPreimage_lt_three r _ ⟨i.val, by omega⟩ i.isLt,
      liftedPreimage_ge_three r hr _ ℓ]
    by_cases hlj : ℓ = j
    · subst hlj
      simp only [epsAllTrue, epsFlip1, epsFlip2, Function.update_self, Function.update_of_ne hjk,
        Bool.false_eq_true, ↓reduceIte]
      ring
    · by_cases hlk : ℓ = k
      · subst hlk
        simp only [epsAllTrue, epsFlip1, epsFlip2, Function.update_self,
          Function.update_of_ne (Ne.symm hjk), Bool.false_eq_true, ↓reduceIte]
        ring
      · simp only [epsAllTrue, epsFlip1, epsFlip2, Function.update_of_ne hlj,
          Function.update_of_ne hlk, ↓reduceIte]
        ring
  -- Evaluate entry (3 + a, 3 + b) for a < b
  have hentry : ∀ (p q : PairLT (r - 3)) (b : Bool),
      gen (p, b) ⟨3 + q.1.1.val, by omega⟩ ⟨3 + q.1.2.val, by omega⟩ =
        if q = p then
          4 * liftOffset r (seedOf b).1 (seedOf b).2 p.1.1 *
            star (liftOffset r (seedOf b).1 (seedOf b).2 p.1.2)
        else 0 := by
    rintro ⟨⟨j, k⟩, hjk_lt⟩ ⟨⟨a, c⟩, hac_lt⟩ b
    have hjk : j ≠ k := ne_of_lt hjk_lt
    have hac : a ≠ c := ne_of_lt hac_lt
    simp only [gen, Matrix.add_apply, Matrix.sub_apply, liftedYMat, Matrix.vecMulVec_apply,
      Pi.star_apply, liftedPreimage_ge_three r hr _ a, liftedPreimage_ge_three r hr _ c]
    by_cases hqp : (⟨(a, c), hac_lt⟩ : PairLT (r - 3)) = ⟨(j, k), hjk_lt⟩
    · have hpair : (a, c) = (j, k) := congrArg Subtype.val hqp
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      simp only [↓reduceIte, epsAllTrue, epsFlip1, epsFlip2, Function.update_self,
        Function.update_of_ne hjk, Function.update_of_ne (Ne.symm hjk), Bool.false_eq_true,
        one_mul, neg_mul, star_add, star_neg]
      ring
    · simp only [hqp, ↓reduceIte]
      have hcases : (a ≠ j ∧ a ≠ k) ∨ (c ≠ j ∧ c ≠ k) ∨ (a = k ∧ c = j) := by
        by_cases haj : a = j
        · by_cases hck : c = k
          · exfalso; apply hqp; apply Subtype.ext; exact Prod.ext haj hck
          · have hcj : c ≠ j := haj ▸ hac.symm
            exact Or.inr (Or.inl ⟨hcj, hck⟩)
        · by_cases hak : a = k
          · by_cases hcj : c = j
            · exact Or.inr (Or.inr ⟨hak, hcj⟩)
            · have hck : c ≠ k := hak ▸ hac.symm
              exact Or.inr (Or.inl ⟨hcj, hck⟩)
          · exact Or.inl ⟨haj, hak⟩
      rcases hcases with ⟨haj, hak⟩ | ⟨hcj, hck⟩ | ⟨hak, hcj⟩
      · -- a ∉ {j, k}: a-factor is identical in all 4 terms
        have h1 : epsFlip1 j a = true := by simp [epsFlip1, epsAllTrue, haj]
        have h2 : epsFlip1 k a = true := by simp [epsFlip1, epsAllTrue, hak]
        have h3 : epsFlip2 j k a = true := by simp [epsFlip2, epsFlip1, epsAllTrue, haj, hak]
        simp only [epsAllTrue, h1, h2, h3, ↓reduceIte]
        by_cases hcj : c = j
        · subst hcj
          simp only [epsFlip1, epsFlip2, epsAllTrue, Function.update_self,
            Function.update_of_ne hjk, Bool.false_eq_true, ↓reduceIte]
          ring
        · by_cases hck : c = k
          · subst hck
            simp only [epsFlip1, epsFlip2, epsAllTrue, Function.update_self,
              Function.update_of_ne (Ne.symm hjk), Bool.false_eq_true, ↓reduceIte]
            ring
          · simp only [epsFlip1, epsFlip2, epsAllTrue, Function.update_of_ne hcj,
              Function.update_of_ne hck, ↓reduceIte]
            ring
      · -- c ∉ {j, k}: c-factor is identical in all 4 terms
        have h1 : epsFlip1 j c = true := by simp [epsFlip1, epsAllTrue, hcj]
        have h2 : epsFlip1 k c = true := by simp [epsFlip1, epsAllTrue, hck]
        have h3 : epsFlip2 j k c = true := by simp [epsFlip2, epsFlip1, epsAllTrue, hcj, hck]
        simp only [epsAllTrue, h1, h2, h3, ↓reduceIte]
        by_cases haj : a = j
        · subst haj
          simp only [epsFlip1, epsFlip2, epsAllTrue, Function.update_self,
            Function.update_of_ne hjk, Bool.false_eq_true, ↓reduceIte]
          ring
        · by_cases hak : a = k
          · subst hak
            simp only [epsFlip1, epsFlip2, epsAllTrue, Function.update_self,
              Function.update_of_ne (Ne.symm hjk), Bool.false_eq_true, ↓reduceIte]
            ring
          · simp only [epsFlip1, epsFlip2, epsAllTrue, Function.update_of_ne haj,
              Function.update_of_ne hak, ↓reduceIte]
            ring
      · -- a = k and c = j contradicts a < c and j < k!
        exfalso
        have h1 : a < c := hac_lt
        rw [hak, hcj] at h1
        exact lt_asymm h1 hjk_lt
  -- Prove linear independence of gen over ℝ
  have hli : LinearIndependent ℝ gen := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum
    rintro ⟨p, b⟩
    have hp := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ =>
      M ⟨3 + p.1.1.val, by omega⟩ ⟨3 + p.1.2.val, by omega⟩) hsum
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Matrix.zero_apply] at hp
    rw [Fintype.sum_prod_type] at hp
    rw [Finset.sum_eq_single p] at hp
    · simp only [Fintype.sum_bool, hentry, ↓reduceIte] at hp
      -- Simplify 4 * liftOffset(j) * star(liftOffset(k)) = 4 * rad_j * rad_k * L_j * star L_k
      have hprod : ∀ (t : Fin 2) (j0 : Fin 3),
          4 * liftOffset r t j0 p.1.1 * star (liftOffset r t j0 p.1.2) =
            ((4 * liftRad r t j0 p.1.1 * liftRad r t j0 p.1.2 : ℝ) : ℂ) *
              (liftShift r t j0 p.1.1 * star (liftShift r t j0 p.1.2)) := by
        intro t j0
        unfold liftOffset liftRad
        simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
          Complex.ofReal_mul]
        rw [← Complex.star_def]
        have hI2 : Complex.I * (-Complex.I) = 1 := by simp [Complex.I_mul_I]
        push_cast
        linear_combination
          (4 * (Real.sqrt ((Complex.normSq (liftShift r t j0 p.1.1))⁻¹ - 1 / 4) : ℂ) *
            (Real.sqrt ((Complex.normSq (liftShift r t j0 p.1.2))⁻¹ - 1 / 4) : ℂ) *
            (liftShift r t j0 p.1.1 * star (liftShift r t j0 p.1.2))) * hI2
      rw [hprod, hprod] at hp
      rcases seedChirp_vals with ⟨v00, _, v02, _, _, _⟩
      -- For b = false: seed (0, 2) has z₁ = 1, so L_j * star L_k = (1 + t_j)(1 + t_k) ∈ ℝ_{>0}
      have hfalse_val :
          liftShift r (seedOf false).1 (seedOf false).2 p.1.1 *
            star (liftShift r (seedOf false).1 (seedOf false).2 p.1.2) =
          (((1 + liftParam r p.1.1) * (1 + liftParam r p.1.2) : ℝ) : ℂ) := by
        simp only [seedOf, Bool.false_eq_true, ↓reduceIte, liftShift, v02.1, mul_one,
          star_add, star_one, Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      -- For b = true: seed (0, 0) has z₁ = ζ₃, so Im(L_j * star L_k) = (t_j - t_k) * Im(ζ₃) ≠ 0
      have htrue_im :
          (liftShift r (seedOf true).1 (seedOf true).2 p.1.1 *
            star (liftShift r (seedOf true).1 (seedOf true).2 p.1.2)).im =
          (liftParam r p.1.1 - liftParam r p.1.2) * zeta3.im := by
        simp only [seedOf, ↓reduceIte, liftShift, v00.1, star_add, star_one, star_mul,
          Complex.star_def, Complex.conj_ofReal]
        have hmul :
            (1 + (liftParam r p.1.1 : ℂ) * zeta3) *
              (1 + (starRingEnd ℂ) zeta3 * (liftParam r p.1.2 : ℂ)) =
            (1 + ((liftParam r p.1.1 * liftParam r p.1.2 : ℝ) : ℂ)) +
              (liftParam r p.1.1 : ℂ) * zeta3 + (liftParam r p.1.2 : ℂ) * (starRingEnd ℂ) zeta3 := by
          have hz : zeta3 * (starRingEnd ℂ) zeta3 = 1 := by
            rw [← Complex.star_def]; exact mul_star_eq_one_of_norm_eq_one zeta3_norm
          push_cast
          linear_combination (liftParam r p.1.1 : ℂ) * (liftParam r p.1.2 : ℂ) * hz
        rw [hmul]
        simp only [Complex.add_im, Complex.one_im, Complex.ofReal_im, add_zero, zero_add,
          Complex.mul_im, Complex.ofReal_re, zero_mul, Complex.conj_im]
        ring
      have hrad_f_pos : 0 < 4 * liftRad r (seedOf false).1 (seedOf false).2 p.1.1 *
          liftRad r (seedOf false).1 (seedOf false).2 p.1.2 := by
        have h1 := liftRad_pos r hr (seedOf false).1 (seedOf false).2 p.1.1
        have h2 := liftRad_pos r hr (seedOf false).1 (seedOf false).2 p.1.2
        positivity
      have hrad_t_pos : 0 < 4 * liftRad r (seedOf true).1 (seedOf true).2 p.1.1 *
          liftRad r (seedOf true).1 (seedOf true).2 p.1.2 := by
        have h1 := liftRad_pos r hr (seedOf true).1 (seedOf true).2 p.1.1
        have h2 := liftRad_pos r hr (seedOf true).1 (seedOf true).2 p.1.2
        positivity
      have hcoeff_true : coeff (p, true) = 0 := by
        have him := congrArg Complex.im hp
        rw [hfalse_val] at him
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, mul_zero, Complex.zero_im, htrue_im] at him
        have hlt_t : liftParam r p.1.1 < liftParam r p.1.2 := liftParam_lt_of_lt hr p.2
        have hdiff_ne : liftParam r p.1.1 - liftParam r p.1.2 ≠ 0 := by linarith
        have hfac_ne : (4 * liftRad r (seedOf true).1 (seedOf true).2 p.1.1 *
            liftRad r (seedOf true).1 (seedOf true).2 p.1.2) *
            ((liftParam r p.1.1 - liftParam r p.1.2) * zeta3.im) ≠ 0 :=
          mul_ne_zero (ne_of_gt hrad_t_pos) (mul_ne_zero hdiff_ne (ne_of_gt zeta3_im_pos))
        have hmul0 : coeff (p, true) *
            ((4 * liftRad r (seedOf true).1 (seedOf true).2 p.1.1 *
              liftRad r (seedOf true).1 (seedOf true).2 p.1.2) *
              ((liftParam r p.1.1 - liftParam r p.1.2) * zeta3.im)) = 0 := by
          linarith
        exact (mul_eq_zero.mp hmul0).resolve_right hfac_ne
      have hcoeff_false : coeff (p, false) = 0 := by
        rw [hcoeff_true, Complex.ofReal_zero, zero_mul, zero_add, hfalse_val] at hp
        have hre := congrArg Complex.re hp
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          Complex.zero_re] at hre
        have hp1 : 0 < 1 + liftParam r p.1.1 := by linarith [liftParam_pos r hr p.1.1]
        have hp2 : 0 < 1 + liftParam r p.1.2 := by linarith [liftParam_pos r hr p.1.2]
        have hfac_pos : 0 < (4 * liftRad r (seedOf false).1 (seedOf false).2 p.1.1 *
            liftRad r (seedOf false).1 (seedOf false).2 p.1.2) *
            ((1 + liftParam r p.1.1) * (1 + liftParam r p.1.2)) := by positivity
        nlinarith
      cases b
      · exact hcoeff_false
      · exact hcoeff_true
    · intro p' _ hp'
      refine Finset.sum_eq_zero fun b' _ => ?_
      simp [hentry, Ne.symm hp']
    · intro hp_mem; exact absurd (Finset.mem_univ p) hp_mem
  have hsub : Submodule.span ℝ (Set.range gen) ≤
      (liftedYSpan r) ⊓ LinearMap.ker (seedBlockProj r hr) ⊓ LinearMap.ker (crossBlockProj r hr) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨pb, rfl⟩
    exact ⟨⟨hmem_H pb, hmem_ker1 pb⟩, hmem_ker2 pb⟩
  calc
    2 * Fintype.card (PairLT (r - 3)) = Fintype.card (PairLT (r - 3) × Bool) := by
      simp [mul_comm]
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range gen)) := (finrank_span_eq_card hli).symm
    _ ≤ Module.finrank ℝ ↥((liftedYSpan r) ⊓ LinearMap.ker (seedBlockProj r hr) ⊓
          LinearMap.ker (crossBlockProj r hr)) := Submodule.finrank_mono hsub

lemma finrank_liftedYSpan_eq (r : ℕ) (hr : 3 ≤ r) :
    Module.finrank ℝ (liftedYSpan r) = (r - 1) ^ 2 + 1 := by
  have hub := finrank_liftedYSpan_le r hr
  -- Rank-nullity on π₁ restricted to liftedYSpan r
  let H := liftedYSpan r
  let π₁ := seedBlockProj r hr
  let π₂ := crossBlockProj r hr
  have hrn1 : Module.finrank ℝ (H.map π₁) + Module.finrank ℝ ↥(H ⊓ LinearMap.ker π₁) =
      Module.finrank ℝ H := by
    have h := LinearMap.finrank_range_add_finrank_ker (π₁.domRestrict H)
    have hrng : LinearMap.range (π₁.domRestrict H) = H.map π₁ := by
      ext x; simp [Submodule.mem_map]
    have hker : Module.finrank ℝ (LinearMap.ker (π₁.domRestrict H)) =
        Module.finrank ℝ ↥(H ⊓ LinearMap.ker π₁) := by
      have heq : (LinearMap.ker (π₁.domRestrict H)).map H.subtype = H ⊓ LinearMap.ker π₁ := by
        ext x
        simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
          Submodule.coe_subtype, Submodule.mem_inf]
        constructor
        · rintro ⟨⟨y, hy⟩, hker, rfl⟩; exact ⟨hy, hker⟩
        · rintro ⟨hy, hker⟩; exact ⟨⟨x, hy⟩, hker, rfl⟩
      rw [← heq]
      exact (finrank_map_of_injective _ Subtype.val_injective _).symm
    rw [hrng, hker] at h
    exact h
  let H1 := H ⊓ LinearMap.ker π₁
  have hrn2 : Module.finrank ℝ (H1.map π₂) + Module.finrank ℝ ↥(H1 ⊓ LinearMap.ker π₂) =
      Module.finrank ℝ H1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (π₂.domRestrict H1)
    have hrng : LinearMap.range (π₂.domRestrict H1) = H1.map π₂ := by
      ext x; simp [Submodule.mem_map]
    have hker : Module.finrank ℝ (LinearMap.ker (π₂.domRestrict H1)) =
        Module.finrank ℝ ↥(H1 ⊓ LinearMap.ker π₂) := by
      have heq : (LinearMap.ker (π₂.domRestrict H1)).map H1.subtype = H1 ⊓ LinearMap.ker π₂ := by
        ext x
        simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
          Submodule.coe_subtype, Submodule.mem_inf]
        constructor
        · rintro ⟨⟨y, hy⟩, hker, rfl⟩; exact ⟨hy, hker⟩
        · rintro ⟨hy, hker⟩; exact ⟨⟨x, hy⟩, hker, rfl⟩
      rw [← heq]
      exact (finrank_map_of_injective _ Subtype.val_injective _).symm
    rw [hrng, hker] at h
    exact h
  have h1 := layer1_finrank_ge r hr
  have h2 := layer2_finrank_ge r hr
  have h3 := layer3_finrank_ge r hr
  have hpair := card_pairLT_mul_two (r - 3)
  have halg : 5 + 5 * (r - 3) + (r - 3) * (r - 3 - 1) = (r - 1) ^ 2 + 1 := by
    rcases eq_or_lt_of_le hr with rfl | hgt
    · norm_num
    · zify [show 3 ≤ r by omega, show 1 ≤ r - 3 by omega, show 1 ≤ r by omega]
      ring
  have hlb : (r - 1) ^ 2 + 1 ≤ Module.finrank ℝ H := by
    dsimp [H, H1, π₁, π₂] at hrn1 hrn2 h1 h2 h3 ⊢
    omega
  exact le_antisymm hub hlb

/-- Theorem 3 (Exact real span dimension — proved unconditionally for every `r ≥ 3`):
The real linear span of the `6 · 2^(r - 3)` rank-1 correlation atoms `liftedAtomMat r s`
has exact real dimension `(r - 1)² + 1`. -/
theorem lifted_span_finrank_eq (r : ℕ) (hr : 3 ≤ r) :
    Module.finrank ℝ
      (Submodule.span ℝ
        (Set.range fun s : Fin 2 × Fin 3 × (Fin (r - 3) → Bool) =>
          liftedAtomMat r s)) = (r - 1) ^ 2 + 1 := by
  have hmap :
      (liftedYSpan r).map (liftedFrameConjLin r) =
        Submodule.span ℝ
          (Set.range fun s : Fin 2 × Fin 3 × (Fin (r - 3) → Bool) => liftedAtomMat r s) := by
    rw [liftedYSpan, Submodule.map_span, ← Set.range_comp]
    congr 1
    ext M
    simp only [Set.mem_range, Function.comp_apply, liftedFrameConjLin, LinearMap.coe_mk,
      AddHom.coe_mk, liftedAtomMat_eq_frame_conj]
  rw [← hmap, finrank_map_of_injective _ (liftedFrameConjLin_injective r),
    finrank_liftedYSpan_eq r hr]

/-! ### Section 5: Preimage spanning, `ker T^*` localization, and Theorem 4 (Matrix Ranks) -/

/-- Weighted preimage matrix `Y_w = ∑_s w_s v_s v_s^* ∈ M_r(ℂ)`. -/
noncomputable def liftedYChannel (r : ℕ)
    (w : Fin 2 × Fin 3 × (Fin (r - 3) → Bool) → ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  ∑ s : Fin 2 × Fin 3 × (Fin (r - 3) → Bool), (w s : ℂ) • liftedYMat r s

lemma liftedChannelMatrix_eq_frame_conj (r : ℕ)
    (w : Fin 2 × Fin 3 × (Fin (r - 3) → Bool) → ℝ) :
    liftedChannelMatrix r w = (liftedFrame r)ᴴ * liftedYChannel r w * liftedFrame r := by
  unfold liftedChannelMatrix liftedYChannel
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [liftedAtomMat_eq_frame_conj]

lemma liftedYChannel_conjTranspose (r : ℕ)
    (w : Fin 2 × Fin 3 × (Fin (r - 3) → Bool) → ℝ) :
    (liftedYChannel r w)ᴴ = liftedYChannel r w := by
  unfold liftedYChannel
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, liftedYMat_conjTranspose]

/-- The `6 · 2^(r - 3)` preimages `liftedPreimage r s` span `ℂ^r`: any vector orthogonal to
all of them is identically zero. -/
lemma liftedPreimage_orth_zero (r : ℕ) (hr : 3 ≤ r) (v : Fin r → ℂ)
    (horth : ∀ s : Fin 2 × Fin 3 × (Fin (r - 3) → Bool),
      ∑ i : Fin r, star (liftedPreimage r s i) * v i = 0) :
    v = 0 := by
  -- Step 1: v (3 + k) = 0 by subtracting ε₀ and flip₁ k for seed (0, 0)
  have hvk0 : ∀ k : Fin (r - 3), v ⟨3 + k.val, by omega⟩ = 0 := by
    intro k
    have hdiff :
        ∑ i : Fin r,
            (star (liftedPreimage r (0, 0, epsAllTrue (r - 3)) i) -
             star (liftedPreimage r (0, 0, epsFlip1 k) i)) * v i = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, horth, sub_self]
    rw [Finset.sum_eq_single ⟨3 + k.val, by omega⟩] at hdiff
    · rw [liftedPreimage_ge_three r hr _ k, liftedPreimage_ge_three r hr _ k] at hdiff
      simp only [epsAllTrue, epsFlip1, Function.update_self, Bool.false_eq_true, ↓reduceIte,
        one_mul, neg_mul, star_add, star_neg] at hdiff
      have hfac : (2 * star (liftOffset r 0 0 k)) * v ⟨3 + k.val, by omega⟩ = 0 := by
        linear_combination hdiff
      have hne : 2 * star (liftOffset r 0 0 k) ≠ 0 :=
        mul_ne_zero two_ne_zero (star_ne_zero.mpr (liftOffset_ne_zero r hr 0 0 k))
      exact (mul_eq_zero.mp hfac).resolve_left hne
    · intro i _ hi
      by_cases h3 : i.val < 3
      · rw [liftedPreimage_lt_three r _ i h3, liftedPreimage_lt_three r _ i h3, sub_self, zero_mul]
      · let k' : Fin (r - 3) := ⟨i.val - 3, by omega⟩
        have hidx : i = ⟨3 + k'.val, by omega⟩ := by ext; dsimp [k']; omega
        have hne : k' ≠ k := fun h => hi (by
          apply Fin.ext
          have hv : k'.val = k.val := congrArg Fin.val h
          have hi' : i.val = 3 + k'.val := congrArg Fin.val hidx
          change i.val = 3 + k.val
          omega)
        rw [hidx, liftedPreimage_ge_three r hr _ k', liftedPreimage_ge_three r hr _ k']
        simp [epsAllTrue, epsFlip1, Function.update_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Step 2: v a = 0 for a < 3 using ∑ j, seedChirp 0 j ⊗ (seedChirp 0 j)^* = 3 I₃
  have hva0 : ∀ a : Fin 3, v ⟨a.val, by omega⟩ = 0 := by
    have hdot3 : ∀ j : Fin 3,
        ∑ b : Fin 3, star (seedChirp 0 j b) * v ⟨b.val, by omega⟩ = 0 := by
      intro j
      have h := horth (0, j, epsAllTrue (r - 3))
      let emb : Fin 3 ↪ Fin r :=
        ⟨fun b => ⟨b.val, by omega⟩, fun x y hxy => Fin.ext (congrArg (Fin.val : Fin r → ℕ) hxy)⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))] at h
      · rw [Finset.sum_map] at h
        refine (Finset.sum_congr rfl fun b _ => ?_).symm.trans h
        change star (liftedPreimage r (0, j, epsAllTrue (r - 3)) ⟨b.val, by omega⟩) *
            v ⟨b.val, by omega⟩ =
          star (seedChirp 0 j b) * v ⟨b.val, by omega⟩
        rw [liftedPreimage_lt_three r _ ⟨b.val, by omega⟩ b.isLt]
      · intro i _ hi
        have hge : ¬ i.val < 3 := by
          intro hlt
          exact hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
        let k : Fin (r - 3) := ⟨i.val - 3, by omega⟩
        have hidx : i = ⟨3 + k.val, by omega⟩ := by ext; dsimp [k]; omega
        rw [hidx, hvk0 k, mul_zero]
    intro a
    have hrec : (3 : ℂ) * v ⟨a.val, by omega⟩ =
        ∑ j : Fin 3, seedChirp 0 j a * (∑ b : Fin 3, star (seedChirp 0 j b) * v ⟨b.val, by omega⟩) := by
      symm
      calc
        ∑ j : Fin 3, seedChirp 0 j a * (∑ b : Fin 3, star (seedChirp 0 j b) * v ⟨b.val, by omega⟩)
            = ∑ b : Fin 3, (∑ j : Fin 3, seedChirp 0 j a * star (seedChirp 0 j b)) *
                v ⟨b.val, by omega⟩ := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ b : Fin 3, (if a = b then (3 : ℂ) else 0) * v ⟨b.val, by omega⟩ := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M a b) (sum_seedChirp_outer 0)
              simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
                Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
              rw [h]
              by_cases hab : a = b <;> simp [hab]
        _ = (3 : ℂ) * v ⟨a.val, by omega⟩ := by
              rw [Finset.sum_eq_single a]
              · simp
              · intro b _ hba; simp [hba.symm]
              · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hdot3, mul_zero, Finset.sum_const_zero] at hrec
    exact (mul_eq_zero.mp hrec).resolve_left (by norm_num)
  ext i
  by_cases h3 : i.val < 3
  · exact hva0 ⟨i.val, h3⟩
  · let k : Fin (r - 3) := ⟨i.val - 3, by omega⟩
    have hidx : i = ⟨3 + k.val, by omega⟩ := by ext; dsimp [k]; omega
    rw [hidx]; exact hvk0 k

lemma liftedYChannel_mulVec_injective (r : ℕ) (hr : 3 ≤ r)
    (w : Fin 2 × Fin 3 × (Fin (r - 3) → Bool) → ℝ)
    (hw_pos : ∀ s, 0 < w s) :
    Function.Injective (liftedYChannel r w).mulVecLin := by
  have hker : LinearMap.ker (liftedYChannel r w).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hq0 : (∑ a : Fin r, star (v a) * (liftedYChannel r w).mulVec v a).re = 0 := by
      have : (liftedYChannel r w).mulVec v = 0 := hv
      simp [this]
    have hq_exp :
        (∑ a : Fin r, star (v a) * (liftedYChannel r w).mulVec v a).re =
          ∑ s : Fin 2 × Fin 3 × (Fin (r - 3) → Bool),
            w s * Complex.normSq (∑ b : Fin r, star (liftedPreimage r s b) * v b) := by
      have hC :
          ∑ a : Fin r, star (v a) * (liftedYChannel r w).mulVec v a =
            ∑ s : Fin 2 × Fin 3 × (Fin (r - 3) → Bool), (w s : ℂ) *
              (star (∑ b : Fin r, star (liftedPreimage r s b) * v b) *
                (∑ b : Fin r, star (liftedPreimage r s b) * v b)) := by
        simp only [liftedYChannel, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, liftedYMat, Matrix.vecMulVec_apply, Pi.star_apply]
        calc
          ∑ a : Fin r, star (v a) *
              ∑ b : Fin r,
                (∑ s, (w s : ℂ) * (liftedPreimage r s a * star (liftedPreimage r s b))) * v b
              = ∑ a : Fin r, ∑ b : Fin r, ∑ s,
                  (w s : ℂ) * ((star (v a) * liftedPreimage r s a) *
                    (star (liftedPreimage r s b) * v b)) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => by ring
          _ = ∑ s, ∑ a : Fin r, ∑ b : Fin r,
                (w s : ℂ) * ((star (v a) * liftedPreimage r s a) *
                  (star (liftedPreimage r s b) * v b)) := by
                calc
                  _ = ∑ a : Fin r, ∑ s, ∑ b : Fin r, _ := by
                        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
                  _ = ∑ s, ∑ a : Fin r, ∑ b : Fin r, _ := Finset.sum_comm
          _ = _ := by
                refine Finset.sum_congr rfl fun s _ => ?_
                have hpull :
                    ∑ a : Fin r, ∑ b : Fin r,
                        (w s : ℂ) * ((star (v a) * liftedPreimage r s a) *
                          (star (liftedPreimage r s b) * v b)) =
                      (w s : ℂ) * ∑ a : Fin r, ∑ b : Fin r,
                        ((star (v a) * liftedPreimage r s a) *
                          (star (liftedPreimage r s b) * v b)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
                rw [hpull]
                congr 1
                rw [star_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => ?_
                simp only [star_mul, star_star]
      rw [hC, Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [star_mul_self_eq_normSq, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hq_exp] at hq0
    apply liftedPreimage_orth_zero r hr v
    intro s
    have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun s' _ =>
      mul_nonneg (le_of_lt (hw_pos s')) (Complex.normSq_nonneg _))).mp hq0 s (Finset.mem_univ s)
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (ne_of_gt (hw_pos s)))
  exact LinearMap.ker_eq_bot.mp hker

lemma liftedChannelMatrix_isCorrelation (r : ℕ) (hr : 3 ≤ r)
    (w : Fin 2 × Fin 3 × (Fin (r - 3) → Bool) → ℝ)
    (hw_nonneg : ∀ s, 0 ≤ w s)
    (hw_sum : ∑ s, w s = 1) :
    IsCorrelationMatrix (liftedChannelMatrix r w) := by
  let S := Fin 2 × Fin 3 × (Fin (r - 3) → Bool)
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  have heq :
      liftedChannelMatrix r w =
        ∑ a : Fin (Fintype.card S),
          (w (e a) : ℂ) • Matrix.vecMulVec (liftedAtomVec r (e a)) (star (liftedAtomVec r (e a))) := by
    unfold liftedChannelMatrix liftedAtomMat
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  rw [heq]
  apply isCorrelationMatrix_of_toroidal
  · intro a; exact hw_nonneg (e a)
  · rw [← hw_sum]; exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  · intro a μ; exact liftedAtomVec_unimodular r hr (e a) μ

lemma liftedChannelMatrix_rank_eq (r : ℕ) (hr : 3 ≤ r)
    (w : Fin 2 × Fin 3 × (Fin (r - 3) → Bool) → ℝ)
    (hw_pos : ∀ s, 0 < w s) :
    (liftedChannelMatrix r w).rank = r := by
  rw [Matrix.rank, liftedChannelMatrix_eq_frame_conj]
  have hle : Module.finrank ℂ
      (LinearMap.range ((liftedFrame r)ᴴ * liftedYChannel r w * liftedFrame r).mulVecLin) ≤ r := by
    have hcomp :
        ((liftedFrame r)ᴴ * liftedYChannel r w * liftedFrame r).mulVecLin =
          (liftedFrame r)ᴴ.mulVecLin.comp (liftedYChannel r w * liftedFrame r).mulVecLin := by
      ext v i; simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hcomp]
    calc
      Module.finrank ℂ (LinearMap.range ((liftedFrame r)ᴴ.mulVecLin.comp _))
          ≤ Module.finrank ℂ (LinearMap.range (liftedFrame r)ᴴ.mulVecLin) :=
            Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
      _ ≤ Module.finrank ℂ (Fin r → ℂ) := LinearMap.finrank_range_le _
      _ = r := by simp
  have hge : r ≤ Module.finrank ℂ
      (LinearMap.range ((liftedFrame r)ᴴ * liftedYChannel r w * liftedFrame r).mulVecLin) := by
    let ι : (Fin r → ℂ) →ₗ[ℂ] (Fin (2 * r) → ℂ) :=
      { toFun := fun v m => if h : m.val < r then v ⟨m.val, h⟩ else 0
        map_add' := fun u v => by ext m; simp only [Pi.add_apply]; by_cases h : m.val < r <;> simp [h]
        map_smul' := fun c v => by
          ext m; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          by_cases h : m.val < r <;> simp [h] }
    let π : (Fin (2 * r) → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
      { toFun := fun x z => x ⟨z.val, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hcomp : π.comp (((liftedFrame r)ᴴ * liftedYChannel r w * liftedFrame r).mulVecLin.comp ι) =
        (liftedYChannel r w).mulVecLin := by
      apply LinearMap.ext; intro v; funext a
      simp only [LinearMap.comp_apply, π, ι, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      rw [← Fintype.sum_equiv (finSplitEquiv r) _ _ (fun _ => rfl), Fintype.sum_sum_type]
      dsimp [finSplitEquiv]
      have h1 :
          (∑ b : Fin r,
            ((liftedFrame r)ᴴ * liftedYChannel r w * liftedFrame r) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ *
              (if h : b.val < r then v ⟨b.val, h⟩ else 0)) =
            ∑ b : Fin r, liftedYChannel r w a b * v b :=
        Finset.sum_congr rfl fun b _ => by simp [b.isLt, liftedFrame_conj_topLeft]
      have h2 :
          (∑ k : Fin r,
            ((liftedFrame r)ᴴ * liftedYChannel r w * liftedFrame r) ⟨a.val, by omega⟩ ⟨r + k.val, by omega⟩ *
              (if h : r + k.val < r then v ⟨r + k.val, h⟩ else 0)) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have hnot : ¬ r + k.val < r := by omega
          simp only [hnot, ↓reduceDIte, mul_zero]
      exact (congrArg₂ (· + ·) h1 h2).trans (add_zero _)
    have hinj : Function.Injective (((liftedFrame r)ᴴ * liftedYChannel r w * liftedFrame r).mulVecLin.comp ι) := by
      intro u v huv
      apply liftedYChannel_mulVec_injective r hr w hw_pos
      have h1 := congrArg π huv
      change (π.comp (((liftedFrame r)ᴴ * liftedYChannel r w * liftedFrame r).mulVecLin.comp ι)) u =
        (π.comp (((liftedFrame r)ᴴ * liftedYChannel r w * liftedFrame r).mulVecLin.comp ι)) v at h1
      rwa [hcomp] at h1
    calc
      r = Module.finrank ℂ (Fin r → ℂ) := by simp
      _ = Module.finrank ℂ
            (LinearMap.range (((liftedFrame r)ᴴ * liftedYChannel r w * liftedFrame r).mulVecLin.comp ι)) :=
            (LinearMap.finrank_range_of_inj hinj).symm
      _ ≤ Module.finrank ℂ
            (LinearMap.range ((liftedFrame r)ᴴ * liftedYChannel r w * liftedFrame r).mulVecLin) :=
            Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  omega

lemma liftedChannelMatrix_opSys_rank_eq (r : ℕ) (hr : 3 ≤ r)
    (w : Fin 2 × Fin 3 × (Fin (r - 3) → Bool) → ℝ)
    (hw_pos : ∀ s, 0 < w s) :
    (hadamard (liftedChannelMatrix r w) ((liftedChannelMatrix r w).map star)).rank = 2 * r - 1 := by
  set B := liftedChannelMatrix r w
  set Y := liftedYChannel r w
  have hBY : B = (liftedFrame r)ᴴ * Y * liftedFrame r := liftedChannelMatrix_eq_frame_conj r w
  have hYH : Yᴴ = Y := liftedYChannel_conjTranspose r w
  have hBH : Bᴴ = B := by
    rw [hBY, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hYH, Matrix.mul_assoc]
  have hBstar : ∀ m n : Fin (2 * r), star (B m n) = B n m := by
    intro m n
    have := congrArg (fun M : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ => M n m) hBH
    simpa [Matrix.conjTranspose_apply] using this
  have htrace_mulVec : ∀ (c : Fin (2 * r) → ℂ) (m : Fin (2 * r)),
      (hadamard B (B.map star)).mulVec c m =
        Matrix.trace (rowProj r m * Y * frameSpanMapC r c * Y) := by
    intro c m
    simp only [Matrix.mulVec, dotProduct, hadamard, Matrix.of_apply, Matrix.map_apply, hBstar]
    have hlin :
        Matrix.trace (rowProj r m * Y * frameSpanMapC r c * Y) =
          ∑ n : Fin (2 * r), c n * Matrix.trace (rowProj r m * Y * rowProj r n * Y) := by
      simp only [frameSpanMapC, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sum,
        Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
        smul_eq_mul]
    rw [hlin]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_comm (c n)]
    congr 1
    rw [hBY]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      rowProj, Matrix.vecMulVec_apply, Pi.star_apply]
    calc
      (∑ b : Fin r, (∑ a : Fin r, star (liftedFrame r a m) * Y a b) * liftedFrame r b n) *
          (∑ a' : Fin r, (∑ c' : Fin r, star (liftedFrame r c' n) * Y c' a') * liftedFrame r a' m)
          = ∑ a' : Fin r, ∑ c' : Fin r, ∑ b : Fin r, ∑ a : Fin r,
              liftedFrame r a' m * star (liftedFrame r a m) * Y a b *
                (liftedFrame r b n * star (liftedFrame r c' n)) * Y c' a' := by
            rw [Finset.sum_mul]
            calc
              _ = ∑ b : Fin r, ∑ a' : Fin r,
                    ((∑ a : Fin r, star (liftedFrame r a m) * Y a b) * liftedFrame r b n) *
                      ((∑ c' : Fin r, star (liftedFrame r c' n) * Y c' a') * liftedFrame r a' m) := by
                    refine Finset.sum_congr rfl fun b _ => Finset.mul_sum ..
              _ = ∑ a' : Fin r, ∑ b : Fin r,
                    ((∑ a : Fin r, star (liftedFrame r a m) * Y a b) * liftedFrame r b n) *
                      ((∑ c' : Fin r, star (liftedFrame r c' n) * Y c' a') * liftedFrame r a' m) :=
                    Finset.sum_comm
              _ = ∑ a' : Fin r, ∑ c' : Fin r, ∑ b : Fin r, ∑ a : Fin r, _ := by
                    refine Finset.sum_congr rfl fun a' _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun b _ => ?_
                    simp_rw [Finset.sum_mul, Finset.mul_sum]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun c' _ =>
                      Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a' : Fin r, ∑ c' : Fin r,
            (∑ b : Fin r,
              (∑ a : Fin r, liftedFrame r a' m * star (liftedFrame r a m) * Y a b) *
                (liftedFrame r b n * star (liftedFrame r c' n))) * Y c' a' := by
            refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c' _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
  have hker_eq : LinearMap.ker (hadamard B (B.map star)).mulVecLin =
      LinearMap.ker (frameSpanMapC r) := by
    ext c
    constructor
    · intro hc
      rw [LinearMap.mem_ker] at hc ⊢
      set Z : Matrix (Fin r) (Fin r) ℂ := frameSpanMapC r c
      have htr0 : Matrix.trace (Zᴴ * Y * Z * Y) = 0 := by
        have hZH : Zᴴ = ∑ m : Fin (2 * r), star (c m) • rowProj r m := by
          dsimp [Z, frameSpanMapC]
          rw [Matrix.conjTranspose_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Matrix.conjTranspose_smul, rowProj_conjTranspose]; rfl
        rw [hZH]
        simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
          smul_eq_mul]
        refine Finset.sum_eq_zero fun m _ => ?_
        have hm := congrArg (fun v : Fin (2 * r) → ℂ => v m) hc
        change (hadamard B (B.map star)).mulVec c m = 0 at hm
        rw [htrace_mulVec c m] at hm
        change star (c m) * Matrix.trace (rowProj r m * Y * Z * Y) = 0
        rw [hm, mul_zero]
      have htr_atom : ∀ (u v : Fin r → ℂ),
          Matrix.trace (Zᴴ * Matrix.vecMulVec u (star u) * Z * Matrix.vecMulVec v (star v)) =
            (Complex.normSq (∑ a : Fin r, ∑ b : Fin r, star (u a) * Z a b * v b) : ℂ) := by
        intro u v
        rw [← mul_star_self_eq_normSq]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul, star_star]
        calc
          ∑ i : Fin r, ∑ d : Fin r,
              (∑ c' : Fin r, (∑ a : Fin r, star (Z a i) * (u a * star (u c'))) * Z c' d) *
                (v d * star (v i))
              = ∑ i : Fin r, ∑ d : Fin r, ∑ c' : Fin r, ∑ a : Fin r,
                  (star (u c') * Z c' d * v d) * (u a * star (Z a i) * star (v i)) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun c' _ => ?_
                rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => by ring
          _ = (∑ c' : Fin r, ∑ d : Fin r, star (u c') * Z c' d * v d) *
                (∑ a : Fin r, ∑ i : Fin r, star (v i) * (star (Z a i) * u a)) := by
                rw [Finset.sum_mul]
                calc
                  ∑ i : Fin r, ∑ d : Fin r, ∑ c' : Fin r, ∑ a : Fin r,
                      (star (u c') * Z c' d * v d) * (u a * star (Z a i) * star (v i))
                      = ∑ c' : Fin r, ∑ d : Fin r, ∑ a : Fin r, ∑ i : Fin r,
                          (star (u c') * Z c' d * v d) * (star (v i) * (star (Z a i) * u a)) := by
                        calc
                          _ = ∑ d : Fin r, ∑ i : Fin r, ∑ c' : Fin r, ∑ a : Fin r, _ := Finset.sum_comm
                          _ = ∑ d : Fin r, ∑ c' : Fin r, ∑ i : Fin r, ∑ a : Fin r, _ := by
                                refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
                          _ = ∑ c' : Fin r, ∑ d : Fin r, ∑ i : Fin r, ∑ a : Fin r, _ := Finset.sum_comm
                          _ = ∑ c' : Fin r, ∑ d : Fin r, ∑ a : Fin r, ∑ i : Fin r, _ := by
                                refine Finset.sum_congr rfl fun c' _ =>
                                  Finset.sum_congr rfl fun d _ => Finset.sum_comm
                          _ = _ := by
                                refine Finset.sum_congr rfl fun c' _ =>
                                  Finset.sum_congr rfl fun d _ =>
                                    Finset.sum_congr rfl fun a _ =>
                                      Finset.sum_congr rfl fun i _ => by ring
                  _ = ∑ c' : Fin r,
                        (∑ d : Fin r, star (u c') * Z c' d * v d) *
                          (∑ a : Fin r, ∑ i : Fin r, star (v i) * (star (Z a i) * u a)) := by
                        refine Finset.sum_congr rfl fun c' _ => ?_
                        rw [Finset.sum_mul]
                        refine Finset.sum_congr rfl fun d _ => ?_
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun a _ => ?_
                        rw [Finset.mul_sum]
      have hquad_re :
          (Matrix.trace (Zᴴ * Y * Z * Y)).re =
            ∑ s₁, ∑ s₂, (w s₁ * w s₂) *
              Complex.normSq (∑ a : Fin r, ∑ b : Fin r,
                star (liftedPreimage r s₁ a) * Z a b * liftedPreimage r s₂ b) := by
        have hY_exp :
            Matrix.trace (Zᴴ * Y * Z * Y) =
              ∑ s₁, ∑ s₂, ((w s₁ * w s₂ : ℝ) : ℂ) *
                (Complex.normSq (∑ a : Fin r, ∑ b : Fin r,
                  star (liftedPreimage r s₁ a) * Z a b * liftedPreimage r s₂ b) : ℂ) := by
          dsimp [Y, liftedYChannel, liftedYMat]
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.trace_sum, Matrix.trace_smul]
          calc
            ∑ s₂, (w s₂ : ℂ) • ∑ s₁, (w s₁ : ℂ) •
                Matrix.trace (Zᴴ * Matrix.vecMulVec (liftedPreimage r s₁) (star (liftedPreimage r s₁)) *
                  Z * Matrix.vecMulVec (liftedPreimage r s₂) (star (liftedPreimage r s₂)))
                = ∑ s₂, ∑ s₁, ((w s₁ * w s₂ : ℝ) : ℂ) *
                    (Complex.normSq (∑ a : Fin r, ∑ b : Fin r,
                      star (liftedPreimage r s₁ a) * Z a b * liftedPreimage r s₂ b) : ℂ) := by
                  refine Finset.sum_congr rfl fun s₂ _ => ?_
                  simp only [smul_eq_mul]
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun s₁ _ => ?_
                  rw [htr_atom]; push_cast; ring
            _ = _ := Finset.sum_comm
        rw [hY_exp, Complex.re_sum]
        refine Finset.sum_congr rfl fun s₁ _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun s₂ _ => ?_
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      have hre0 : (Matrix.trace (Zᴴ * Y * Z * Y)).re = 0 := by rw [htr0]; simp
      rw [hquad_re] at hre0
      have hform0 : ∀ s₁ s₂,
          ∑ a : Fin r, ∑ b : Fin r,
            star (liftedPreimage r s₁ a) * Z a b * liftedPreimage r s₂ b = 0 := by
        intro s₁ s₂
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun s₁' _ =>
          Finset.sum_nonneg fun s₂' _ =>
            mul_nonneg (mul_nonneg (le_of_lt (hw_pos s₁')) (le_of_lt (hw_pos s₂')))
              (Complex.normSq_nonneg _))).mp hre0 s₁ (Finset.mem_univ s₁)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun s₂' _ =>
          mul_nonneg (mul_nonneg (le_of_lt (hw_pos s₁)) (le_of_lt (hw_pos s₂')))
            (Complex.normSq_nonneg _))).mp h1 s₂ (Finset.mem_univ s₂)
        exact Complex.normSq_eq_zero.mp
          ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero (ne_of_gt (hw_pos s₁)) (ne_of_gt (hw_pos s₂))))
      -- Fix s₂: Z.mulVec (liftedPreimage r s₂) is orthogonal to every liftedPreimage r s₁, hence = 0!
      have hZv0 : ∀ s₂, Z.mulVec (liftedPreimage r s₂) = 0 := by
        intro s₂
        apply liftedPreimage_orth_zero r hr
        intro s₁
        have hf := hform0 s₁ s₂
        rw [← hf]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      -- For every row a, star(Z a ·) is orthogonal to every liftedPreimage r s₂, hence Z a · = 0!
      ext a b
      have hrow : (fun b' : Fin r => star (Z a b')) = 0 := by
        apply liftedPreimage_orth_zero r hr
        intro s₂
        have ha := congrArg (fun u : Fin r → ℂ => u a) (hZv0 s₂)
        have hstar := congrArg star ha
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, star_sum, star_mul, star_zero] at hstar
        exact hstar
      have hb := congrArg (fun f : Fin r → ℂ => f b) hrow
      simpa using hb
    · intro hc
      rw [LinearMap.mem_ker] at hc ⊢
      ext m
      change (hadamard B (B.map star)).mulVec c m = 0
      rw [htrace_mulVec c m, hc, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
  rw [Matrix.rank]
  have hrn := LinearMap.finrank_range_add_finrank_ker (hadamard B (B.map star)).mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin, hker_eq, finrank_ker_frameSpanMapC r hr] at hrn
  omega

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
      2 * r - 1 :=
  ⟨liftedChannelMatrix_isCorrelation r hr w (fun s => le_of_lt (hw_pos s)) hw_sum,
   liftedChannelMatrix_rank_eq r hr w hw_pos,
   liftedChannelMatrix_opSys_rank_eq r hr w hw_pos⟩

/-- Every toroidal summand of `(liftedFrame r)ᴴ * Y * liftedFrame r` lies in `range (liftedFrame r)ᴴ`. -/
lemma toroidal_atom_in_range_liftedFrame
    {r N : ℕ} (Y : Matrix (Fin r) (Fin r) ℂ)
    (w : Fin N → ℝ) (x : Fin N → Fin (2 * r) → ℂ)
    (hw_pos : ∀ a, 0 < w a)
    (hB : (liftedFrame r)ᴴ * Y * liftedFrame r =
      ∑ a : Fin N, (w a : ℂ) • Matrix.vecMulVec (x a) (star (x a)))
    (a : Fin N) :
    x a = (liftedFrame r)ᴴ.mulVec (fun z : Fin r => x a ⟨z.val, by omega⟩) := by
  ext m
  by_cases hm : m.val < r
  · rw [liftedFrame_mulVec_lt_r r _ m hm]
  · let η : Fin (2 * r) → ℂ := fun j =>
      if h : j.val < r then -liftedFrame r ⟨j.val, h⟩ m
      else if j = m then 1 else 0
    have hQη : (liftedFrame r).mulVec η = 0 := by
      ext z
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← Fintype.sum_equiv (finSplitEquiv r) _ _ (fun _ => rfl), Fintype.sum_sum_type]
      dsimp [finSplitEquiv]
      have hleft :
          ∑ i : Fin r, liftedFrame r z ⟨i.val, by omega⟩ * η ⟨i.val, by omega⟩ =
            -liftedFrame r z m := by
        rw [Finset.sum_eq_single z]
        · simp [η, liftedFrame_topLeft, z.isLt]
        · intro i _ hiz; simp [liftedFrame_topLeft, hiz.symm]
        · intro hz; exact absurd (Finset.mem_univ z) hz
      have hright :
          ∑ k : Fin r, liftedFrame r z ⟨r + k.val, by omega⟩ * η ⟨r + k.val, by omega⟩ =
            liftedFrame r z m := by
        let k₀ : Fin r := ⟨m.val - r, by omega⟩
        have hk₀ : (⟨r + k₀.val, by omega⟩ : Fin (2 * r)) = m := by ext; dsimp [k₀]; omega
        rw [Finset.sum_eq_single k₀]
        · rw [hk₀]; simp [η, hm]
        · intro k _ hkk₀
          have hnot : ¬ r + k.val < r := by omega
          have hne : (⟨r + k.val, by omega⟩ : Fin (2 * r)) ≠ m := by
            intro heq; apply hkk₀; ext
            have := congrArg Fin.val heq; dsimp [k₀] at this ⊢; omega
          simp [η, hnot, hne]
        · intro hk; exact absurd (Finset.mem_univ k₀) hk
      rw [hleft, hright, neg_add_cancel]
    have hηBη : ∑ i : Fin (2 * r), ∑ j : Fin (2 * r),
        star (η i) * ((liftedFrame r)ᴴ * Y * liftedFrame r) i j * η j = 0 := by
      have hstep :
          ∑ i : Fin (2 * r), ∑ j : Fin (2 * r),
            star (η i) * ((liftedFrame r)ᴴ * Y * liftedFrame r) i j * η j =
          ∑ i : Fin (2 * r), star (η i) * ((liftedFrame r)ᴴ.mulVec (Y.mulVec ((liftedFrame r).mulVec η))) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hstep, hQη, Matrix.mulVec_zero, Matrix.mulVec_zero]
      simp
    rw [hB] at hηBη
    have hquad :
        (∑ i : Fin (2 * r), ∑ j : Fin (2 * r),
            star (η i) *
              (∑ b : Fin N, (w b : ℂ) • Matrix.vecMulVec (x b) (star (x b))) i j * η j).re =
          ∑ b : Fin N, w b * Complex.normSq (∑ i : Fin (2 * r), star (η i) * x b i) := by
      have hC :
          ∑ i : Fin (2 * r), ∑ j : Fin (2 * r),
              star (η i) *
                (∑ b : Fin N, (w b : ℂ) • Matrix.vecMulVec (x b) (star (x b))) i j * η j =
            ∑ b : Fin N, (w b : ℂ) *
              ((∑ i : Fin (2 * r), star (η i) * x b i) *
                star (∑ i : Fin (2 * r), star (η i) * x b i)) := by
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.vecMulVec_apply, Pi.star_apply]
        calc
          _ = ∑ i : Fin (2 * r), ∑ j : Fin (2 * r), ∑ b : Fin N,
                (w b : ℂ) * ((star (η i) * x b i) * (star (x b j) * η j)) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun b _ => by ring
          _ = ∑ b : Fin N, ∑ i : Fin (2 * r), ∑ j : Fin (2 * r),
                (w b : ℂ) * ((star (η i) * x b i) * (star (x b j) * η j)) := by
                rw [Finset.sum_comm]
                calc
                  ∑ j : Fin (2 * r), ∑ i : Fin (2 * r), ∑ b : Fin N, _
                      = ∑ j : Fin (2 * r), ∑ b : Fin N, ∑ i : Fin (2 * r), _ := by
                        refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
                  _ = ∑ b : Fin N, ∑ j : Fin (2 * r), ∑ i : Fin (2 * r), _ := Finset.sum_comm
                  _ = ∑ b : Fin N, ∑ i : Fin (2 * r), ∑ j : Fin (2 * r), _ := by
                        refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
          _ = _ := by
                refine Finset.sum_congr rfl fun b _ => ?_
                have hpull :
                    ∑ i : Fin (2 * r), ∑ j : Fin (2 * r),
                        (w b : ℂ) * ((star (η i) * x b i) * (star (x b j) * η j)) =
                      (w b : ℂ) * ∑ i : Fin (2 * r), ∑ j : Fin (2 * r),
                        ((star (η i) * x b i) * (star (x b j) * η j)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
                rw [hpull]
                congr 1
                rw [star_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                simp only [star_mul, star_star]
      rw [hC, Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_star_self_eq_normSq, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hre0 : (∑ i : Fin (2 * r), ∑ j : Fin (2 * r),
        star (η i) *
          (∑ b : Fin N, (w b : ℂ) • Matrix.vecMulVec (x b) (star (x b))) i j * η j).re = 0 := by
      rw [hηBη]; simp
    rw [hquad] at hre0
    have hterm0 : w a * Complex.normSq (∑ i : Fin (2 * r), star (η i) * x a i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
        mul_nonneg (le_of_lt (hw_pos b)) (Complex.normSq_nonneg _))).mp hre0 a (Finset.mem_univ a)
    have hdot0 : ∑ i : Fin (2 * r), star (η i) * x a i = 0 :=
      Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_left (ne_of_gt (hw_pos a)))
    rw [← Fintype.sum_equiv (finSplitEquiv r) _ _ (fun _ => rfl), Fintype.sum_sum_type] at hdot0
    dsimp [finSplitEquiv] at hdot0
    have hL :
        ∑ i : Fin r, star (η ⟨i.val, by omega⟩) * x a ⟨i.val, by omega⟩ =
          -(∑ i : Fin r, star (liftedFrame r i m) * x a ⟨i.val, by omega⟩) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [η, i.isLt]
    have hR :
        ∑ k : Fin r, star (η ⟨r + k.val, by omega⟩) * x a ⟨r + k.val, by omega⟩ = x a m := by
      let k₀ : Fin r := ⟨m.val - r, by omega⟩
      have hk₀ : (⟨r + k₀.val, by omega⟩ : Fin (2 * r)) = m := by ext; dsimp [k₀]; omega
      rw [Finset.sum_eq_single k₀]
      · rw [hk₀]; simp [η, hm]
      · intro k _ hkk₀
        have hnot : ¬ r + k.val < r := by omega
        have hne : (⟨r + k.val, by omega⟩ : Fin (2 * r)) ≠ m := by
          intro heq; apply hkk₀; ext
          have := congrArg Fin.val heq; dsimp [k₀] at this ⊢; omega
        simp [η, hnot, hne]
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
    change (∑ i : Fin r, star (η ⟨i.val, by omega⟩) * x a ⟨i.val, by omega⟩) +
      (∑ k : Fin r, star (η ⟨r + k.val, by omega⟩) * x a ⟨r + k.val, by omega⟩) = 0 at hdot0
    rw [hL, hR] at hdot0
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    linear_combination hdot0

end SchurMixedUnitaryRankAllRanks
