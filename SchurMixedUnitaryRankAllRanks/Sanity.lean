/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Challenge
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Sanity Tests and Hypothesis-Satisfiability Witnesses

Covers affirmative and negative tests for all 16 specification definitions in
`Challenge.lean` (32 tests) and explicit hypothesis-satisfiability witnesses for
every binder-bearing compared theorem (5 witnesses:
`schur_mixed_unitary_iff_toroidal`, `lifted_atoms_unimodular_and_exhaustive`,
`lifted_span_finrank_eq`, `liftedChannelMatrix_ranks`,
`schur_mixed_unitary_rank_all_ranks`; `r4_explicit_rank_ten` has no binders).
-/

@[expose] public section

namespace SchurMixedUnitaryRankAllRanks.Sanity

open scoped BigOperators Matrix
open SchurMixedUnitaryRankAllRanks

private lemma zeta3_pow3 : zeta3 ^ 3 = 1 := by
  unfold zeta3
  rw [← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma zeta3_ne_one : zeta3 ≠ 1 := by
  unfold zeta3
  intro h
  rcases Complex.exp_eq_one_iff.mp h with ⟨k, hk⟩
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hdiv : ((1 : ℂ) / (3 : ℂ)) = (k : ℂ) := by
    apply mul_right_cancel₀ h2piI
    calc
      (1 : ℂ) / 3 * (2 * Real.pi * Complex.I) = 2 * Real.pi * Complex.I / 3 := by ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
  have hR : (1 : ℝ) / 3 = (k : ℝ) := by
    have := congrArg Complex.re hdiv
    simpa using this
  have h3k : (3 : ℤ) * k = 1 := by
    have : (3 : ℝ) * (k : ℝ) = 1 := by linarith
    exact_mod_cast this
  omega

private lemma r4Weights_sum :
    ∑ s : Fin 2 × Fin 3 × (Fin (4 - 3) → Bool), r4WitnessWeights s = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three]
  have hbool : ∀ f : (Fin 1 → Bool) → ℝ,
      ∑ ε : Fin 1 → Bool, f ε = f (fun _ => true) + f (fun _ => false) := by
    intro f
    have heq : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => true, fun _ => false} := by
      ext ε
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases h : ε 0
      · exact Or.inr (funext fun i => by fin_cases i; exact h)
      · exact Or.inl (funext fun i => by fin_cases i; exact h)
    rw [heq, Finset.sum_pair]
    intro h
    have := congrFun h 0
    simp at this
  simp only [hbool, r4WitnessWeights]
  norm_num

/-! ### Definition Tests (Affirmative and Negative for All 16 Specification Definitions) -/

theorem hadamard_pos : hadamard (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [hadamard]

theorem hadamard_neg : hadamard (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 ≠ 1 := by
  intro h
  have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) h
  simp [hadamard] at this

theorem isCorrelationMatrix_pos : IsCorrelationMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  refine ⟨Matrix.conjTranspose_one, ?_, fun i => by simp⟩
  intro v
  rw [Fin.sum_univ_one, Fin.sum_univ_one, Matrix.one_apply_eq, mul_one, mul_comm (star (v 0)),
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem isCorrelationMatrix_neg : ¬ IsCorrelationMatrix (0 : Matrix (Fin 1) (Fin 1) ℂ) := by
  intro h
  have := h.2.2 0
  simp at this

theorem hasMixedUnitaryDecomp_pos : HasMixedUnitaryDecomp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 := by
  refine ⟨fun _ => 1, fun _ => 1, fun _ => by norm_num, by simp,
    fun _ => ⟨by simp, by simp⟩, fun X => ?_⟩
  ext i j; fin_cases i; fin_cases j; simp [hadamard]

theorem hasMixedUnitaryDecomp_neg : ¬ HasMixedUnitaryDecomp (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 := by
  rintro ⟨_, _, _, hsum, _, _⟩
  simp at hsum

theorem hasToroidalDecomp_pos : HasToroidalDecomp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 := by
  refine ⟨fun _ => 1, fun _ _ => 1, fun _ => by norm_num, by simp, fun _ _ => by simp, ?_⟩
  ext i j; fin_cases i; fin_cases j; simp [Matrix.vecMulVec_apply]

theorem hasToroidalDecomp_neg : ¬ HasToroidalDecomp (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 := by
  rintro ⟨_, _, _, hsum, _, _⟩
  simp at hsum

theorem isMixedUnitaryRank_pos : IsMixedUnitaryRank (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 := by
  refine ⟨hasMixedUnitaryDecomp_pos, fun M hM => ?_⟩
  by_contra hlt
  have hM0 : M = 0 := by omega
  subst hM0
  exact hasMixedUnitaryDecomp_neg hM

theorem isMixedUnitaryRank_neg : ¬ IsMixedUnitaryRank (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 := by
  intro h
  exact hasMixedUnitaryDecomp_neg h.1

theorem zeta3_pos : zeta3 ^ 3 = 1 := zeta3_pow3

theorem zeta3_neg : zeta3 ≠ 1 := zeta3_ne_one

theorem seedChirp_pos : seedChirp 0 0 0 = 1 := by
  simp [seedChirp]

theorem seedChirp_neg : seedChirp 0 0 1 ≠ 1 := by
  simpa [seedChirp] using zeta3_ne_one

theorem liftParam_pos : liftParam 4 ⟨0, by decide⟩ = 1 / 2 := by
  unfold liftParam; norm_num

theorem liftParam_neg : liftParam 4 ⟨0, by decide⟩ ≠ 1 := by
  unfold liftParam; norm_num

theorem liftedFrame_pos : liftedFrame 3 0 0 = 1 := by
  simp [liftedFrame]

theorem liftedFrame_neg : liftedFrame 3 0 1 ≠ 1 := by
  simp [liftedFrame]

theorem liftShift_pos : liftShift 4 0 2 ⟨0, by decide⟩ = 3 / 2 := by
  unfold liftShift liftParam seedChirp
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, one_pow, mul_one,
    Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one]
  norm_num [zeta3_pow3]

theorem liftShift_neg : liftShift 4 0 2 ⟨0, by decide⟩ ≠ 0 := by
  rw [liftShift_pos]
  norm_num

theorem liftOffset_pos :
    liftOffset 4 0 2 ⟨0, by decide⟩ =
      Complex.I * (3 / 2 : ℂ) * (Real.sqrt (7 / 36) : ℂ) := by
  unfold liftOffset
  rw [liftShift_pos]
  have hns : Complex.normSq (3 / 2 : ℂ) = 9 / 4 := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.normSq_ofReal]
    norm_num
  rw [hns]
  have hsub : (9 / 4 : ℝ)⁻¹ - 1 / 4 = 7 / 36 := by norm_num
  rw [hsub]

theorem liftOffset_neg : liftOffset 4 0 2 ⟨0, by decide⟩ ≠ 0 := by
  rw [liftOffset_pos]
  have hsqrt : (Real.sqrt (7 / 36) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7 / 36)))
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (by norm_num)) hsqrt

theorem liftedPreimage_pos :
    liftedPreimage 4 (0, 0, fun _ => true) 0 = 1 := by
  simp [liftedPreimage, seedChirp]

theorem liftedPreimage_neg :
    liftedPreimage 4 (0, 0, fun _ => true) 1 ≠ 1 := by
  simpa [liftedPreimage, seedChirp] using zeta3_ne_one

theorem liftedAtomVec_pos :
    liftedAtomVec 4 (0, 0, fun _ => true) 0 = 1 := by
  unfold liftedAtomVec
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (0 : Fin 4)]
  · simp [liftedFrame, liftedPreimage, seedChirp]
  · intro i _ hi
    have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [liftedFrame, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem liftedAtomVec_neg :
    liftedAtomVec 4 (0, 0, fun _ => true) 1 ≠ 1 := by
  have h1 : liftedAtomVec 4 (0, 0, fun _ => true) 1 = zeta3 := by
    unfold liftedAtomVec
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single (1 : Fin 4)]
    · simp [liftedFrame, liftedPreimage, seedChirp]
    · intro i _ hi
      have hne : i.val ≠ 1 := fun h => hi (Fin.ext h)
      simp [liftedFrame, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  exact zeta3_ne_one

theorem liftedAtomMat_pos :
    liftedAtomMat 4 (0, 0, fun _ => true) 0 0 = 1 := by
  simp only [liftedAtomMat, Matrix.vecMulVec_apply, Pi.star_apply, liftedAtomVec_pos,
    star_one, mul_one]

theorem liftedAtomMat_neg :
    liftedAtomMat 4 (0, 0, fun _ => true) 1 0 ≠ 1 := by
  have h1 : liftedAtomVec 4 (0, 0, fun _ => true) 1 = zeta3 := by
    unfold liftedAtomVec
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single (1 : Fin 4)]
    · simp [liftedFrame, liftedPreimage, seedChirp]
    · intro i _ hi
      have hne : i.val ≠ 1 := fun h => hi (Fin.ext h)
      simp [liftedFrame, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [liftedAtomMat, Matrix.vecMulVec_apply, Pi.star_apply, liftedAtomVec_pos, h1,
    star_one, mul_one]
  exact zeta3_ne_one

theorem liftedChannelMatrix_pos :
    liftedChannelMatrix 4 r4WitnessWeights 0 0 = 1 := by
  have h0 : ∀ s : Fin 2 × Fin 3 × (Fin (4 - 3) → Bool), liftedAtomVec 4 s 0 = 1 := by
    intro s
    unfold liftedAtomVec
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp [liftedFrame, liftedPreimage, seedChirp]
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [liftedFrame, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmat : ∀ s : Fin 2 × Fin 3 × (Fin (4 - 3) → Bool), liftedAtomMat 4 s 0 0 = 1 := by
    intro s; simp [liftedAtomMat, Matrix.vecMulVec_apply, h0 s]
  unfold liftedChannelMatrix
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, hmat, mul_one, ← Complex.ofReal_sum, r4Weights_sum,
    Complex.ofReal_one]

theorem liftedChannelMatrix_neg :
    liftedChannelMatrix 4 r4WitnessWeights 0 0 ≠ 0 := by
  rw [liftedChannelMatrix_pos]
  exact one_ne_zero

theorem r4WitnessWeights_pos :
    r4WitnessWeights (0, 0, fun _ => true) = 1 / 78 := by
  simp [r4WitnessWeights]

theorem r4WitnessWeights_neg :
    r4WitnessWeights (0, 0, fun _ => false) ≠ 1 / 78 := by
  simp [r4WitnessWeights]; norm_num

/-! ### Hypothesis-Satisfiability Witnesses for All Binder-Bearing Compared Theorems -/

theorem schur_mixed_unitary_iff_toroidal_nonvacuous :
    ∃ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℂ) (_ : IsCorrelationMatrix B) (_ : ℕ), True :=
  ⟨1, 1, isCorrelationMatrix_pos, 1, trivial⟩

theorem lifted_atoms_unimodular_and_exhaustive_nonvacuous :
    ∃ (r : ℕ) (_ : 3 ≤ r), True :=
  ⟨4, by decide, trivial⟩

theorem lifted_span_finrank_eq_nonvacuous :
    ∃ (r : ℕ) (_ : 3 ≤ r), True :=
  ⟨4, by decide, trivial⟩

theorem liftedChannelMatrix_ranks_nonvacuous :
    ∃ (r : ℕ) (_ : 3 ≤ r) (w : Fin 2 × Fin 3 × (Fin (r - 3) → Bool) → ℝ)
      (_ : ∀ s, 0 < w s) (_ : ∑ s, w s = 1), True := by
  refine ⟨4, by decide, r4WitnessWeights, ?_, r4Weights_sum, trivial⟩
  intro s
  unfold r4WitnessWeights
  have hpos : (0 : ℝ) <
      ((2 * (3 * s.1.val + s.2.1.val) + (if s.2.2 ⟨0, by decide⟩ then 0 else 1) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.succ_pos _)
  linarith

theorem schur_mixed_unitary_rank_all_ranks_nonvacuous :
    ∃ (r : ℕ) (_ : 3 ≤ r), True :=
  ⟨4, by decide, trivial⟩

end SchurMixedUnitaryRankAllRanks.Sanity
