/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import SchurMixedUnitaryRankAllRanks.LiftedFrame

/-!
# Main Unconditional Theorems: All Integer Choi Ranks `r ≥ 3` and Explicit `r = 4` Witness

Proves unconditionally in pure-kernel Lean 4 (zero external hypotheses):
1. `schur_mixed_unitary_rank_all_ranks` (Theorem 5 — Headline): for every integer `r ≥ 3`,
   existence of a strictly positive rational probability weight vector `w` on the `6 · 2^(r - 3)`
   lifted phase rays whose `2r × 2r` correlation matrix `B = liftedChannelMatrix r w` has
   Choi rank `r`, operator-system dimension `2r - 1`, and exact mixed-unitary rank `(r - 1)² + 1`.
2. `r4_explicit_rank_ten` (Theorem 6 — First composite Choi rank `r = 4`): the explicit rational
   weight vector `(1, 2, …, 12) / 78` yields an `8 × 8` Schur correlation matrix of Choi rank `4`,
   operator-system dimension `7`, and exact mixed-unitary rank `10`.
-/

@[expose] public section

namespace SchurMixedUnitaryRankAllRanks

open scoped BigOperators Matrix
open Finset

/-! ### Section 1: Headline Theorem 5 (Every integer Choi rank `r ≥ 3`, unconditional) -/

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
  classical
  let Idx := Fin 2 × Fin 3 × (Fin (r - 3) → Bool)
  let Ntot : ℕ := Fintype.card Idx
  have hNtot_pos : 0 < Ntot := by
    dsimp [Ntot, Idx]; positivity
  have hr2_pos : 0 < 2 * r := by omega
  let D : ℕ := (r - 1) ^ 2
  have hD_pos : 0 < D := by
    dsimp [D]
    have : 2 ≤ r - 1 := by omega
    nlinarith
  let S : Submodule ℝ (Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) :=
    Submodule.span ℝ (Set.range (liftedAtomMat r))
  have hS_dim : Module.finrank ℝ S = D + 1 := lifted_span_finrank_eq r hr
  have hE_mem : ∀ s : Idx, liftedAtomMat r s ∈ S := fun s =>
    Submodule.subset_span ⟨s, rfl⟩
  have hE_00 : ∀ s : Idx, (liftedAtomMat r s ⟨0, hr2_pos⟩ ⟨0, hr2_pos⟩).re = 1 := by
    intro s
    simp only [liftedAtomMat, Matrix.vecMulVec_apply, Pi.star_apply,
      mul_star_eq_one_of_norm_eq_one (liftedAtomVec_unimodular r hr s ⟨0, hr2_pos⟩),
      Complex.one_re]
  -- Uniform barycenter B₀ ∈ S with (B₀ 0 0).re = 1
  let B₀ : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
    ((Ntot : ℝ)⁻¹ : ℝ) • ∑ s : Idx, liftedAtomMat r s
  have hB₀_mem : B₀ ∈ S :=
    Submodule.smul_mem S _ (Submodule.sum_mem S fun s _ => hE_mem s)
  have hB₀_00 : (B₀ ⟨0, hr2_pos⟩ ⟨0, hr2_pos⟩).re = 1 := by
    simp only [B₀, real_smul_matrix_eq_complex_smul, Matrix.smul_apply, smul_eq_mul,
      Matrix.sum_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum, hE_00, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hNne : (Ntot : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hNtot_pos)
    exact inv_mul_cancel₀ hNne
  -- Hyperplane functional φ : S →ₗ[ℝ] ℝ taking (0, 0).re; dim(ker φ) = D
  let φ : S →ₗ[ℝ] ℝ :=
    { toFun := fun A => (A.1 ⟨0, hr2_pos⟩ ⟨0, hr2_pos⟩).re
      map_add' := fun A B => by simp
      map_smul' := fun c A => by
        change ((c • A.1) ⟨0, hr2_pos⟩ ⟨0, hr2_pos⟩).re = c * (A.1 ⟨0, hr2_pos⟩ ⟨0, hr2_pos⟩).re
        rw [Matrix.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero] }
  have hφ_surj : Function.Surjective φ := fun c =>
    ⟨c • ⟨B₀, hB₀_mem⟩, by
      rw [map_smul, smul_eq_mul]
      change c * (B₀ ⟨0, hr2_pos⟩ ⟨0, hr2_pos⟩).re = c
      rw [hB₀_00, mul_one]⟩
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ) = D := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self, hS_dim] at hrn
    omega
  -- Centered atom vectors diffVec s = E_s - B₀ ∈ ker φ span ker φ
  let diffVec : Idx → LinearMap.ker φ := fun s =>
    ⟨⟨liftedAtomMat r s - B₀, Submodule.sub_mem S (hE_mem s) hB₀_mem⟩, by
      rw [LinearMap.mem_ker]
      change (liftedAtomMat r s ⟨0, hr2_pos⟩ ⟨0, hr2_pos⟩ - B₀ ⟨0, hr2_pos⟩ ⟨0, hr2_pos⟩).re = 0
      rw [Complex.sub_re, hE_00 s, hB₀_00, sub_self]⟩
  have hdiff_span : Submodule.span ℝ (Set.range diffVec) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨⟨A, hA⟩, hAker⟩ _
    have hA_in : A ∈ Submodule.span ℝ (Set.range (liftedAtomMat r)) := hA
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hA_in
    rcases hA_in with ⟨c, hc⟩
    have hc_sum : ∑ s ∈ c.support, c s = 0 := by
      have h00 := congrArg (fun M : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ =>
        (M ⟨0, hr2_pos⟩ ⟨0, hr2_pos⟩).re) hc
      rw [Finsupp.sum, Matrix.sum_apply, Complex.re_sum] at h00
      have hstep : ∑ s ∈ c.support, ((c s • liftedAtomMat r s) ⟨0, hr2_pos⟩ ⟨0, hr2_pos⟩).re =
          ∑ s ∈ c.support, c s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [real_smul_matrix_eq_complex_smul, Matrix.smul_apply, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hE_00 s, mul_one]
      have hker0 : (A ⟨0, hr2_pos⟩ ⟨0, hr2_pos⟩).re = 0 := hAker
      rw [hstep, hker0] at h00
      exact h00
    have hA_eq : (⟨⟨A, hA⟩, hAker⟩ : LinearMap.ker φ) =
        ∑ s ∈ c.support, c s • diffVec s := by
      apply Subtype.ext; apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, diffVec, smul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_smul, hc_sum, zero_smul, sub_zero]
      exact hc.symm
    rw [hA_eq]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  -- Extract a D-element basis `b k = diffVec (idx k)` of `ker φ`
  have hex_basis : ∃ sfin : Finset Idx,
      LinearIndependent ℝ (fun u : sfin => diffVec u.1) ∧
      Submodule.span ℝ (Set.range fun u : sfin => diffVec u.1) = ⊤ := by
    have hge : ⊤ ≤ Submodule.span ℝ (Set.range diffVec) := le_of_eq hdiff_span.symm
    rcases exists_linearIndependent ℝ (Set.range diffVec) with ⟨t, ht_sub, ht_span, ht_li⟩
    have ht_fin : t.Finite := (Set.finite_range diffVec).subset ht_sub
    have hchoose : ∀ x : t, ∃ i : Idx, diffVec i = x.1 := fun x => ht_sub x.2
    choose f hf using hchoose
    have hf_inj : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      rw [← hf x, ← hf y, hxy]
    let sfin : Finset Idx := (ht_fin.toFinset.attach).image fun x => f ⟨x.1, ht_fin.mem_toFinset.mp x.2⟩
    have himg_eq : (Set.range fun u : sfin => diffVec u.1) = t := by
      ext v
      constructor
      · rintro ⟨⟨i, hi⟩, rfl⟩
        rcases Finset.mem_image.mp hi with ⟨x, _, rfl⟩
        dsimp only
        rw [hf]; exact ht_fin.mem_toFinset.mp x.2
      · intro hv
        have hx : v ∈ ht_fin.toFinset := ht_fin.mem_toFinset.mpr hv
        have hi : f ⟨v, hv⟩ ∈ sfin :=
          Finset.mem_image.mpr ⟨⟨v, hx⟩, Finset.mem_attach _ _, rfl⟩
        exact ⟨⟨f ⟨v, hv⟩, hi⟩, hf ⟨v, hv⟩⟩
    have hli_sfin : LinearIndependent ℝ (fun u : sfin => diffVec u.1) := by
      have hinj_on : Function.Injective (fun u : sfin => diffVec u.1) := by
        intro u₁ u₂ hEq
        dsimp only at hEq
        rcases Finset.mem_image.mp u₁.2 with ⟨x₁, _, hx₁⟩
        rcases Finset.mem_image.mp u₂.2 with ⟨x₂, _, hx₂⟩
        apply Subtype.ext
        rw [← hx₁, ← hx₂] at hEq ⊢
        rw [hf, hf] at hEq
        have : (⟨x₁.1, ht_fin.mem_toFinset.mp x₁.2⟩ : t) = ⟨x₂.1, ht_fin.mem_toFinset.mp x₂.2⟩ :=
          Subtype.ext hEq
        rw [this]
      let g : sfin → t := fun u => ⟨diffVec u.1, by rw [← himg_eq]; exact ⟨u, rfl⟩⟩
      have hg_inj : Function.Injective g := fun u₁ u₂ h => hinj_on (congrArg Subtype.val h)
      exact ht_li.comp g hg_inj
    refine ⟨sfin, hli_sfin, ?_⟩
    rw [himg_eq, ht_span, hdiff_span]
  rcases hex_basis with ⟨sfin, hs_li, hs_span⟩
  have hs_card : sfin.card = D := by
    have h1 := finrank_span_eq_card hs_li
    rw [hs_span, finrank_top, hker_dim, Fintype.card_coe] at h1
    exact h1.symm
  let eBasis : Fin D ≃ { u : Idx // u ∈ sfin } :=
    (Finset.equivFinOfCardEq hs_card).symm
  let idx : Fin D → Idx := fun k => (eBasis k).1
  have hli_idx : LinearIndependent ℝ (fun k : Fin D => diffVec (idx k)) :=
    hs_li.comp eBasis eBasis.injective
  have hspan_idx : Submodule.span ℝ (Set.range fun k : Fin D => diffVec (idx k)) = ⊤ := by
    have hrng : (Set.range fun k : Fin D => diffVec (idx k)) =
        (Set.range fun u : sfin => diffVec u.1) := by
      ext v
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨eBasis k, rfl⟩
      · rintro ⟨u, rfl⟩; exact ⟨eBasis.symm u, by dsimp [idx]; rw [Equiv.apply_symm_apply]⟩
    rw [hrng, hs_span]
  let b : Module.Basis (Fin D) ℝ (LinearMap.ker φ) := Module.Basis.mk hli_idx (le_of_eq hspan_idx.symm)
  -- Exact finite set of all admissible rank-1 atoms AdmFin ⊆ S
  let AdmFin : Finset (Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) :=
    Finset.univ.image (liftedAtomMat r)
  have hAdm_mem_S : ∀ E ∈ AdmFin, E ∈ S := by
    intro E hE
    rcases Finset.mem_image.mp hE with ⟨s, _, rfl⟩
    exact hE_mem s
  have hAdm_00 : ∀ E ∈ AdmFin, (E ⟨0, hr2_pos⟩ ⟨0, hr2_pos⟩).re = 1 := by
    intro E hE
    rcases Finset.mem_image.mp hE with ⟨s, _, rfl⟩
    exact hE_00 s
  let toKer : ∀ E : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ, E ∈ AdmFin → LinearMap.ker φ :=
    fun E hE =>
      ⟨⟨E - B₀, Submodule.sub_mem _ (hAdm_mem_S E hE) hB₀_mem⟩, by
        rw [LinearMap.mem_ker]
        change (E ⟨0, hr2_pos⟩ ⟨0, hr2_pos⟩ - B₀ ⟨0, hr2_pos⟩ ⟨0, hr2_pos⟩).re = 0
        rw [Complex.sub_re, hAdm_00 E hE, hB₀_00, sub_self]⟩
  -- For every nonempty subset U ⊆ AdmFin with U.card ≤ D, extract a proper affine hyperplane (cU, dU)
  let smallSubsets : Finset (Finset (Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ)) :=
    AdmFin.powerset.filter fun U => U.Nonempty ∧ U.card ≤ D
  have hhyp_ex : ∀ U : { U // U ∈ smallSubsets },
      ∃ (cU : Fin D → ℝ) (dU : ℝ),
        (∃ k : Fin D, cU k ≠ 0) ∧
        (∀ (M : ℕ) (lam : Fin M → ℝ) (E : Fin M → Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ)
          (hE_mem : ∀ a, E a ∈ U.1),
          (∑ a : Fin M, lam a = 1) →
          ∀ (q : Fin D → ℝ),
            (B₀ + ∑ k : Fin D, (q k : ℂ) • (liftedAtomMat r (idx k) - B₀)) =
              ∑ a : Fin M, (lam a : ℂ) • E a →
            ∑ k : Fin D, cU k * q k = dU) := by
    rintro ⟨U, hU⟩
    have hU_sub : U ⊆ AdmFin := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    have hU_ne : U.Nonempty := (Finset.mem_filter.mp hU).2.1
    have hU_card : U.card ≤ D := (Finset.mem_filter.mp hU).2.2
    rcases hU_ne with ⟨E₀, hE₀U⟩
    have hE₀A : E₀ ∈ AdmFin := hU_sub hE₀U
    let v₀ : LinearMap.ker φ := toKer E₀ hE₀A
    let diffKer : ∀ E : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ, E ∈ AdmFin → LinearMap.ker φ :=
      fun E hE =>
        ⟨⟨E - E₀, Submodule.sub_mem _ (hAdm_mem_S E hE) (hAdm_mem_S E₀ hE₀A)⟩, by
          rw [LinearMap.mem_ker]
          change (E ⟨0, hr2_pos⟩ ⟨0, hr2_pos⟩ - E₀ ⟨0, hr2_pos⟩ ⟨0, hr2_pos⟩).re = 0
          rw [Complex.sub_re, hAdm_00 E hE, hAdm_00 E₀ hE₀A, sub_self]⟩
    let U' : Finset (Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) := U.erase E₀
    let pts : Finset (LinearMap.ker φ) :=
      U'.attach.image fun x => diffKer x.1 (hU_sub (Finset.mem_of_mem_erase x.2))
    have hpts_lt : pts.card < D := by
      calc
        pts.card ≤ U'.attach.card := Finset.card_image_le
        _ = U'.card := Finset.card_attach
        _ = U.card - 1 := Finset.card_erase_of_mem hE₀U
        _ < D := by
          have hpos : 0 < U.card := Finset.card_pos.mpr ⟨E₀, hE₀U⟩
          omega
    let evalPts : (Fin D → ℝ) →ₗ[ℝ] ({ u : LinearMap.ker φ // u ∈ pts } → ℝ) :=
      { toFun := fun c pt => ∑ k : Fin D, c k * b.repr pt.1 k
        map_add' := fun c₁ c₂ => by
          ext pt; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun α c => by
          ext pt; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
            ← Finset.mul_sum] }
    have hex_c : ∃ c : Fin D → ℝ, evalPts c = 0 ∧ c ≠ 0 := by
      by_contra hall
      push Not at hall
      have hinj : Function.Injective evalPts := by
        intro c₁ c₂ hEq
        have hsub : evalPts (c₁ - c₂) = 0 := by rw [map_sub, hEq, sub_self]
        exact sub_eq_zero.mp (hall (c₁ - c₂) hsub)
      have hle : Module.finrank ℝ (Fin D → ℝ) ≤
          Module.finrank ℝ ({ u : LinearMap.ker φ // u ∈ pts } → ℝ) := by
        rw [← LinearMap.finrank_range_of_inj hinj]
        exact Submodule.finrank_le _
      rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hle
      omega
    rcases hex_c with ⟨c, hc_ker, hc_ne⟩
    have hc_nz : ∃ k : Fin D, c k ≠ 0 := by
      by_contra hall; push Not at hall; exact hc_ne (funext hall)
    let ψ : LinearMap.ker φ →ₗ[ℝ] ℝ :=
      { toFun := fun v => ∑ k : Fin D, c k * b.repr v k
        map_add' := fun x y => by
          simp only [map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun α x => by
          simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring }
    have hψ_basis : ∀ k : Fin D, ψ (b k) = c k := by
      intro k
      dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [b.repr_self, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hψ_pts : ∀ u ∈ pts, ψ u = 0 := fun u hu =>
      congrArg (fun f : { u : LinearMap.ker φ // u ∈ pts } → ℝ => f ⟨u, hu⟩) hc_ker
    refine ⟨c, ψ v₀, hc_nz, ?_⟩
    intro M lam E hE_mem hlam_sum q hBeq
    have hdiff_zero : ∀ a : Fin M, ψ (diffKer (E a) (hU_sub (hE_mem a))) = 0 := by
      intro a
      by_cases ha0 : E a = E₀
      · have hzero : diffKer (E a) (hU_sub (hE_mem a)) = 0 := by
          apply Subtype.ext; apply Subtype.ext; change E a - E₀ = 0; rw [ha0, sub_self]
        rw [hzero, map_zero]
      · have hmemU' : E a ∈ U' := Finset.mem_erase.mpr ⟨ha0, hE_mem a⟩
        exact hψ_pts _ (Finset.mem_image.mpr ⟨⟨E a, hmemU'⟩, Finset.mem_attach _ _, rfl⟩)
    have hker_eq :
        ∑ k : Fin D, q k • b k =
          v₀ + ∑ a : Fin M, lam a • diffKer (E a) (hU_sub (hE_mem a)) := by
      let incl : LinearMap.ker φ →ₗ[ℝ] Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
        S.subtype.comp (LinearMap.ker φ).subtype
      apply Subtype.ext; apply Subtype.ext
      change incl (∑ k : Fin D, q k • b k) =
        incl (v₀ + ∑ a : Fin M, lam a • diffKer (E a) (hU_sub (hE_mem a)))
      have hLHS :
          incl (∑ k : Fin D, q k • b k) =
            ∑ k : Fin D, (q k : ℂ) • (liftedAtomMat r (idx k) - B₀) := by
        simp only [map_sum, map_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [real_smul_matrix_eq_complex_smul]
        congr 1
        simp only [incl, LinearMap.comp_apply, Submodule.coe_subtype, b, Module.Basis.mk_apply,
          diffVec]
      have hRHS :
          incl (v₀ + ∑ a : Fin M, lam a • diffKer (E a) (hU_sub (hE_mem a))) =
            (∑ a : Fin M, (lam a : ℂ) • E a) - B₀ := by
        simp only [map_add, map_sum, map_smul]
        have hv0 : incl v₀ = E₀ - B₀ := rfl
        have hEa : ∀ a : Fin M, incl (diffKer (E a) (hU_sub (hE_mem a))) = E a - E₀ := fun _ => rfl
        simp_rw [hv0, hEa, real_smul_matrix_eq_complex_smul]
        have hsumE₀ : ∑ a : Fin M, (lam a : ℂ) • E₀ = E₀ := by
          rw [← Finset.sum_smul, ← Complex.ofReal_sum, hlam_sum, Complex.ofReal_one, one_smul]
        simp only [smul_sub, Finset.sum_sub_distrib, hsumE₀]
        abel
      have hsub :
          ∑ k : Fin D, (q k : ℂ) • (liftedAtomMat r (idx k) - B₀) =
            (∑ a : Fin M, (lam a : ℂ) • E a) - B₀ := by
        have := congrArg (· - B₀) hBeq
        rwa [add_sub_cancel_left] at this
      exact hLHS.trans (hsub.trans hRHS.symm)
    have happly := congrArg ψ hker_eq
    simp only [map_sum, map_add, map_smul, smul_eq_mul, hψ_basis] at happly
    have hsum0 : ∑ a : Fin M, lam a * ψ (diffKer (E a) (hU_sub (hE_mem a))) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [hdiff_zero a, mul_zero]
    rw [hsum0, add_zero] at happly
    simpa [mul_comm] using happly
  choose cU dU hcU_ne hU_avoid using hhyp_ex
  let L : List ((Fin D → ℝ) × ℝ) :=
    smallSubsets.attach.toList.map fun u => (cU u, dU u)
  have hL : ∀ pr ∈ L, ∃ k : Fin D, pr.1 k ≠ 0 := by
    intro pr hpr
    rcases List.mem_map.mp hpr with ⟨u, _, rfl⟩
    exact hcU_ne u
  rcases exists_rat_pos_sum_lt_avoid_hyperplanes hD_pos L hL with ⟨q, hq_pos, hq_sum_lt, hq_avoid⟩
  -- Build strictly positive rational probability weight vector w : Idx → ℚ
  let w : Idx → ℚ := fun s =>
    (1 - ∑ k : Fin D, q k) / (Ntot : ℚ) +
      ∑ k ∈ Finset.univ.filter (fun k : Fin D => idx k = s), q k
  have hw_posQ : ∀ s : Idx, 0 < w s := by
    intro s
    dsimp [w]
    have hrem : (0 : ℚ) < (1 - ∑ k : Fin D, q k) / (Ntot : ℚ) := by
      have hNpos : (0 : ℚ) < (Ntot : ℚ) := Nat.cast_pos.mpr hNtot_pos
      have hnum : (0 : ℚ) < 1 - ∑ k : Fin D, q k := sub_pos.mpr hq_sum_lt
      exact div_pos hnum hNpos
    have hadd : (0 : ℚ) ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin D => idx k = s), q k :=
      Finset.sum_nonneg fun k _ => le_of_lt (hq_pos k)
    linarith
  have hw_sumQ : ∑ s : Idx, w s = 1 := by
    dsimp [w]
    simp_rw [Finset.sum_add_distrib]
    have hfirst : ∑ _s : Idx, (1 - ∑ k : Fin D, q k) / (Ntot : ℚ) = 1 - ∑ k : Fin D, q k := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hNne : (Ntot : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hNtot_pos)
      change (Ntot : ℚ) * ((1 - ∑ k : Fin D, q k) / (Ntot : ℚ)) = 1 - ∑ k : Fin D, q k
      field_simp [hNne]
    have hsecond : ∑ s : Idx, ∑ k ∈ Finset.univ.filter (fun k : Fin D => idx k = s), q k =
        ∑ k : Fin D, q k :=
      Finset.sum_fiberwise_of_maps_to (fun k _ => Finset.mem_univ (idx k)) q
    rw [hfirst, hsecond]; ring
  let wR : Idx → ℝ := fun s => (w s : ℝ)
  have hwR_pos : ∀ s : Idx, 0 < wR s := fun s => Rat.cast_pos.mpr (hw_posQ s)
  have hwR_sum : ∑ s : Idx, wR s = 1 := by
    dsimp [wR]
    have : ∑ s : Idx, (w s : ℝ) = ((∑ s : Idx, w s : ℚ) : ℝ) := by push_cast; rfl
    rw [this, hw_sumQ, Rat.cast_one]
  have hB_param :
      liftedChannelMatrix r wR =
        B₀ + ∑ k : Fin D, ((q k : ℝ) : ℂ) • (liftedAtomMat r (idx k) - B₀) := by
    unfold liftedChannelMatrix
    have hwR_split : ∀ s : Idx,
        (wR s : ℂ) =
          (((1 - ∑ k : Fin D, (q k : ℝ)) / (Ntot : ℝ) : ℝ) : ℂ) +
            ∑ k ∈ Finset.univ.filter (fun k : Fin D => idx k = s), ((q k : ℝ) : ℂ) := by
      intro s; dsimp [wR, w]; push_cast; rfl
    simp_rw [hwR_split, add_smul, Finset.sum_add_distrib]
    have hpart1 :
        ∑ s : Idx, (((1 - ∑ k : Fin D, (q k : ℝ)) / (Ntot : ℝ) : ℝ) : ℂ) • liftedAtomMat r s =
          ((1 - ∑ k : Fin D, (q k : ℝ) : ℝ) : ℂ) • B₀ := by
      dsimp only [B₀]
      rw [real_smul_matrix_eq_complex_smul, smul_smul, ← Finset.smul_sum]
      congr 1
      rw [← Complex.ofReal_mul, div_eq_mul_inv]
    have hpart2 :
        ∑ s : Idx, (∑ k ∈ Finset.univ.filter (fun k : Fin D => idx k = s), ((q k : ℝ) : ℂ)) •
            liftedAtomMat r s =
          ∑ k : Fin D, ((q k : ℝ) : ℂ) • liftedAtomMat r (idx k) := by
      calc
        ∑ s : Idx, (∑ k ∈ Finset.univ.filter (fun k : Fin D => idx k = s), ((q k : ℝ) : ℂ)) •
              liftedAtomMat r s
            = ∑ s : Idx, ∑ k ∈ Finset.univ.filter (fun k : Fin D => idx k = s),
                ((q k : ℝ) : ℂ) • liftedAtomMat r (idx k) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [(Finset.mem_filter.mp hk).2]
        _ = ∑ k : Fin D, ((q k : ℝ) : ℂ) • liftedAtomMat r (idx k) :=
              Finset.sum_fiberwise_of_maps_to (fun k _ => Finset.mem_univ (idx k)) _
    rw [hpart1, hpart2]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum, sub_smul, one_smul]
    abel
  rcases liftedChannelMatrix_ranks r hr wR hwR_pos hwR_sum with ⟨hcorr, hrank, hopsys⟩
  -- Lower bound: every toroidal decomposition of B has length ≥ D + 1
  have hlb : ∀ M : ℕ, HasToroidalDecomp (liftedChannelMatrix r wR) M → D + 1 ≤ M := by
    intro M hM
    by_contra hlt
    push Not at hlt
    have hMD : M ≤ D := by omega
    rcases hM with ⟨lam, x, hlam_pos, hlam_sum, hx_unim, hB_eq⟩
    have hqB : (liftedFrame r)ᴴ * liftedYChannel r wR * liftedFrame r =
        ∑ a : Fin M, (lam a : ℂ) • Matrix.vecMulVec (x a) (star (x a)) := by
      rw [← liftedChannelMatrix_eq_frame_conj, hB_eq]
    let E : Fin M → Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
      fun a => Matrix.vecMulVec (x a) (star (x a))
    have hE_adm : ∀ a : Fin M, E a ∈ AdmFin := by
      intro a
      rcases (lifted_atoms_unimodular_and_exhaustive r hr).2.2 (x a)
        (fun z => x a ⟨z.val, by omega⟩) (hx_unim a)
        (toroidal_atom_in_range_liftedFrame (liftedYChannel r wR) lam x hlam_pos hqB a) with ⟨s, hs⟩
      exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs.symm⟩
    have hM_pos : 0 < M := by
      by_contra h0
      have hM0 : M = 0 := by omega
      have hsum0 : ∑ a : Fin M, lam a = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have := a.isLt; omega
      linarith
    let U : Finset (Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) := Finset.univ.image E
    have hU_mem : U ∈ smallSubsets := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
      · intro M' hM'; rcases Finset.mem_image.mp hM' with ⟨a, _, rfl⟩; exact hE_adm a
      · exact ⟨E ⟨0, hM_pos⟩, Finset.mem_image.mpr ⟨⟨0, hM_pos⟩, Finset.mem_univ _, rfl⟩⟩
      · exact (Finset.card_image_le).trans (by simp [hMD])
    have hE_in_U : ∀ a : Fin M, E a ∈ U := fun a =>
      Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    have hhit := hU_avoid ⟨U, hU_mem⟩ M lam E hE_in_U hlam_sum (fun k => (q k : ℝ))
      (hB_param.symm.trans hB_eq)
    have hpair_mem : (cU ⟨U, hU_mem⟩, dU ⟨U, hU_mem⟩) ∈ L :=
      List.mem_map.mpr ⟨⟨U, hU_mem⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
    exact hq_avoid _ hpair_mem hhit
  -- Upper bound via Carathéodory support reduction in S (dim = D + 1)
  have hub : ∃ N : ℕ, N ≤ D + 1 ∧ HasToroidalDecomp (liftedChannelMatrix r wR) N := by
    let e : Fin Ntot ≃ Idx := (Fintype.equivFin Idx).symm
    have hB_flat :
        liftedChannelMatrix r wR =
          ∑ a : Fin Ntot, (wR (e a) : ℂ) •
            Matrix.vecMulVec (liftedAtomVec r (e a)) (star (liftedAtomVec r (e a))) := by
      unfold liftedChannelMatrix liftedAtomMat
      exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    rw [hB_flat]
    apply caratheodory_toroidal hr2_pos S (le_of_eq hS_dim)
    · intro a; exact hwR_pos (e a)
    · rw [← hwR_sum]; exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    · intro a μ; exact liftedAtomVec_unimodular r hr (e a) μ
    · intro a; exact hE_mem (e a)
  rcases hub with ⟨N, hN_le, hN_dec⟩
  have hN_eq : N = D + 1 := le_antisymm hN_le (hlb N hN_dec)
  subst hN_eq
  refine ⟨w, hw_posQ, hw_sumQ, hcorr, hrank, hopsys, ?_⟩
  constructor
  · exact (schur_mixed_unitary_iff_toroidal _ hcorr _).mpr hN_dec
  · intro M hM
    exact hlb M ((schur_mixed_unitary_iff_toroidal _ hcorr _).mp hM)

/-! ### Section 2: Theorem 6 — Explicit Composite-Rank Witness at `r = 4` (`N = 10`) -/

private abbrev Idx4 := Fin 2 × Fin 3 × (Fin (4 - 3) → Bool)

private def idx4ToFin12 (s : Idx4) : Fin 12 :=
  ⟨2 * (3 * s.1.val + s.2.1.val) + (if s.2.2 ⟨0, by decide⟩ then 0 else 1), by
    have h1 := s.1.isLt
    have h2 := s.2.1.isLt
    cases s.2.2 ⟨0, by decide⟩ <;> simp <;> omega⟩

private def fin12ToIdx4 (k : Fin 12) : Idx4 :=
  (⟨k.val / 6, by omega⟩, ⟨(k.val % 6) / 2, by omega⟩, fun _ => k.val % 2 == 0)

private def idx4EquivFin12 : Idx4 ≃ Fin 12 where
  toFun := idx4ToFin12
  invFun := fin12ToIdx4
  left_inv := fun ⟨t, j, ε⟩ => by
    ext
    · fin_cases t <;> fin_cases j <;> cases h : ε 0 <;> simp [idx4ToFin12, fin12ToIdx4, h]
    · fin_cases t <;> fin_cases j <;> cases h : ε 0 <;> simp [idx4ToFin12, fin12ToIdx4, h]
    · rename_i i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      fin_cases t <;> fin_cases j <;> cases h : ε 0 <;> simp [idx4ToFin12, fin12ToIdx4, h]
  right_inv := fun k => by
    ext
    dsimp [idx4ToFin12, fin12ToIdx4]
    have hk := k.isLt
    by_cases h : k.val % 2 = 0 <;> simp [h] <;> omega

private lemma r4_param0 : liftParam 4 ⟨0, by decide⟩ = (1 / 2 : ℝ) := by
  unfold liftParam; norm_num

private lemma r4_normSq_shifts :
    Complex.normSq (liftShift 4 0 0 ⟨0, by decide⟩) = 3 / 4 ∧
    Complex.normSq (liftShift 4 0 1 ⟨0, by decide⟩) = 3 / 4 ∧
    Complex.normSq (liftShift 4 0 2 ⟨0, by decide⟩) = 9 / 4 ∧
    Complex.normSq (liftShift 4 1 0 ⟨0, by decide⟩) = 3 / 4 ∧
    Complex.normSq (liftShift 4 1 1 ⟨0, by decide⟩) = 9 / 4 ∧
    Complex.normSq (liftShift 4 1 2 ⟨0, by decide⟩) = 3 / 4 := by
  rcases seedChirp_vals with ⟨v00, v01, v02, v10, v11, v12⟩
  have hre := zeta3_re
  have him := zeta3_im
  have hre2 : (zeta3 ^ 2).re = -(1 / 2 : ℝ) := by
    have := congrArg Complex.re zeta3_sum_zero
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re, hre] at this; linarith
  have him2 : (zeta3 ^ 2).im = -(Real.sqrt 3 / 2) := by
    have := congrArg Complex.im zeta3_sum_zero
    simp only [Complex.add_im, Complex.one_im, Complex.zero_im, him] at this; linarith
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold liftShift; rw [r4_param0]; simp only [v00, v01, v02, v10, v11, v12, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hre, him, hre2, him2]; nlinarith [hsq3])

private lemma r4_rads :
    liftRad 4 0 0 ⟨0, by decide⟩ = Real.sqrt (13 / 12) ∧
    liftRad 4 0 1 ⟨0, by decide⟩ = Real.sqrt (13 / 12) ∧
    liftRad 4 0 2 ⟨0, by decide⟩ = Real.sqrt (7 / 36) ∧
    liftRad 4 1 0 ⟨0, by decide⟩ = Real.sqrt (13 / 12) ∧
    liftRad 4 1 1 ⟨0, by decide⟩ = Real.sqrt (7 / 36) ∧
    liftRad 4 1 2 ⟨0, by decide⟩ = Real.sqrt (13 / 12) := by
  rcases r4_normSq_shifts with ⟨h00, h01, h02, h10, h11, h12⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold liftRad; rw [h00]; norm_num
  · unfold liftRad; rw [h01]; norm_num
  · unfold liftRad; rw [h02]; norm_num
  · unfold liftRad; rw [h10]; norm_num
  · unfold liftRad; rw [h11]; norm_num
  · unfold liftRad; rw [h12]; norm_num

/-- Irrational ratio `ρ = √(39 / 7)` appearing in the 2D nullspace of the 12 `r = 4` atoms. -/
private noncomputable def r4Rho : ℝ := Real.sqrt (39 / 7)

private lemma r4Rho_sq : r4Rho ^ 2 = 39 / 7 := Real.sq_sqrt (by norm_num)

private lemma r4Rho_irrational {p q : ℤ} (h : (p : ℝ) + (q : ℝ) * r4Rho = 0) :
    p = 0 ∧ q = 0 := by
  have hsqR : (7 : ℝ) * (p : ℝ) ^ 2 = 39 * (q : ℝ) ^ 2 := by
    have h1 : (p : ℝ) = -((q : ℝ) * r4Rho) := by linarith
    have h2 : (p : ℝ) ^ 2 = (q : ℝ) ^ 2 * r4Rho ^ 2 := by rw [h1]; ring
    rw [r4Rho_sq] at h2
    linarith
  have hsqZ : 7 * p ^ 2 = 39 * q ^ 2 := by exact_mod_cast hsqR
  have hnat : ∀ n : ℕ, ∀ a b : ℕ, a + b ≤ n → 7 * a ^ 2 = 39 * b ^ 2 → a = 0 ∧ b = 0 := by
    intro n
    induction n with
    | zero => intro a b hab _; omega
    | succ n ih =>
      intro a b hab hEq
      have h7_dvd_39b : 7 ∣ 39 * b ^ 2 := ⟨a ^ 2, hEq.symm⟩
      have h7_prime : Nat.Prime 7 := by decide
      have h7_dvd_b2 : 7 ∣ b ^ 2 := (h7_prime.dvd_mul.mp h7_dvd_39b).resolve_left (by decide)
      have h7_dvd_b : 7 ∣ b := h7_prime.dvd_of_dvd_pow h7_dvd_b2
      rcases h7_dvd_b with ⟨b', rfl⟩
      have h7_dvd_a2 : 7 ∣ a ^ 2 := ⟨39 * b' ^ 2, by linarith⟩
      have h7_dvd_a : 7 ∣ a := h7_prime.dvd_of_dvd_pow h7_dvd_a2
      rcases h7_dvd_a with ⟨a', rfl⟩
      have hEq' : 7 * a' ^ 2 = 39 * b' ^ 2 := by linarith
      by_cases hzero : a' = 0 ∧ b' = 0
      · rcases hzero with ⟨rfl, rfl⟩; simp
      · have hlt : a' + b' ≤ n := by omega
        rcases ih a' b' hlt hEq' with ⟨rfl, rfl⟩
        simp
  have hnat_eq : 7 * p.natAbs ^ 2 = 39 * q.natAbs ^ 2 := by
    have h1 : ((7 * p.natAbs ^ 2 : ℕ) : ℤ) = ((39 * q.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs, sq_abs]; exact hsqZ
    exact_mod_cast h1
  rcases hnat (p.natAbs + q.natAbs) p.natAbs q.natAbs le_rfl hnat_eq with ⟨hp0, hq0⟩
  exact ⟨Int.natAbs_eq_zero.mp hp0, Int.natAbs_eq_zero.mp hq0⟩

/-- Integer encoding of the 12 `r = 4` nullspace rows: `u_k ∈ {±1}` and `v_k = a_k + b_k * ρ`. -/
private def r4UInt (k : Fin 12) : ℤ := if k.val < 6 then 1 else -1

private def r4AInt (k : Fin 12) : ℤ :=
  if k.val = 4 ∨ k.val = 5 ∨ k.val = 8 ∨ k.val = 9 then 0
  else (if k.val < 6 then 1 else -1) * (if k.val % 2 = 0 then 1 else -1)

private def r4BInt (k : Fin 12) : ℤ :=
  if k.val = 4 ∨ k.val = 5 ∨ k.val = 8 ∨ k.val = 9 then
    (if k.val < 6 then 1 else -1) * (if k.val % 2 = 0 then 1 else -1)
  else 0

private def r4WInt (k : Fin 12) : ℤ := (k.val : ℤ) + 1

private def r4RowEq (i j : Fin 12) : Bool :=
  (r4UInt i == r4UInt j) && (r4AInt i == r4AInt j) && (r4BInt i == r4BInt j)

private def r4RowNeg (i j : Fin 12) : Bool :=
  (r4UInt i == -r4UInt j) && (r4AInt i == -r4AInt j) && (r4BInt i == -r4BInt j)

private def r4DetA (i j k : Fin 12) : ℤ :=
  r4WInt i * (r4UInt j * r4AInt k - r4UInt k * r4AInt j) -
  r4WInt j * (r4UInt i * r4AInt k - r4UInt k * r4AInt i) +
  r4WInt k * (r4UInt i * r4AInt j - r4UInt j * r4AInt i)

private def r4DetB (i j k : Fin 12) : ℤ :=
  r4WInt i * (r4UInt j * r4BInt k - r4UInt k * r4BInt j) -
  r4WInt j * (r4UInt i * r4BInt k - r4UInt k * r4BInt i) +
  r4WInt k * (r4UInt i * r4BInt j - r4UInt j * r4BInt i)

/-- Pure-kernel finite verification over all `12³` triples: no 3 distinct `r = 4` weight-zero
lines are concurrent in `ℝ²`. -/
private lemma r4_no_concurrent_triple :
    ∀ i j k : Fin 12, i ≠ j → j ≠ k → i ≠ k →
      (r4RowEq i j = true ∨ r4RowEq i k = true ∨ r4RowEq j k = true) ∨
      (r4RowNeg i j = true ∨ r4RowNeg i k = true ∨ r4RowNeg j k = true) ∨
      (r4DetA i j k ≠ 0 ∨ r4DetB i j k ≠ 0) := by
  decide

private noncomputable def r4NullEven : Idx4 → ℝ := fun s => (r4UInt (idx4ToFin12 s) : ℝ)

private noncomputable def r4NullOdd : Idx4 → ℝ := fun s =>
  (r4AInt (idx4ToFin12 s) : ℝ) + (r4BInt (idx4ToFin12 s) : ℝ) * r4Rho

private lemma r4_nullEven_in_ker :
    ∑ s : Idx4, r4NullEven s • liftedYMat 4 s = 0 := by
  -- Sum over ε first for each seed (t, j):
  --   y(+) + y(-) = -L,  |y(+)|^2 + |y(-)|^2 = 2
  have hpair : ∀ (t : Fin 2) (j : Fin 3),
      (liftedYMat 4 (t, j, fun _ => true) + liftedYMat 4 (t, j, fun _ => false)) =
        Matrix.of fun a b : Fin 4 =>
          if ha : a.val < 3 then
            if hb : b.val < 3 then
              2 * (seedChirp t j ⟨a.val, ha⟩ * star (seedChirp t j ⟨b.val, hb⟩))
            else
              -(seedChirp t j ⟨a.val, ha⟩ * star (liftShift 4 t j ⟨0, by decide⟩))
          else
            if hb : b.val < 3 then
              -(liftShift 4 t j ⟨0, by decide⟩ * star (seedChirp t j ⟨b.val, hb⟩))
            else 2 := by
    have hge3 : ∀ s : Idx4, liftedPreimage 4 s ⟨3, by decide⟩ =
        -(liftShift 4 s.1 s.2.1 ⟨0, by decide⟩ / 2) +
          (if s.2.2 ⟨0, by decide⟩ then (1 : ℂ) else -1) *
            liftOffset 4 s.1 s.2.1 ⟨0, by decide⟩ :=
      fun s => liftedPreimage_ge_three 4 (by decide) s ⟨0, by decide⟩
    intro t j
    ext a b
    simp only [Matrix.add_apply, liftedYMat, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.of_apply]
    by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3
    · simp only [ha, hb, ↓reduceDIte, liftedPreimage_lt_three 4 _ a ha,
        liftedPreimage_lt_three 4 _ b hb]; ring
    · have hb3 : b = ⟨3, by decide⟩ := Fin.ext (by have := b.isLt; change b.val = 3; omega)
      subst hb3
      simp only [ha, hb, ↓reduceDIte, liftedPreimage_lt_three 4 _ a ha, hge3,
        Bool.false_eq_true, ↓reduceIte, star_add, star_neg, star_div₀, star_ofNat, one_mul, neg_mul]
      ring
    · have ha3 : a = ⟨3, by decide⟩ := Fin.ext (by have := a.isLt; change a.val = 3; omega)
      subst ha3
      simp only [ha, hb, ↓reduceDIte, liftedPreimage_lt_three 4 _ b hb, hge3,
        Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul]
      ring
    · have ha3 : a = ⟨3, by decide⟩ := Fin.ext (by have := a.isLt; change a.val = 3; omega)
      have hb3 : b = ⟨3, by decide⟩ := Fin.ext (by have := b.isLt; change b.val = 3; omega)
      subst ha3; subst hb3
      simp only [ha, ↓reduceDIte]
      have hn1 : ‖liftedPreimage 4 (t, j, fun _ => true) ⟨3, by decide⟩‖ = 1 := by
        rw [hge3]
        exact (unit_circle_sol_norm (liftShift_normSq_pos 4 (by decide) t j ⟨0, by decide⟩)
          (liftShift_normSq_lt_four 4 (by decide) t j ⟨0, by decide⟩) true).1
      have hn2 : ‖liftedPreimage 4 (t, j, fun _ => false) ⟨3, by decide⟩‖ = 1 := by
        rw [hge3]
        exact (unit_circle_sol_norm (liftShift_normSq_pos 4 (by decide) t j ⟨0, by decide⟩)
          (liftShift_normSq_lt_four 4 (by decide) t j ⟨0, by decide⟩) false).1
      rw [mul_star_eq_one_of_norm_eq_one hn1, mul_star_eq_one_of_norm_eq_one hn2]
      norm_num
  -- Rewrite sum over Idx4 as sum over t = 0 minus sum over t = 1
  have hsum_split :
      ∑ s : Idx4, r4NullEven s • liftedYMat 4 s =
        (∑ j : Fin 3, (liftedYMat 4 (0, j, fun _ => true) + liftedYMat 4 (0, j, fun _ => false))) -
        (∑ j : Fin 3, (liftedYMat 4 (1, j, fun _ => true) + liftedYMat 4 (1, j, fun _ => false))) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have hbool : ∀ (t : Fin 2) (c : ℝ),
        (∀ j ε, r4NullEven (t, j, ε) = c) →
        ∑ p : Fin 3 × (Fin 1 → Bool), r4NullEven (t, p.1, p.2) • liftedYMat 4 (t, p.1, p.2) =
          c • ∑ j : Fin 3, (liftedYMat 4 (t, j, fun _ => true) + liftedYMat 4 (t, j, fun _ => false)) := by
      intro t c hc
      rw [Fintype.sum_prod_type, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      let eB : (Fin 1 → Bool) ≃ Bool :=
        { toFun := fun f => f ⟨0, by decide⟩
          invFun := fun b _ => b
          left_inv := fun f => by funext i; have : i = ⟨0, by decide⟩ := Fin.ext (by omega); subst this; rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_equiv eB.symm _ _ (fun _ => rfl), Fintype.sum_bool]
      dsimp [eB]
      rw [hc j _, hc j _, smul_add]
    have hc0 : ∀ j ε, r4NullEven (0, j, ε) = 1 := by
      intro j ε; unfold r4NullEven r4UInt idx4ToFin12
      have hj := j.isLt
      cases ε ⟨0, by decide⟩ <;> simp <;> split_ifs <;> omega
    have hc1 : ∀ j ε, r4NullEven (1, j, ε) = -1 := by
      intro j ε; unfold r4NullEven r4UInt idx4ToFin12
      have hj := j.isLt
      cases ε ⟨0, by decide⟩ <;> simp <;> split_ifs <;> omega
    rw [hbool 0 1 hc0, hbool 1 (-1) hc1, one_smul, neg_one_smul, sub_eq_add_neg]
  rw [hsum_split]
  simp_rw [hpair]
  have houter0 := sum_seedChirp_outer 0
  have houter1 := sum_seedChirp_outer 1
  have hdiff_outer : ∀ a b : Fin 3,
      (∑ j : Fin 3, seedChirp 0 j a * star (seedChirp 0 j b)) =
      (∑ j : Fin 3, seedChirp 1 j a * star (seedChirp 1 j b)) := by
    intro a b
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M a b) (houter0.trans houter1.symm)
    simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using h
  ext a b
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.of_apply, Matrix.zero_apply]
  by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3
  · simp only [ha, hb, ↓reduceDIte, ← Finset.mul_sum, hdiff_outer ⟨a.val, ha⟩ ⟨b.val, hb⟩, sub_self]
  · simp only [ha, hb, ↓reduceDIte, liftShift, star_add, star_one, star_mul, Complex.star_def,
      Complex.conj_ofReal, mul_add, mul_one, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin 3, seedChirp 0 j ⟨a.val, ha⟩ = ∑ j : Fin 3, seedChirp 1 j ⟨a.val, ha⟩ := by
      have := hdiff_outer ⟨a.val, ha⟩ 0
      simpa [seedChirp_zero] using this
    have h2 : ∑ j : Fin 3, seedChirp 0 j ⟨a.val, ha⟩ * ((starRingEnd ℂ) (seedChirp 0 j 1) * (liftParam 4 ⟨0, by decide⟩ : ℂ)) =
        ∑ j : Fin 3, seedChirp 1 j ⟨a.val, ha⟩ * ((starRingEnd ℂ) (seedChirp 1 j 1) * (liftParam 4 ⟨0, by decide⟩ : ℂ)) := by
      have h := hdiff_outer ⟨a.val, ha⟩ 1
      calc
        _ = (∑ j : Fin 3, seedChirp 0 j ⟨a.val, ha⟩ * star (seedChirp 0 j 1)) * (liftParam 4 ⟨0, by decide⟩ : ℂ) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by rw [Complex.star_def]; ring
        _ = (∑ j : Fin 3, seedChirp 1 j ⟨a.val, ha⟩ * star (seedChirp 1 j 1)) * (liftParam 4 ⟨0, by decide⟩ : ℂ) := by rw [h]
        _ = _ := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by rw [Complex.star_def]; ring
    rw [h1, h2, sub_self]
  · simp only [ha, hb, ↓reduceDIte, liftShift, add_mul, one_mul, Finset.sum_neg_distrib,
      Finset.sum_add_distrib]
    have h1 : ∑ j : Fin 3, star (seedChirp 0 j ⟨b.val, hb⟩) = ∑ j : Fin 3, star (seedChirp 1 j ⟨b.val, hb⟩) := by
      have := hdiff_outer 0 ⟨b.val, hb⟩
      simpa [seedChirp_zero] using this
    have h2 : ∑ j : Fin 3, (liftParam 4 ⟨0, by decide⟩ : ℂ) * seedChirp 0 j 1 * star (seedChirp 0 j ⟨b.val, hb⟩) =
        ∑ j : Fin 3, (liftParam 4 ⟨0, by decide⟩ : ℂ) * seedChirp 1 j 1 * star (seedChirp 1 j ⟨b.val, hb⟩) := by
      have h := hdiff_outer 1 ⟨b.val, hb⟩
      calc
        _ = (liftParam 4 ⟨0, by decide⟩ : ℂ) * ∑ j : Fin 3, seedChirp 0 j 1 * star (seedChirp 0 j ⟨b.val, hb⟩) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = (liftParam 4 ⟨0, by decide⟩ : ℂ) * ∑ j : Fin 3, seedChirp 1 j 1 * star (seedChirp 1 j ⟨b.val, hb⟩) := by rw [h]
        _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, sub_self]
  · simp [ha, hb]

private lemma r4_nullOdd_in_ker :
    ∑ s : Idx4, r4NullOdd s • liftedYMat 4 s = 0 := by
  -- For each seed (t, j), let α(t,j) := r4NullOdd (t, j, fun _ => true) * (if t = 0 then 1 else -1).
  -- Key identity: α(t, j) * liftRad 4 t j 0 = √(13 / 12) for ALL 6 seeds (t, j)!
  have hscale : ∀ (t : Fin 2) (j : Fin 3),
      (if (t.val + 1 + j.val) % 3 = 0 then r4Rho else 1) * liftRad 4 t j ⟨0, by decide⟩ =
        Real.sqrt (13 / 12) := by
    intro t j
    rcases r4_rads with ⟨r00, r01, r02, r10, r11, r12⟩
    have hprod : r4Rho * Real.sqrt (7 / 36) = Real.sqrt (13 / 12) := by
      unfold r4Rho
      rw [← Real.sqrt_mul (by norm_num)]
      congr 1; norm_num
    fin_cases t <;> fin_cases j
    · dsimp; rw [one_mul]; exact r00
    · dsimp; rw [one_mul]; exact r01
    · change r4Rho * liftRad 4 0 2 ⟨0, by decide⟩ = _; rw [r02]; exact hprod
    · dsimp; rw [one_mul]; exact r10
    · change r4Rho * liftRad 4 1 1 ⟨0, by decide⟩ = _; rw [r11]; exact hprod
    · dsimp; rw [one_mul]; exact r12
  -- Evaluate the difference y(+) ⊗ y(+)^* - y(-) ⊗ y(-)^* scaled by α(t,j)
  have hdiff : ∀ (t : Fin 2) (j : Fin 3),
      let α : ℝ := if (t.val + 1 + j.val) % 3 = 0 then r4Rho else 1
      α • (liftedYMat 4 (t, j, fun _ => true) - liftedYMat 4 (t, j, fun _ => false)) =
        Matrix.of fun a b : Fin 4 =>
          if ha : a.val < 3 then
            if hb : b.val < 3 then 0
            else
              -2 * Complex.I * (Real.sqrt (13 / 12) : ℂ) *
                (seedChirp t j ⟨a.val, ha⟩ * star (liftShift 4 t j ⟨0, by decide⟩))
          else
            if hb : b.val < 3 then
              2 * Complex.I * (Real.sqrt (13 / 12) : ℂ) *
                (liftShift 4 t j ⟨0, by decide⟩ * star (seedChirp t j ⟨b.val, hb⟩))
            else 0 := by
    have hge3 : ∀ s : Idx4, liftedPreimage 4 s ⟨3, by decide⟩ =
        -(liftShift 4 s.1 s.2.1 ⟨0, by decide⟩ / 2) +
          (if s.2.2 ⟨0, by decide⟩ then (1 : ℂ) else -1) *
            liftOffset 4 s.1 s.2.1 ⟨0, by decide⟩ :=
      fun s => liftedPreimage_ge_three 4 (by decide) s ⟨0, by decide⟩
    intro t j α
    ext a b
    simp only [Matrix.smul_apply, Matrix.sub_apply, liftedYMat, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.of_apply]
    have hαr : (α : ℂ) * (liftRad 4 t j ⟨0, by decide⟩ : ℂ) = (Real.sqrt (13 / 12) : ℂ) := by
      rw [← Complex.ofReal_mul, hscale t j]
    by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3
    · simp [ha, hb, liftedPreimage_lt_three 4 _ a ha, liftedPreimage_lt_three 4 _ b hb]
    · have hb3 : b = ⟨3, by decide⟩ := Fin.ext (by have := b.isLt; change b.val = 3; omega)
      subst hb3
      simp only [ha, hb, ↓reduceDIte, liftedPreimage_lt_three 4 _ a ha, hge3,
        Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, Complex.real_smul]
      have hd : star (-(liftShift 4 t j ⟨0, by decide⟩ / 2) + liftOffset 4 t j ⟨0, by decide⟩) -
          star (-(liftShift 4 t j ⟨0, by decide⟩ / 2) + -liftOffset 4 t j ⟨0, by decide⟩) =
          -2 * Complex.I * (liftRad 4 t j ⟨0, by decide⟩ : ℂ) * star (liftShift 4 t j ⟨0, by decide⟩) := by
        unfold liftOffset liftRad
        simp only [star_add, star_neg, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
        ring
      calc
        (α : ℂ) * (seedChirp t j ⟨a.val, ha⟩ * star (-(liftShift 4 t j ⟨0, by decide⟩ / 2) + liftOffset 4 t j ⟨0, by decide⟩) -
            seedChirp t j ⟨a.val, ha⟩ * star (-(liftShift 4 t j ⟨0, by decide⟩ / 2) + -liftOffset 4 t j ⟨0, by decide⟩))
            = (α : ℂ) * (seedChirp t j ⟨a.val, ha⟩ *
                (-2 * Complex.I * (liftRad 4 t j ⟨0, by decide⟩ : ℂ) * star (liftShift 4 t j ⟨0, by decide⟩))) := by
              rw [← mul_sub, hd]
        _ = -2 * Complex.I * ((α : ℂ) * (liftRad 4 t j ⟨0, by decide⟩ : ℂ)) *
              (seedChirp t j ⟨a.val, ha⟩ * star (liftShift 4 t j ⟨0, by decide⟩)) := by ring
        _ = _ := by rw [hαr]; ring
    · have ha3 : a = ⟨3, by decide⟩ := Fin.ext (by have := a.isLt; change a.val = 3; omega)
      subst ha3
      simp only [ha, hb, ↓reduceDIte, liftedPreimage_lt_three 4 _ b hb, hge3,
        Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, Complex.real_smul]
      have hd : (-(liftShift 4 t j ⟨0, by decide⟩ / 2) + liftOffset 4 t j ⟨0, by decide⟩) -
          (-(liftShift 4 t j ⟨0, by decide⟩ / 2) + -liftOffset 4 t j ⟨0, by decide⟩) =
          2 * Complex.I * (liftRad 4 t j ⟨0, by decide⟩ : ℂ) * liftShift 4 t j ⟨0, by decide⟩ := by
        unfold liftOffset liftRad; ring
      calc
        (α : ℂ) * ((-(liftShift 4 t j ⟨0, by decide⟩ / 2) + liftOffset 4 t j ⟨0, by decide⟩) *
              star (seedChirp t j ⟨b.val, hb⟩) -
            (-(liftShift 4 t j ⟨0, by decide⟩ / 2) + -liftOffset 4 t j ⟨0, by decide⟩) *
              star (seedChirp t j ⟨b.val, hb⟩))
            = (α : ℂ) * (2 * Complex.I * (liftRad 4 t j ⟨0, by decide⟩ : ℂ) * liftShift 4 t j ⟨0, by decide⟩ *
              star (seedChirp t j ⟨b.val, hb⟩)) := by
              rw [← sub_mul, hd]
        _ = 2 * Complex.I * ((α : ℂ) * (liftRad 4 t j ⟨0, by decide⟩ : ℂ)) *
              (liftShift 4 t j ⟨0, by decide⟩ * star (seedChirp t j ⟨b.val, hb⟩)) := by ring
        _ = _ := by rw [hαr]
    · have ha3 : a = ⟨3, by decide⟩ := Fin.ext (by have := a.isLt; change a.val = 3; omega)
      have hb3 : b = ⟨3, by decide⟩ := Fin.ext (by have := b.isLt; change b.val = 3; omega)
      subst ha3; subst hb3
      simp only [ha, ↓reduceDIte, Complex.real_smul]
      have hn1 : ‖liftedPreimage 4 (t, j, fun _ => true) ⟨3, by decide⟩‖ = 1 := by
        rw [hge3]
        exact (unit_circle_sol_norm (liftShift_normSq_pos 4 (by decide) t j ⟨0, by decide⟩)
          (liftShift_normSq_lt_four 4 (by decide) t j ⟨0, by decide⟩) true).1
      have hn2 : ‖liftedPreimage 4 (t, j, fun _ => false) ⟨3, by decide⟩‖ = 1 := by
        rw [hge3]
        exact (unit_circle_sol_norm (liftShift_normSq_pos 4 (by decide) t j ⟨0, by decide⟩)
          (liftShift_normSq_lt_four 4 (by decide) t j ⟨0, by decide⟩) false).1
      rw [mul_star_eq_one_of_norm_eq_one hn1, mul_star_eq_one_of_norm_eq_one hn2, sub_self, mul_zero]
  -- Match r4NullOdd (t, j, ε) with sign(t) * sign(ε) * α(t, j)
  have hmatch : ∀ (t : Fin 2) (j : Fin 3) (b : Bool),
      r4NullOdd (t, j, fun _ => b) =
        (if t = 0 then (1 : ℝ) else -1) * (if b then (1 : ℝ) else -1) *
          (if (t.val + 1 + j.val) % 3 = 0 then r4Rho else 1) := by
    intro t j b
    fin_cases t <;> fin_cases j <;> cases b <;>
      simp [r4NullOdd, r4AInt, r4BInt, idx4ToFin12]
  have hsum_split :
      ∑ s : Idx4, r4NullOdd s • liftedYMat 4 s =
        (∑ j : Fin 3, (if (0 + 1 + j.val) % 3 = 0 then r4Rho else 1) •
          (liftedYMat 4 (0, j, fun _ => true) - liftedYMat 4 (0, j, fun _ => false))) -
        (∑ j : Fin 3, (if (1 + 1 + j.val) % 3 = 0 then r4Rho else 1) •
          (liftedYMat 4 (1, j, fun _ => true) - liftedYMat 4 (1, j, fun _ => false))) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have hside : ∀ (t : Fin 2),
        ∑ p : Fin 3 × (Fin 1 → Bool), r4NullOdd (t, p.1, p.2) • liftedYMat 4 (t, p.1, p.2) =
          (if t = 0 then (1 : ℝ) else -1) •
            ∑ j : Fin 3, (if (t.val + 1 + j.val) % 3 = 0 then r4Rho else 1) •
              (liftedYMat 4 (t, j, fun _ => true) - liftedYMat 4 (t, j, fun _ => false)) := by
      intro t
      rw [Fintype.sum_prod_type, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      let eB : (Fin 1 → Bool) ≃ Bool :=
        { toFun := fun f => f ⟨0, by decide⟩
          invFun := fun b _ => b
          left_inv := fun f => by funext i; have : i = ⟨0, by decide⟩ := Fin.ext (by omega); subst this; rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_equiv eB.symm _ _ (fun _ => rfl), Fintype.sum_bool]
      dsimp [eB]
      rw [hmatch t j true, hmatch t j false]
      simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_neg, neg_mul, smul_smul,
        neg_smul, smul_add, smul_neg, sub_eq_add_neg]
    rw [hside 0, hside 1]
    simp [sub_eq_add_neg]
  rw [hsum_split]
  have hdiff0 : ∀ j : Fin 3, (if (0 + 1 + j.val) % 3 = 0 then r4Rho else 1) •
      (liftedYMat 4 (0, j, fun _ => true) - liftedYMat 4 (0, j, fun _ => false)) = _ :=
    fun j => hdiff 0 j
  have hdiff1 : ∀ j : Fin 3, (if (1 + 1 + j.val) % 3 = 0 then r4Rho else 1) •
      (liftedYMat 4 (1, j, fun _ => true) - liftedYMat 4 (1, j, fun _ => false)) = _ :=
    fun j => hdiff 1 j
  simp_rw [hdiff0, hdiff1]
  have hdiff_outer : ∀ a b : Fin 3,
      (∑ j : Fin 3, seedChirp 0 j a * star (seedChirp 0 j b)) =
      (∑ j : Fin 3, seedChirp 1 j a * star (seedChirp 1 j b)) := by
    intro a b
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M a b)
      ((sum_seedChirp_outer 0).trans (sum_seedChirp_outer 1).symm)
    simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using h
  ext a b
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.of_apply, Matrix.zero_apply]
  by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3
  · simp [ha, hb]
  · simp only [ha, hb, ↓reduceDIte, ← Finset.mul_sum, liftShift, star_add, star_one, star_mul,
      Complex.star_def, Complex.conj_ofReal, mul_add, mul_one, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin 3, seedChirp 0 j ⟨a.val, ha⟩ = ∑ j : Fin 3, seedChirp 1 j ⟨a.val, ha⟩ := by
      simpa [seedChirp_zero] using hdiff_outer ⟨a.val, ha⟩ 0
    have h2 : ∑ j : Fin 3, seedChirp 0 j ⟨a.val, ha⟩ * ((starRingEnd ℂ) (seedChirp 0 j 1) * (liftParam 4 ⟨0, by decide⟩ : ℂ)) =
        ∑ j : Fin 3, seedChirp 1 j ⟨a.val, ha⟩ * ((starRingEnd ℂ) (seedChirp 1 j 1) * (liftParam 4 ⟨0, by decide⟩ : ℂ)) := by
      have h := hdiff_outer ⟨a.val, ha⟩ 1
      calc
        _ = (∑ j : Fin 3, seedChirp 0 j ⟨a.val, ha⟩ * star (seedChirp 0 j 1)) * (liftParam 4 ⟨0, by decide⟩ : ℂ) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by rw [Complex.star_def]; ring
        _ = (∑ j : Fin 3, seedChirp 1 j ⟨a.val, ha⟩ * star (seedChirp 1 j 1)) * (liftParam 4 ⟨0, by decide⟩ : ℂ) := by rw [h]
        _ = _ := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by rw [Complex.star_def]; ring
    rw [h1, h2, sub_self]
  · simp only [ha, hb, ↓reduceDIte, ← Finset.mul_sum, liftShift, add_mul, one_mul,
      Finset.sum_add_distrib]
    have h1 : ∑ j : Fin 3, star (seedChirp 0 j ⟨b.val, hb⟩) = ∑ j : Fin 3, star (seedChirp 1 j ⟨b.val, hb⟩) := by
      simpa [seedChirp_zero] using hdiff_outer 0 ⟨b.val, hb⟩
    have h2 : ∑ j : Fin 3, (liftParam 4 ⟨0, by decide⟩ : ℂ) * seedChirp 0 j 1 * star (seedChirp 0 j ⟨b.val, hb⟩) =
        ∑ j : Fin 3, (liftParam 4 ⟨0, by decide⟩ : ℂ) * seedChirp 1 j 1 * star (seedChirp 1 j ⟨b.val, hb⟩) := by
      have h := hdiff_outer 1 ⟨b.val, hb⟩
      calc
        _ = (liftParam 4 ⟨0, by decide⟩ : ℂ) * ∑ j : Fin 3, seedChirp 0 j 1 * star (seedChirp 0 j ⟨b.val, hb⟩) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = (liftParam 4 ⟨0, by decide⟩ : ℂ) * ∑ j : Fin 3, seedChirp 1 j 1 * star (seedChirp 1 j ⟨b.val, hb⟩) := by rw [h]
        _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, sub_self]
  · simp [ha, hb]

/-- Theorem 6 (Explicit composite-rank witness at `r = 4` — proved unconditionally):
The explicit rational weight vector `(1, 2, …, 12) / 78` yields an `8 × 8` Schur correlation
matrix of Choi rank `4`, operator-system dimension `7`, and exact mixed-unitary rank `10`. -/
theorem r4_explicit_rank_ten :
    IsCorrelationMatrix (liftedChannelMatrix 4 r4WitnessWeights) ∧
    (liftedChannelMatrix 4 r4WitnessWeights).rank = 4 ∧
    (hadamard (liftedChannelMatrix 4 r4WitnessWeights)
      ((liftedChannelMatrix 4 r4WitnessWeights).map star)).rank = 7 ∧
    IsMixedUnitaryRank (liftedChannelMatrix 4 r4WitnessWeights) 10 := by
  classical
  have hw_eq : ∀ s : Idx4, r4WitnessWeights s = (r4WInt (idx4ToFin12 s) : ℝ) / 78 := by
    intro s
    unfold r4WitnessWeights r4WInt idx4ToFin12
    push_cast
    rfl
  have hw_pos : ∀ s : Idx4, 0 < r4WitnessWeights s := by
    intro s; rw [hw_eq]
    have : (0 : ℝ) < (r4WInt (idx4ToFin12 s) : ℝ) := by
      unfold r4WInt; positivity
    positivity
  have hw_sum : ∑ s : Idx4, r4WitnessWeights s = 1 := by
    have heq : ∑ s : Idx4, r4WitnessWeights s = ∑ k : Fin 12, ((k.val + 1 : ℕ) : ℝ) / 78 :=
      Fintype.sum_equiv idx4EquivFin12 _ _ (fun s => by
        dsimp [idx4EquivFin12]; rw [hw_eq]; unfold r4WInt; push_cast; rfl)
    rw [heq, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    norm_num
  rcases liftedChannelMatrix_ranks 4 (by decide) r4WitnessWeights hw_pos hw_sum with
    ⟨hcorr, hrank, hopsys⟩
  -- Characterize the 2D kernel of the 12 liftedYMat 4 atoms
  let spanMap4 : (Idx4 → ℝ) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
    { toFun := fun c => ∑ s : Idx4, c s • liftedYMat 4 s
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun α c => by simp [smul_smul, Finset.smul_sum] }
  have hrange4 : LinearMap.range spanMap4 = liftedYSpan 4 := by
    ext M
    rw [LinearMap.mem_range, liftedYSpan, Finsupp.mem_span_range_iff_exists_finsupp]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨Finsupp.equivFunOnFinite.symm c, by simp [spanMap4, Finsupp.sum_fintype]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨fun s => c s, by simp [spanMap4, Finsupp.sum_fintype]⟩
  have hker_dim4 : Module.finrank ℝ (LinearMap.ker spanMap4) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker spanMap4
    have hcard : Fintype.card Idx4 = 12 := by
      rw [Fintype.card_congr idx4EquivFin12, Fintype.card_fin]
    rw [Module.finrank_pi, hcard, hrange4, finrank_liftedYSpan_eq 4 (by decide)] at hrn
    omega
  let K2 : Submodule ℝ (Idx4 → ℝ) := Submodule.span ℝ {r4NullEven, r4NullOdd}
  have hK2_le : K2 ≤ LinearMap.ker spanMap4 := by
    refine Submodule.span_le.mpr ?_
    rintro v (rfl | rfl)
    · exact r4_nullEven_in_ker
    · exact r4_nullOdd_in_ker
  have hK2_li : LinearIndependent ℝ ![r4NullEven, r4NullOdd] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrArg (fun f : Idx4 → ℝ => f (0, 0, fun _ => true)) hc
    have h1 := congrArg (fun f : Idx4 → ℝ => f (0, 0, fun _ => false)) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, r4NullEven, r4NullOdd,
      r4UInt, r4AInt, r4BInt, idx4ToFin12] at h0 h1
    norm_num at h0 h1
    intro i; fin_cases i <;> dsimp <;> linarith
  have hK2_dim : Module.finrank ℝ K2 = 2 := by
    have hrng : Set.range ![r4NullEven, r4NullOdd] = {r4NullEven, r4NullOdd} := by
      ext x; simp [or_comm]
    rw [show K2 = Submodule.span ℝ (Set.range ![r4NullEven, r4NullOdd]) by rw [hrng],
      finrank_span_eq_card hK2_li, Fintype.card_fin]
  have hker_eq : LinearMap.ker spanMap4 = K2 :=
    (Submodule.eq_of_le_of_finrank_eq hK2_le (hK2_dim.trans hker_dim4.symm)).symm
  -- Lower bound: no toroidal decomposition has length ≤ 9
  have hlb : ∀ M : ℕ, HasToroidalDecomp (liftedChannelMatrix 4 r4WitnessWeights) M → 10 ≤ M := by
    intro M hM
    by_contra hlt
    push Not at hlt
    rcases hM with ⟨lam0, x, hlam0_pos, _, hx_unim, hB_eq⟩
    have hqB : (liftedFrame 4)ᴴ * liftedYChannel 4 r4WitnessWeights * liftedFrame 4 =
        ∑ a : Fin M, (lam0 a : ℂ) • Matrix.vecMulVec (x a) (star (x a)) := by
      rw [← liftedChannelMatrix_eq_frame_conj, hB_eq]
    have hg_ex : ∀ a : Fin M, ∃ s : Idx4, Matrix.vecMulVec (x a) (star (x a)) = liftedAtomMat 4 s :=
      fun a => (lifted_atoms_unimodular_and_exhaustive 4 (by decide)).2.2 (x a)
        (fun z => x a ⟨z.val, by omega⟩) (hx_unim a)
        (toroidal_atom_in_range_liftedFrame (liftedYChannel 4 r4WitnessWeights) lam0 x hlam0_pos hqB a)
    choose g hg using hg_ex
    let lam : Idx4 → ℝ := fun s => ∑ a ∈ Finset.univ.filter (fun a : Fin M => g a = s), lam0 a
    have hB_lam : liftedChannelMatrix 4 lam = liftedChannelMatrix 4 r4WitnessWeights := by
      rw [hB_eq]
      unfold liftedChannelMatrix
      calc
        ∑ s : Idx4, (lam s : ℂ) • liftedAtomMat 4 s
            = ∑ s : Idx4, ∑ a ∈ Finset.univ.filter (fun a : Fin M => g a = s),
                (lam0 a : ℂ) • liftedAtomMat 4 (g a) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              dsimp [lam]; rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
        _ = ∑ a : Fin M, (lam0 a : ℂ) • liftedAtomMat 4 (g a) :=
              Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_univ (g a)) _
        _ = ∑ a : Fin M, (lam0 a : ℂ) • Matrix.vecMulVec (x a) (star (x a)) :=
              Finset.sum_congr rfl fun a _ => by rw [hg a]
    let δ : Idx4 → ℝ := fun s => lam s - r4WitnessWeights s
    have hδ_ker : δ ∈ LinearMap.ker spanMap4 := by
      rw [LinearMap.mem_ker]
      apply liftedFrameConjLin_injective 4
      rw [map_zero]
      change (liftedFrame 4)ᴴ * (∑ s : Idx4, δ s • liftedYMat 4 s) * liftedFrame 4 = 0
      have hrew : (liftedFrame 4)ᴴ * (∑ s : Idx4, δ s • liftedYMat 4 s) * liftedFrame 4 =
          liftedChannelMatrix 4 lam - liftedChannelMatrix 4 r4WitnessWeights := by
        unfold liftedChannelMatrix
        simp only [real_smul_matrix_eq_complex_smul, Matrix.mul_sum, Matrix.sum_mul,
          Matrix.mul_smul, Matrix.smul_mul, ← liftedAtomMat_eq_frame_conj]
        simp only [δ, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
      rw [hrew, hB_lam, sub_self]
    rw [hker_eq] at hδ_ker
    rw [Submodule.mem_span_pair] at hδ_ker
    rcases hδ_ker with ⟨c₁, c₂, hc_eq⟩
    -- At least 3 indices in Fin 12 lie outside the image of g (card ≤ M ≤ 9)
    let img12 : Finset (Fin 12) := Finset.univ.image (fun a : Fin M => idx4ToFin12 (g a))
    have himg_card : img12.card ≤ 9 := (Finset.card_image_le).trans (by simp; omega)
    let zeros : Finset (Fin 12) := Finset.univ \ img12
    have hzeros_card : 3 ≤ zeros.card := by
      have hsub : img12 ⊆ Finset.univ := Finset.subset_univ _
      have hcard : zeros.card = (Finset.univ : Finset (Fin 12)).card - img12.card :=
        Finset.card_sdiff_of_subset hsub
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      omega
    have h2 : 2 < zeros.card := by omega
    rcases Finset.two_lt_card.mp h2 with ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩
    have hzero_eq : ∀ idx ∈ zeros,
        (r4WInt idx : ℝ) + (78 * c₁) * (r4UInt idx : ℝ) +
          (78 * c₂) * ((r4AInt idx : ℝ) + (r4BInt idx : ℝ) * r4Rho) = 0 := by
      intro idx hidx
      have hnot : idx ∉ img12 := (Finset.mem_sdiff.mp hidx).2
      let s : Idx4 := fin12ToIdx4 idx
      have hs_idx : idx4ToFin12 s = idx := idx4EquivFin12.right_inv idx
      have hlam0 : lam s = 0 := by
        dsimp [lam]
        refine Finset.sum_eq_zero fun a ha => ?_
        exfalso
        have hga : g a = s := (Finset.mem_filter.mp ha).2
        apply hnot
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by rw [hga, hs_idx]⟩
      have hδs := congrArg (fun f : Idx4 → ℝ => f s) hc_eq
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, δ, hlam0, zero_sub, hw_eq,
        r4NullEven, r4NullOdd, hs_idx] at hδs
      linarith
    have ei := hzero_eq i hi
    have ej := hzero_eq j hj
    have ek := hzero_eq k hk
    have hrowEq_absurd : ∀ x y : Fin 12, x ≠ y → r4RowEq x y = true →
        ((r4WInt x : ℝ) + (78 * c₁) * (r4UInt x : ℝ) + (78 * c₂) * ((r4AInt x : ℝ) + (r4BInt x : ℝ) * r4Rho) = 0) →
        ((r4WInt y : ℝ) + (78 * c₁) * (r4UInt y : ℝ) + (78 * c₂) * ((r4AInt y : ℝ) + (r4BInt y : ℝ) * r4Rho) = 0) →
        False := by
      intro x y hxy hre ex ey
      simp only [r4RowEq, Bool.and_eq_true, beq_iff_eq] at hre
      rcases hre with ⟨⟨hu, ha⟩, hb⟩
      rw [hu, ha, hb] at ex
      have hw : (r4WInt x : ℝ) = (r4WInt y : ℝ) := by linarith
      have hwZ : r4WInt x = r4WInt y := by exact_mod_cast hw
      unfold r4WInt at hwZ
      exact hxy (Fin.ext (by omega))
    have hrowNeg_absurd : ∀ x y : Fin 12, r4RowNeg x y = true →
        ((r4WInt x : ℝ) + (78 * c₁) * (r4UInt x : ℝ) + (78 * c₂) * ((r4AInt x : ℝ) + (r4BInt x : ℝ) * r4Rho) = 0) →
        ((r4WInt y : ℝ) + (78 * c₁) * (r4UInt y : ℝ) + (78 * c₂) * ((r4AInt y : ℝ) + (r4BInt y : ℝ) * r4Rho) = 0) →
        False := by
      intro x y hrn ex ey
      simp only [r4RowNeg, Bool.and_eq_true, beq_iff_eq] at hrn
      rcases hrn with ⟨⟨hu, ha⟩, hb⟩
      rw [hu, ha, hb] at ex
      push_cast at ex
      have hw : (r4WInt x : ℝ) + (r4WInt y : ℝ) = 0 := by linarith
      have hpos_x : (0 : ℝ) < (r4WInt x : ℝ) := by unfold r4WInt; positivity
      have hpos_y : (0 : ℝ) < (r4WInt y : ℝ) := by unfold r4WInt; positivity
      linarith
    rcases r4_no_concurrent_triple i j k hij hjk hik with (h1 | h1 | h1) | (h2 | h2 | h2) | hdet
    · exact hrowEq_absurd i j hij h1 ei ej
    · exact hrowEq_absurd i k hik h1 ei ek
    · exact hrowEq_absurd j k hjk h1 ej ek
    · exact hrowNeg_absurd i j h2 ei ej
    · exact hrowNeg_absurd i k h2 ei ek
    · exact hrowNeg_absurd j k h2 ej ek
    · -- Determinant identity: det([w, u, a + b*ρ]) = 0 ⇒ r4DetA + r4DetB * ρ = 0
      have hdet0 : (r4DetA i j k : ℝ) + (r4DetB i j k : ℝ) * r4Rho = 0 := by
        unfold r4DetA r4DetB
        push_cast
        set X := 78 * c₁
        set Y := 78 * c₂
        set vi := (r4AInt i : ℝ) + (r4BInt i : ℝ) * r4Rho
        set vj := (r4AInt j : ℝ) + (r4BInt j : ℝ) * r4Rho
        set vk := (r4AInt k : ℝ) + (r4BInt k : ℝ) * r4Rho
        linear_combination
          ((r4UInt j : ℝ) * vk - (r4UInt k : ℝ) * vj) * ei -
          ((r4UInt i : ℝ) * vk - (r4UInt k : ℝ) * vi) * ej +
          ((r4UInt i : ℝ) * vj - (r4UInt j : ℝ) * vi) * ek
      rcases r4Rho_irrational hdet0 with ⟨hA0, hB0⟩
      rcases hdet with hA | hB
      · exact hA hA0
      · exact hB hB0
  -- Upper bound via Carathéodory support reduction in the 10-dimensional atom span
  let S4 : Submodule ℝ (Matrix (Fin 8) (Fin 8) ℂ) :=
    Submodule.span ℝ (Set.range (liftedAtomMat 4))
  have hS4_dim : Module.finrank ℝ S4 = 10 := by
    have h := lifted_span_finrank_eq 4 (by decide)
    simpa [S4] using h
  have hub : ∃ N : ℕ, N ≤ 10 ∧ HasToroidalDecomp (liftedChannelMatrix 4 r4WitnessWeights) N := by
    have hB_flat :
        liftedChannelMatrix 4 r4WitnessWeights =
          ∑ a : Fin 12, (r4WitnessWeights (idx4EquivFin12.symm a) : ℂ) •
            Matrix.vecMulVec (liftedAtomVec 4 (idx4EquivFin12.symm a))
              (star (liftedAtomVec 4 (idx4EquivFin12.symm a))) := by
      unfold liftedChannelMatrix liftedAtomMat
      exact (Fintype.sum_equiv idx4EquivFin12.symm _ _ (fun _ => rfl)).symm
    rw [hB_flat]
    apply caratheodory_toroidal (by decide) S4 (le_of_eq hS4_dim)
    · intro a; exact hw_pos _
    · rw [← hw_sum]; exact Fintype.sum_equiv idx4EquivFin12.symm _ _ (fun _ => rfl)
    · intro a μ; exact liftedAtomVec_unimodular 4 (by decide) _ μ
    · intro a; exact Submodule.subset_span ⟨_, rfl⟩
  rcases hub with ⟨N, hN_le, hN_dec⟩
  have hN_eq : N = 10 := le_antisymm hN_le (hlb N hN_dec)
  subst hN_eq
  refine ⟨hcorr, hrank, hopsys, ?_⟩
  constructor
  · exact (schur_mixed_unitary_iff_toroidal _ hcorr _).mpr hN_dec
  · intro M hM
    exact hlb M ((schur_mixed_unitary_iff_toroidal _ hcorr _).mp hM)

end SchurMixedUnitaryRankAllRanks
