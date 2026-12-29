-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NonreciprocalMaxwell.Defs

/-!
# Hilbert-Space & Operator Bridge Lemmas (Theorems 1 & 3)

Closes every intermediate derivation step between the physical volume/operator hypotheses
and the main theorem statements of Theorems 1 and 3:
1. Paired-Bloch cross-sector bilinear bound derived from sectorwise Poynting balance +
   cross-sector Lorentz volume identity (Section 2).
2. Isolated-body operator passivity bound `‖W₁^{1/2} T₁‖ ≤ √ζ₁` derived from
   `Im_H(-T₁⁻¹) ⪰ W₁` without reciprocity (Theorem 3(1) Step 1).
3. Full-system dimensionless passivity `Im_H U ⪰ U† U` and `‖U₁₂ v‖² + ‖U₂₂ v‖² ≤ Im⟨v, U₂₂ v⟩`
   derived from `Im_H(-U⁻¹) ⪰ I` without reciprocity (Theorem 3(1) Step 1).
4. Exact block factorization `U₁₂ = (W₁^{1/2} T₁) ∘L G₀₁₂ ∘L W₂^{-1/2} ∘L U₂₂` derived from
   `(χ⁻¹ - G₀) T_full = I` (Theorem 3(1) Step 1).
5. Infinite-dimensional Hilbert-space resolvent identity
   `G - Gᵀ = G ∘L (χ - χᵀ) ∘L Gᵀ` (Theorem 3(3) Step 3).
6. Block Green's-operator passivity `Im_H(G) ⪰ G (Im_H χ) Gᴴ` and diagonal-block
   passivity `Im_H(G_AA) ⪰ G_AA V_A G_AAᴴ` derived from `(1 - G₀ χ) G = G₀` and `Im_H G₀ ⪰ 0`
   (Theorem 3(3) Step 3).
-/

@[expose] public section

namespace NonreciprocalMaxwell

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory

/-! ## 1. Paired-Bloch Cross-Sector Bilinear Bound from Sectorwise Poynting & Lorentz -/

/-- AM-GM integral Cauchy–Schwarz for nonnegative integrable functions (self-contained, no `Lp`). -/
private lemma integral_sqrt_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf0 : ∀ᵐ r ∂μ, 0 ≤ f r) (hg0 : ∀ᵐ r ∂μ, 0 ≤ g r)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun r => Real.sqrt (f r) * Real.sqrt (g r)) μ) :
    ∫ r, Real.sqrt (f r) * Real.sqrt (g r) ∂μ ≤
      Real.sqrt (∫ r, f r ∂μ) * Real.sqrt (∫ r, g r ∂μ) := by
  set If := ∫ r, f r ∂μ
  set Ig := ∫ r, g r ∂μ
  have hIf : 0 ≤ If := integral_nonneg_of_ae hf0
  have hIg : 0 ≤ Ig := integral_nonneg_of_ae hg0
  have hAMGM : ∀ t : ℝ, 0 < t →
      ∫ r, Real.sqrt (f r) * Real.sqrt (g r) ∂μ ≤ (t / 2) * If + (1 / (2 * t)) * Ig := by
    intro t ht
    have hpt : ∀ᵐ r ∂μ, Real.sqrt (f r) * Real.sqrt (g r) ≤
        (t / 2) * f r + (1 / (2 * t)) * g r := by
      filter_upwards [hf0, hg0] with r hfr hgr
      have hsq : 0 ≤ (t * Real.sqrt (f r) - Real.sqrt (g r)) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt (f r) ^ 2 = f r := Real.sq_sqrt hfr
      have h2 : Real.sqrt (g r) ^ 2 = g r := Real.sq_sqrt hgr
      have h3 : 2 * t * (Real.sqrt (f r) * Real.sqrt (g r)) ≤ t ^ 2 * f r + g r := by
        nlinarith [hsq, h1, h2]
      have h4 := div_le_div_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 2 * t)
      have hl : 2 * t * (Real.sqrt (f r) * Real.sqrt (g r)) / (2 * t) =
          Real.sqrt (f r) * Real.sqrt (g r) := by field_simp [ht.ne']
      have hr : (t ^ 2 * f r + g r) / (2 * t) = (t / 2) * f r + (1 / (2 * t)) * g r := by
        field_simp [ht.ne']
      linarith
    have hint := (hf.const_mul (t / 2)).add (hg.const_mul (1 / (2 * t)))
    calc ∫ r, Real.sqrt (f r) * Real.sqrt (g r) ∂μ
        ≤ ∫ r, ((t / 2) * f r + (1 / (2 * t)) * g r) ∂μ := integral_mono_ae hfg hint hpt
      _ = (t / 2) * If + (1 / (2 * t)) * Ig := by
          rw [integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul,
            integral_const_mul]
  by_cases hIf0 : If = 0
  · rw [hIf0, Real.sqrt_zero, zero_mul]
    by_contra hlt
    push Not at hlt
    set I := ∫ r, Real.sqrt (f r) * Real.sqrt (g r) ∂μ
    have ht_pos : 0 < (Ig + 1) / I := by positivity
    have h1 := hAMGM ((Ig + 1) / I) ht_pos
    rw [hIf0, mul_zero, zero_add] at h1
    have h2 : 1 / (2 * ((Ig + 1) / I)) * Ig = I * Ig / (2 * (Ig + 1)) := by
      field_simp [hlt.ne', (show (0 : ℝ) < Ig + 1 by linarith).ne']
    rw [h2] at h1
    have h3 : I * Ig / (2 * (Ig + 1)) < I := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  · by_cases hIg0 : Ig = 0
    · rw [hIg0, Real.sqrt_zero, mul_zero]
      by_contra hlt
      push Not at hlt
      set I := ∫ r, Real.sqrt (f r) * Real.sqrt (g r) ∂μ
      have ht_pos : 0 < I / (If + 1) := by positivity
      have h1 := hAMGM (I / (If + 1)) ht_pos
      rw [hIg0, mul_zero, add_zero] at h1
      have h2 : I / (If + 1) / 2 * If = I * If / (2 * (If + 1)) := by
        field_simp [(show (0 : ℝ) < If + 1 by linarith).ne']
      rw [h2] at h1
      have h3 : I * If / (2 * (If + 1)) < I := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    · have hIf_pos : 0 < If := lt_of_le_of_ne hIf (Ne.symm hIf0)
      have hIg_pos : 0 < Ig := lt_of_le_of_ne hIg (Ne.symm hIg0)
      set t := Real.sqrt Ig / Real.sqrt If
      have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr hIg_pos) (Real.sqrt_pos.mpr hIf_pos)
      have h1 := hAMGM t ht_pos
      have hcalc : (t / 2) * If + (1 / (2 * t)) * Ig = Real.sqrt If * Real.sqrt Ig := by
        dsimp [t]
        have hs1 : Real.sqrt If ≠ 0 := (Real.sqrt_pos.mpr hIf_pos).ne'
        have hs2 : Real.sqrt Ig ≠ 0 := (Real.sqrt_pos.mpr hIg_pos).ne'
        field_simp [hs1, hs2]
        have hsq1 : Real.sqrt If ^ 2 = If := Real.sq_sqrt hIf
        have hsq2 : Real.sqrt Ig ^ 2 = Ig := Real.sq_sqrt hIg
        nlinarith
      linarith

/-- Paired-Bloch cross-sector bilinear bound derived directly from full-cell sectorwise
Poynting passivity on `H₊` and `H₋` plus the full-cell cross-sector Lorentz volume identity
(Appendix A), explicitly proving the restriction to `Ω_NR` and opposite Bloch phase cancellation. -/
theorem theorem1_paired_bloch_from_poynting_lorentz
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Ω_NR : Set Ω) (hΩ_meas : MeasurableSet Ω_NR)
    (J : RealStructure H) (Sp Sm : H →L[ℂ] H)
    (ω Γ : ℝ) (hω : 0 < ω) (hΓ : 0 ≤ Γ)
    (M : Ω → Matrix (Fin 6) (Fin 6) ℂ)
    (Ψp Ψm : H → Ω → (Fin 6 → ℂ))
    (hPass : ∀ᵐ r ∂μ, IsPassiveMatrix (M r))
    (hGamma : ∀ᵐ r ∂(μ.restrict Ω_NR), SatisfiesPointwiseGamma (M r) Γ)
    (hRecipOut : ∀ᵐ r ∂(μ.restrict Ω_NRᶜ), nonrecTensor (M r) = 0)
    (hPoyntingP : ∀ ap : H,
      Integrable (fun r => dissipQuad (M r) (Ψp ap r)) μ ∧
      ω * ∫ r, dissipQuad (M r) (Ψp ap r) ∂μ = ‖ap‖ ^ 2 - ‖Sp ap‖ ^ 2)
    (hPoyntingM : ∀ bm : H,
      Integrable (fun r => dissipQuad (M r) (Ψm bm r)) μ ∧
      ω * ∫ r, dissipQuad (M r) (Ψm bm r) ∂μ = ‖bm‖ ^ 2 - ‖Sm bm‖ ^ 2)
    (hLorentzCross : ∀ (ap bm : H),
      Integrable (fun r => dotProduct (Ψm bm r) ((nonrecTensor (M r)).mulVec (Ψp ap r))) μ ∧
      Integrable (fun r => Real.sqrt (dissipQuad (M r) (Ψm bm r)) *
        Real.sqrt (dissipQuad (M r) (Ψp ap r))) (μ.restrict Ω_NR) ∧
      bilForm J bm ((Sp - opTranspose J Sm) ap) =
        (Complex.I * (ω : ℂ) / 2) *
          ∫ r, dotProduct (Ψm bm r) ((nonrecTensor (M r)).mulVec (Ψp ap r)) ∂μ) :
    (∀ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ))) = 1) ∧
    ∀ (ap bm : H),
      ‖bilForm J bm ((Sp - opTranspose J Sm) ap)‖ ≤
        Γ * Real.sqrt (‖bm‖ ^ 2 - ‖Sm bm‖ ^ 2) * Real.sqrt (‖ap‖ ^ 2 - ‖Sp ap‖ ^ 2) := by
  refine ⟨fun θ => by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero], ?_⟩
  intro ap bm
  let μNR : Measure Ω := μ.restrict Ω_NR
  have hM : ∀ᵐ r ∂μNR, IsPassiveMatrix (M r) ∧ SatisfiesPointwiseGamma (M r) Γ :=
    (ae_restrict_of_ae hPass).and hGamma
  rcases hLorentzCross ap bm with ⟨hIntL_full, hIntSq, hEq_full⟩
  rcases hPoyntingP ap with ⟨hIntP_full, hPP_full⟩
  rcases hPoyntingM bm with ⟨hIntM_full, hPM_full⟩
  have hIntP : Integrable (fun r => dissipQuad (M r) (Ψp ap r)) μNR := hIntP_full.restrict
  have hIntM : Integrable (fun r => dissipQuad (M r) (Ψm bm r)) μNR := hIntM_full.restrict
  have hIntL : Integrable (fun r => dotProduct (Ψm bm r) ((nonrecTensor (M r)).mulVec (Ψp ap r))) μNR :=
    hIntL_full.restrict
  have hNonnegP_full : ∀ᵐ r ∂μ, 0 ≤ dissipQuad (M r) (Ψp ap r) :=
    hPass.mono fun r hr => (Complex.nonneg_iff.mp (hr.dotProduct_mulVec_nonneg (Ψp ap r))).1
  have hNonnegM_full : ∀ᵐ r ∂μ, 0 ≤ dissipQuad (M r) (Ψm bm r) :=
    hPass.mono fun r hr => (Complex.nonneg_iff.mp (hr.dotProduct_mulVec_nonneg (Ψm bm r))).1
  have hPP : ω * ∫ r, dissipQuad (M r) (Ψp ap r) ∂μNR ≤ ‖ap‖ ^ 2 - ‖Sp ap‖ ^ 2 := by
    have hle : ∫ r in Ω_NR, dissipQuad (M r) (Ψp ap r) ∂μ ≤
        ∫ r, dissipQuad (M r) (Ψp ap r) ∂μ :=
      MeasureTheory.setIntegral_le_integral hIntP_full hNonnegP_full
    calc ω * ∫ r, dissipQuad (M r) (Ψp ap r) ∂μNR
        ≤ ω * ∫ r, dissipQuad (M r) (Ψp ap r) ∂μ := mul_le_mul_of_nonneg_left hle hω.le
      _ = ‖ap‖ ^ 2 - ‖Sp ap‖ ^ 2 := hPP_full
  have hPM : ω * ∫ r, dissipQuad (M r) (Ψm bm r) ∂μNR ≤ ‖bm‖ ^ 2 - ‖Sm bm‖ ^ 2 := by
    have hle : ∫ r in Ω_NR, dissipQuad (M r) (Ψm bm r) ∂μ ≤
        ∫ r, dissipQuad (M r) (Ψm bm r) ∂μ :=
      MeasureTheory.setIntegral_le_integral hIntM_full hNonnegM_full
    calc ω * ∫ r, dissipQuad (M r) (Ψm bm r) ∂μNR
        ≤ ω * ∫ r, dissipQuad (M r) (Ψm bm r) ∂μ := mul_le_mul_of_nonneg_left hle hω.le
      _ = ‖bm‖ ^ 2 - ‖Sm bm‖ ^ 2 := hPM_full
  have hEq : bilForm J bm ((Sp - opTranspose J Sm) ap) =
      (Complex.I * (ω : ℂ) / 2) *
        ∫ r, dotProduct (Ψm bm r) ((nonrecTensor (M r)).mulVec (Ψp ap r)) ∂μNR := by
    let hfun : Ω → ℂ := fun r => dotProduct (Ψm bm r) ((nonrecTensor (M r)).mulVec (Ψp ap r))
    have hcompl0 : ∫ r in Ω_NRᶜ, hfun r ∂μ = 0 := by
      apply MeasureTheory.integral_eq_zero_of_ae
      filter_upwards [hRecipOut] with r hr
      simp [hfun, hr]
    have hsplit : ∫ r, hfun r ∂μ = ∫ r in Ω_NR, hfun r ∂μ := by
      have hadd := MeasureTheory.integral_add_compl hΩ_meas hIntL_full
      rw [hcompl0, add_zero] at hadd
      exact hadd.symm
    rw [hEq_full, hsplit]
  have hNonnegP : ∀ᵐ r ∂μNR, 0 ≤ dissipQuad (M r) (Ψp ap r) := ae_restrict_of_ae hNonnegP_full
  have hNonnegM : ∀ᵐ r ∂μNR, 0 ≤ dissipQuad (M r) (Ψm bm r) := ae_restrict_of_ae hNonnegM_full
  have hPt : ∀ᵐ r ∂μNR,
      ‖dotProduct (Ψm bm r) ((nonrecTensor (M r)).mulVec (Ψp ap r))‖ ≤
        (2 * Γ) * (Real.sqrt (dissipQuad (M r) (Ψm bm r)) *
          Real.sqrt (dissipQuad (M r) (Ψp ap r))) := by
    filter_upwards [hM] with r hr
    have h1 := hr.2.2 (Ψm bm r) (Ψp ap r)
    linarith
  have hNormFac : ‖Complex.I * (ω : ℂ) / 2‖ = ω / 2 := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hω.le, Complex.norm_ofNat]
  have hCS := integral_sqrt_mul_le hNonnegM hNonnegP hIntM hIntP hIntSq
  have hIntBound :
      ∫ r, ‖dotProduct (Ψm bm r) ((nonrecTensor (M r)).mulVec (Ψp ap r))‖ ∂μNR ≤
        (2 * Γ) * (Real.sqrt (∫ r, dissipQuad (M r) (Ψm bm r) ∂μNR) *
          Real.sqrt (∫ r, dissipQuad (M r) (Ψp ap r) ∂μNR)) := by
    calc ∫ r, ‖dotProduct (Ψm bm r) ((nonrecTensor (M r)).mulVec (Ψp ap r))‖ ∂μNR
        ≤ ∫ r, (2 * Γ) * (Real.sqrt (dissipQuad (M r) (Ψm bm r)) *
            Real.sqrt (dissipQuad (M r) (Ψp ap r))) ∂μNR :=
          integral_mono_ae hIntL.norm (hIntSq.const_mul _) hPt
      _ = (2 * Γ) * ∫ r, (Real.sqrt (dissipQuad (M r) (Ψm bm r)) *
            Real.sqrt (dissipQuad (M r) (Ψp ap r))) ∂μNR := integral_const_mul _ _
      _ ≤ (2 * Γ) * (Real.sqrt (∫ r, dissipQuad (M r) (Ψm bm r) ∂μNR) *
            Real.sqrt (∫ r, dissipQuad (M r) (Ψp ap r) ∂μNR)) :=
          mul_le_mul_of_nonneg_left hCS (by linarith)
  have hSqrtM : Real.sqrt ω * Real.sqrt (∫ r, dissipQuad (M r) (Ψm bm r) ∂μNR) ≤
      Real.sqrt (‖bm‖ ^ 2 - ‖Sm bm‖ ^ 2) := by
    rw [← Real.sqrt_mul hω.le]
    exact Real.sqrt_le_sqrt hPM
  have hSqrtP : Real.sqrt ω * Real.sqrt (∫ r, dissipQuad (M r) (Ψp ap r) ∂μNR) ≤
      Real.sqrt (‖ap‖ ^ 2 - ‖Sp ap‖ ^ 2) := by
    rw [← Real.sqrt_mul hω.le]
    exact Real.sqrt_le_sqrt hPP
  calc ‖bilForm J bm ((Sp - opTranspose J Sm) ap)‖
      = ‖Complex.I * (ω : ℂ) / 2‖ *
          ‖∫ r, dotProduct (Ψm bm r) ((nonrecTensor (M r)).mulVec (Ψp ap r)) ∂μNR‖ := by
        rw [hEq, norm_mul]
    _ ≤ (ω / 2) * ∫ r, ‖dotProduct (Ψm bm r) ((nonrecTensor (M r)).mulVec (Ψp ap r))‖ ∂μNR := by
        rw [hNormFac]
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by linarith)
    _ ≤ (ω / 2) * ((2 * Γ) * (Real.sqrt (∫ r, dissipQuad (M r) (Ψm bm r) ∂μNR) *
          Real.sqrt (∫ r, dissipQuad (M r) (Ψp ap r) ∂μNR))) := by
        exact mul_le_mul_of_nonneg_left hIntBound (by linarith)
    _ = Γ * ((Real.sqrt ω * Real.sqrt (∫ r, dissipQuad (M r) (Ψm bm r) ∂μNR)) *
          (Real.sqrt ω * Real.sqrt (∫ r, dissipQuad (M r) (Ψp ap r) ∂μNR))) := by
        have hsqω : Real.sqrt ω * Real.sqrt ω = ω := Real.mul_self_sqrt hω.le
        calc (ω / 2) * (2 * Γ * (Real.sqrt (∫ r, dissipQuad (M r) (Ψm bm r) ∂μNR) *
                Real.sqrt (∫ r, dissipQuad (M r) (Ψp ap r) ∂μNR)))
            = Γ * (ω * (Real.sqrt (∫ r, dissipQuad (M r) (Ψm bm r) ∂μNR) *
                Real.sqrt (∫ r, dissipQuad (M r) (Ψp ap r) ∂μNR))) := by ring
          _ = Γ * ((Real.sqrt ω * Real.sqrt ω) * (Real.sqrt (∫ r, dissipQuad (M r) (Ψm bm r) ∂μNR) *
                Real.sqrt (∫ r, dissipQuad (M r) (Ψp ap r) ∂μNR))) := by rw [hsqω]
          _ = Γ * ((Real.sqrt ω * Real.sqrt (∫ r, dissipQuad (M r) (Ψm bm r) ∂μNR)) *
                (Real.sqrt ω * Real.sqrt (∫ r, dissipQuad (M r) (Ψp ap r) ∂μNR))) := by ring
    _ ≤ Γ * (Real.sqrt (‖bm‖ ^ 2 - ‖Sm bm‖ ^ 2) * Real.sqrt (‖ap‖ ^ 2 - ‖Sp ap‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hΓ
        exact mul_le_mul hSqrtM hSqrtP (by positivity) (Real.sqrt_nonneg _)
    _ = Γ * Real.sqrt (‖bm‖ ^ 2 - ‖Sm bm‖ ^ 2) * Real.sqrt (‖ap‖ ^ 2 - ‖Sp ap‖ ^ 2) := by ring

/-! ## 2. Theorem 3(1) Operator Passivity & Block Factorization Bridges -/

/-- Isolated-body operator passivity bound `‖W^{1/2} T‖ ≤ √ζ` derived directly from
`Im_H(-T⁻¹) ⪰ W` (with NO symmetry or reciprocity assumption on `T`). -/
theorem theorem3_isolated_T_bound
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (T Tinv Wsqrt WinvSqrt : V →L[ℂ] V) (ζ : ℝ) (hζ : 0 ≤ ζ)
    (hInv : Tinv ∘L T = 1)
    (hWsa : ContinuousLinearMap.adjoint Wsqrt = Wsqrt)
    (hWrl : Wsqrt ∘L WinvSqrt = 1)
    (hWnorm : ‖WinvSqrt‖ ≤ Real.sqrt ζ)
    (hImNegInv : ∀ y : V, ‖Wsqrt y‖ ^ 2 ≤ (inner ℂ y ((-Tinv) y)).im) :
    ‖Wsqrt ∘L T‖ ≤ Real.sqrt ζ := by
  have _ := hζ
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg ζ)
  intro z
  have h1 : ‖(Wsqrt ∘L T) z‖ ^ 2 ≤ (inner ℂ z (T z)).im := by
    have h0 := hImNegInv (T z)
    have hTz : (-Tinv) (T z) = -z := by
      have := congr_arg (fun L : V →L[ℂ] V => L z) hInv
      simpa using congr_arg Neg.neg this
    rw [hTz, inner_neg_right, Complex.neg_im] at h0
    have hswap : (inner ℂ (T z) z).im = -(inner ℂ z (T z)).im := by
      have hc := congr_arg Complex.im (inner_conj_symm (T z) z)
      rw [Complex.conj_im] at hc
      linarith
    change ‖Wsqrt (T z)‖ ^ 2 ≤ (inner ℂ z (T z)).im
    linarith
  have h2 : (inner ℂ z (T z)).im ≤ ‖WinvSqrt z‖ * ‖(Wsqrt ∘L T) z‖ := by
    have hinner : inner ℂ z (T z) = inner ℂ (WinvSqrt z) ((Wsqrt ∘L T) z) := by
      have hlr := ContinuousLinearMap.adjoint_inner_right Wsqrt (WinvSqrt z) (T z)
      rw [hWsa] at hlr
      have hcomp : Wsqrt (WinvSqrt z) = z := by
        have := congr_arg (fun L : V →L[ℂ] V => L z) hWrl
        simpa using this
      rw [hcomp] at hlr
      exact hlr.symm
    rw [hinner]
    calc (inner ℂ (WinvSqrt z) ((Wsqrt ∘L T) z)).im
        ≤ ‖inner ℂ (WinvSqrt z) ((Wsqrt ∘L T) z)‖ := Complex.im_le_norm _
      _ ≤ ‖WinvSqrt z‖ * ‖(Wsqrt ∘L T) z‖ := norm_inner_le_norm _ _
  have h3 : ‖(Wsqrt ∘L T) z‖ ≤ ‖WinvSqrt z‖ := by
    by_cases h0 : ‖(Wsqrt ∘L T) z‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hpos : 0 < ‖(Wsqrt ∘L T) z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  calc ‖(Wsqrt ∘L T) z‖ ≤ ‖WinvSqrt z‖ := h3
    _ ≤ ‖WinvSqrt‖ * ‖z‖ := WinvSqrt.le_opNorm z
    _ ≤ Real.sqrt ζ * ‖z‖ := mul_le_mul_of_nonneg_right hWnorm (norm_nonneg z)

/-- Full-system dimensionless passivity `Im_H U ⪰ U† U` derived directly from
`Im_H(-U⁻¹) ⪰ I` without reciprocity, yielding `‖U₁₂ v‖² + ‖U₂₂ v‖² ≤ Im⟨v, U₂₂ v⟩ ≤ ‖U₂₂ v‖`. -/
theorem theorem3_full_U_passivity
    {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [CompleteSpace V₂]
    (U₁₁ : V₁ →L[ℂ] V₁) (U₁₂ : V₂ →L[ℂ] V₁) (U₂₁ : V₁ →L[ℂ] V₂) (U₂₂ : V₂ →L[ℂ] V₂)
    (A₁₁ : V₁ →L[ℂ] V₁) (A₁₂ : V₂ →L[ℂ] V₁) (A₂₁ : V₁ →L[ℂ] V₂) (A₂₂ : V₂ →L[ℂ] V₂)
    (hInv₁ : ∀ v : V₂, A₁₁ (U₁₂ v) + A₁₂ (U₂₂ v) = 0)
    (hInv₂ : ∀ v : V₂, A₂₁ (U₁₂ v) + A₂₂ (U₂₂ v) = v)
    (hImNegA : ∀ (a : V₁) (b : V₂),
      ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (inner ℂ a (-(A₁₁ a + A₁₂ b))).im + (inner ℂ b (-(A₂₁ a + A₂₂ b))).im) :
    (∀ v : V₂, ‖U₁₂ v‖ ^ 2 + ‖U₂₂ v‖ ^ 2 ≤ (inner ℂ v (U₂₂ v)).im) ∧
    (∀ v : V₂, ‖v‖ = 1 → ‖U₁₂ v‖ ^ 2 + ‖U₂₂ v‖ ^ 2 ≤ ‖U₂₂ v‖) := by
  have _ := (U₁₁, U₂₁)
  have hPass : ∀ v : V₂, ‖U₁₂ v‖ ^ 2 + ‖U₂₂ v‖ ^ 2 ≤ (inner ℂ v (U₂₂ v)).im := by
    intro v
    have h0 := hImNegA (U₁₂ v) (U₂₂ v)
    rw [hInv₁ v, hInv₂ v, neg_zero, inner_zero_right, Complex.zero_im, zero_add,
      inner_neg_right, Complex.neg_im] at h0
    have hswap : (inner ℂ (U₂₂ v) v).im = -(inner ℂ v (U₂₂ v)).im := by
      have hc := congr_arg Complex.im (inner_conj_symm (U₂₂ v) v)
      rw [Complex.conj_im] at hc
      linarith
    linarith
  refine ⟨hPass, ?_⟩
  intro v hv
  calc ‖U₁₂ v‖ ^ 2 + ‖U₂₂ v‖ ^ 2
      ≤ (inner ℂ v (U₂₂ v)).im := hPass v
    _ ≤ ‖inner ℂ v (U₂₂ v)‖ := Complex.im_le_norm _
    _ ≤ ‖v‖ * ‖U₂₂ v‖ := norm_inner_le_norm v (U₂₂ v)
    _ = ‖U₂₂ v‖ := by rw [hv, one_mul]

/-- Exact block factorization `U₁₂ = (W₁^{1/2} T₁) ∘L G₀₁₂ ∘L W₂^{-1/2} ∘L U₂₂` derived directly
from the `(1, 2)` block of `(χ⁻¹ - G₀) T_full = I` (Theorem 3(1) Step 1). -/
theorem theorem3_block_factorization
    {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [CompleteSpace V₂]
    (A₁₁ : V₁ →L[ℂ] V₁) (T₁ : V₁ →L[ℂ] V₁) (G₀₁₂ : V₂ →L[ℂ] V₁)
    (T₁₂ : V₂ →L[ℂ] V₁) (T₂₂ : V₂ →L[ℂ] V₂)
    (W₁sqrt : V₁ →L[ℂ] V₁) (W₂sqrt W₂invSqrt : V₂ →L[ℂ] V₂)
    (hT₁ : T₁ ∘L A₁₁ = 1)
    (hBlock12 : A₁₁ ∘L T₁₂ - G₀₁₂ ∘L T₂₂ = 0)
    (hW₂ : W₂invSqrt ∘L W₂sqrt = 1) :
    W₁sqrt ∘L T₁₂ ∘L W₂sqrt =
      (W₁sqrt ∘L T₁) ∘L G₀₁₂ ∘L W₂invSqrt ∘L (W₂sqrt ∘L T₂₂ ∘L W₂sqrt) := by
  have hT12 : T₁₂ = T₁ ∘L G₀₁₂ ∘L T₂₂ := by
    have h1 : A₁₁ ∘L T₁₂ = G₀₁₂ ∘L T₂₂ := sub_eq_zero.mp hBlock12
    calc T₁₂ = (1 : V₁ →L[ℂ] V₁) ∘L T₁₂ := rfl
      _ = (T₁ ∘L A₁₁) ∘L T₁₂ := by rw [hT₁]
      _ = T₁ ∘L (A₁₁ ∘L T₁₂) := rfl
      _ = T₁ ∘L (G₀₁₂ ∘L T₂₂) := by rw [h1]
  ext v
  simp only [hT12, ContinuousLinearMap.comp_apply]
  have hw : W₂invSqrt (W₂sqrt (T₂₂ (W₂sqrt v))) = T₂₂ (W₂sqrt v) := by
    have := congr_arg (fun L : V₂ →L[ℂ] V₂ => L (T₂₂ (W₂sqrt v))) hW₂
    simpa using this
  rw [hw]

/-! ## 3. Infinite-Dimensional Hilbert-Space Resolvent Identity & Block Green Passivity -/

/-- Exact infinite-dimensional Hilbert-space Green's-operator resolvent identity
`G - Gᵀ = G ∘L (χ - χᵀ) ∘L Gᵀ` (without inverting `G₀` and without finite-dimensionality). -/
theorem theorem3_hilbert_resolvent_identity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : RealStructure H) (G₀ χ G : H →L[ℂ] H)
    (hG₀ : opTranspose J G₀ = G₀)
    (hR : G ∘L (1 - χ ∘L G₀) = G₀) :
    G - opTranspose J G = G ∘L (χ - opTranspose J χ) ∘L opTranspose J G := by
  have hOpTrans_comp : ∀ A B : H →L[ℂ] H,
      opTranspose J (A ∘L B) = opTranspose J B ∘L opTranspose J A := by
    intro A B
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    have h1 : ∀ C : H →L[ℂ] H, inner ℂ y (C x) = bilForm J (J.conj y) (C x) := by
      intro C; unfold bilForm; rw [J.conj_involutive]
    rw [h1, h1, bilForm_opTranspose]
    simp only [ContinuousLinearMap.comp_apply]
    rw [bilForm_opTranspose, bilForm_symm J (opTranspose J A x) (B (J.conj y)),
      bilForm_opTranspose, bilForm_symm]
  have hOpTrans_one : opTranspose J (1 : H →L[ℂ] H) = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    simp [opTranspose_apply, J.conj_involutive]
  have hOpTrans_sub : ∀ A B : H →L[ℂ] H,
      opTranspose J (A - B) = opTranspose J A - opTranspose J B := by
    intro A B
    apply ContinuousLinearMap.ext
    intro x
    simp [opTranspose_apply, J.conj_add, J.conj_neg, sub_eq_add_neg]
  have hL_trans : (1 - G₀ ∘L opTranspose J χ) ∘L opTranspose J G = G₀ := by
    have := congr_arg (opTranspose J) hR
    rw [hOpTrans_comp, hOpTrans_sub, hOpTrans_one, hOpTrans_comp, hG₀] at this
    exact this
  have hG_eq : G = (1 + G ∘L χ) ∘L G₀ := by
    have h1 : G - G ∘L χ ∘L G₀ = G₀ := by
      ext x
      have hx := congr_arg (fun L : H →L[ℂ] H => L x) hR
      simpa [map_sub] using hx
    have h2 : G = G₀ + G ∘L χ ∘L G₀ := eq_add_of_sub_eq h1
    ext x
    have hx := congr_arg (fun L : H →L[ℂ] H => L x) h2
    simpa [add_comm] using hx
  have hGT_eq : opTranspose J G = G₀ ∘L (1 + opTranspose J χ ∘L opTranspose J G) := by
    have h1 : opTranspose J G - G₀ ∘L opTranspose J χ ∘L opTranspose J G = G₀ := by
      ext x
      have hx := congr_arg (fun L : H →L[ℂ] H => L x) hL_trans
      simpa using hx
    have h2 : opTranspose J G = G₀ + G₀ ∘L opTranspose J χ ∘L opTranspose J G :=
      eq_add_of_sub_eq h1
    ext x
    have hx := congr_arg (fun L : H →L[ℂ] H => L x) h2
    simpa [map_add] using hx
  have hKey : G ∘L (1 + opTranspose J χ ∘L opTranspose J G) =
      (1 + G ∘L χ) ∘L opTranspose J G := by
    calc G ∘L (1 + opTranspose J χ ∘L opTranspose J G)
        = ((1 + G ∘L χ) ∘L G₀) ∘L (1 + opTranspose J χ ∘L opTranspose J G) := by rw [← hG_eq]
      _ = (1 + G ∘L χ) ∘L (G₀ ∘L (1 + opTranspose J χ ∘L opTranspose J G)) := rfl
      _ = (1 + G ∘L χ) ∘L opTranspose J G := by rw [← hGT_eq]
  ext x
  have h1 : G x + G ((opTranspose J χ) ((opTranspose J G) x)) =
      opTranspose J G x + G (χ ((opTranspose J G) x)) := by
    have hx := congr_arg (fun L : H →L[ℂ] H => L x) hKey
    simpa [map_add] using hx
  change G x - opTranspose J G x = G (χ ((opTranspose J G) x) - (opTranspose J χ) ((opTranspose J G) x))
  rw [map_sub]
  calc G x - opTranspose J G x
      = (G x + G ((opTranspose J χ) ((opTranspose J G) x))) -
          G ((opTranspose J χ) ((opTranspose J G) x)) - opTranspose J G x := by abel
    _ = (opTranspose J G x + G (χ ((opTranspose J G) x))) -
          G ((opTranspose J χ) ((opTranspose J G) x)) - opTranspose J G x := by rw [h1]
    _ = G (χ ((opTranspose J G) x)) - G ((opTranspose J χ) ((opTranspose J G) x)) := by abel

/-- Infinite-dimensional Hilbert-space Green's-operator passivity identity:
from `G (1 - χ G₀) = G₀` and `Im⟨y, G₀ y⟩ ≥ 0` on ANY complex Hilbert space `H`, proves
`Im⟨x, G x⟩ = Im⟨y, G₀ y⟩ + Im⟨G† x, χ (G† x)⟩` (with `y = x + χ† (G† x)`), hence
`Im⟨G† x, χ (G† x)⟩ ≤ Im⟨x, G x⟩`, and `‖V^{1/2} G V^{1/2}‖ ≤ 1` (Theorem 3(3) Step 3). -/
theorem theorem3_hilbert_block_green_passivity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G₀ χ G : H →L[ℂ] H)
    (hR : G ∘L (1 - χ ∘L G₀) = G₀)
    (hG₀Pass : ∀ y : H, 0 ≤ (inner ℂ y (G₀ y)).im) :
    (∀ x : H,
      let y := x + ContinuousLinearMap.adjoint χ (ContinuousLinearMap.adjoint G x)
      let z := ContinuousLinearMap.adjoint G x
      (inner ℂ x (G x)).im = (inner ℂ y (G₀ y)).im + (inner ℂ z (χ z)).im) ∧
    (∀ x : H,
      (inner ℂ (ContinuousLinearMap.adjoint G x) (χ (ContinuousLinearMap.adjoint G x))).im ≤
        (inner ℂ x (G x)).im) ∧
    (∀ Vsqrt : H →L[ℂ] H,
      ContinuousLinearMap.adjoint Vsqrt = Vsqrt →
      (∀ z : H, ‖Vsqrt z‖ ^ 2 = (inner ℂ z (χ z)).im) →
      ‖Vsqrt ∘L G ∘L Vsqrt‖ ≤ 1) := by
  have hG_eq : G = (1 + G ∘L χ) ∘L G₀ := by
    have h1 : G - G ∘L χ ∘L G₀ = G₀ := by
      ext x
      have hx := congr_arg (fun L : H →L[ℂ] H => L x) hR
      simpa [map_sub] using hx
    have h2 : G = G₀ + G ∘L χ ∘L G₀ := eq_add_of_sub_eq h1
    ext x
    have hx := congr_arg (fun L : H →L[ℂ] H => L x) h2
    simpa [add_comm] using hx
  have hGadj : ∀ x : H,
      ContinuousLinearMap.adjoint G₀
        (x + ContinuousLinearMap.adjoint χ (ContinuousLinearMap.adjoint G x)) =
      ContinuousLinearMap.adjoint G x := by
    intro x
    have hadj : ContinuousLinearMap.adjoint G =
        ContinuousLinearMap.adjoint G₀ ∘L
          (1 + ContinuousLinearMap.adjoint χ ∘L ContinuousLinearMap.adjoint G) := by
      conv_lhs => rw [hG_eq]
      rw [ContinuousLinearMap.adjoint_comp, map_add, ContinuousLinearMap.adjoint_one,
        ContinuousLinearMap.adjoint_comp]
    have hx := congr_arg (fun L : H →L[ℂ] H => L x) hadj
    simpa using hx.symm
  have hId : ∀ x : H,
      let y := x + ContinuousLinearMap.adjoint χ (ContinuousLinearMap.adjoint G x)
      let z := ContinuousLinearMap.adjoint G x
      (inner ℂ x (G x)).im = (inner ℂ y (G₀ y)).im + (inner ℂ z (χ z)).im := by
    intro x
    dsimp only
    set z := ContinuousLinearMap.adjoint G x
    set y := x + ContinuousLinearMap.adjoint χ z
    have h1 : inner ℂ y (G₀ y) = inner ℂ z y := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hGadj x]
    have h2 : inner ℂ z y = inner ℂ x (G x) + inner ℂ (χ z) z := by
      dsimp [y]
      rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_left]
    have h3 : (inner ℂ (χ z) z).im = -(inner ℂ z (χ z)).im := by
      have hc := congr_arg Complex.im (inner_conj_symm (χ z) z)
      rw [Complex.conj_im] at hc
      linarith
    have h4 := congr_arg Complex.im (h1.trans h2)
    rw [Complex.add_im, h3] at h4
    linarith
  have hPass : ∀ x : H,
      (inner ℂ (ContinuousLinearMap.adjoint G x) (χ (ContinuousLinearMap.adjoint G x))).im ≤
        (inner ℂ x (G x)).im := by
    intro x
    have hx := hId x
    dsimp only at hx
    linarith [hG₀Pass (x + ContinuousLinearMap.adjoint χ (ContinuousLinearMap.adjoint G x))]
  refine ⟨hId, hPass, ?_⟩
  intro Vsqrt hVsa hVsq
  have hAdjNorm : ‖Vsqrt ∘L ContinuousLinearMap.adjoint G ∘L Vsqrt‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul]
    set A := Vsqrt ∘L ContinuousLinearMap.adjoint G ∘L Vsqrt
    have hsq : ‖A u‖ ^ 2 ≤ ‖u‖ * ‖A u‖ := by
      have h1 : ‖A u‖ ^ 2 ≤ (inner ℂ (Vsqrt u) (G (Vsqrt u))).im := by
        have hp := hPass (Vsqrt u)
        rw [← hVsq (ContinuousLinearMap.adjoint G (Vsqrt u))] at hp
        exact hp
      have h2 : inner ℂ (Vsqrt u) (G (Vsqrt u)) = inner ℂ (A u) u := by
        calc inner ℂ (Vsqrt u) (G (Vsqrt u))
            = inner ℂ (ContinuousLinearMap.adjoint G (Vsqrt u)) (Vsqrt u) :=
              (ContinuousLinearMap.adjoint_inner_left G (Vsqrt u) (Vsqrt u)).symm
          _ = inner ℂ (Vsqrt (ContinuousLinearMap.adjoint G (Vsqrt u))) u := by
              rw [← ContinuousLinearMap.adjoint_inner_left Vsqrt, hVsa]
      have h3 : (inner ℂ (A u) u).im ≤ ‖u‖ * ‖A u‖ := by
        calc (inner ℂ (A u) u).im
            ≤ ‖inner ℂ (A u) u‖ := Complex.im_le_norm _
          _ ≤ ‖A u‖ * ‖u‖ := norm_inner_le_norm _ _
          _ = ‖u‖ * ‖A u‖ := mul_comm _ _
      rw [h2] at h1
      exact le_trans h1 h3
    by_cases h0 : ‖A u‖ = 0
    · rw [h0]; exact norm_nonneg u
    · have hpos : 0 < ‖A u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hAdjEq : ContinuousLinearMap.adjoint (Vsqrt ∘L ContinuousLinearMap.adjoint G ∘L Vsqrt) =
      Vsqrt ∘L G ∘L Vsqrt := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, hVsa]
    rfl
  rw [← hAdjEq, ContinuousLinearMap.adjoint.norm_map]
  exact hAdjNorm

/-! ## 4. Infinite-Dimensional Hilbert-Space Three-Body Persistent-Current Bound & Remark 2 -/

private lemma hsNormSq_nonneg
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b : HilbertBasis ℕ ℂ H₂) (T : H₂ →L[ℂ] H₁) :
    0 ≤ hsNormSq b T :=
  tsum_nonneg fun _ => sq_nonneg _

private lemma hsNorm_nonneg
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b : HilbertBasis ℕ ℂ H₂) (T : H₂ →L[ℂ] H₁) :
    0 ≤ hsNorm b T :=
  Real.sqrt_nonneg _

private lemma hsNorm_sq
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b : HilbertBasis ℕ ℂ H₂) (T : H₂ →L[ℂ] H₁) :
    hsNorm b T ^ 2 = hsNormSq b T :=
  Real.sq_sqrt (hsNormSq_nonneg b T)

private lemma hs_adjoint_summable_and_eq
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ℕ ℂ H₁) (b₂ : HilbertBasis ℕ ℂ H₂) (T : H₂ →L[ℂ] H₁)
    (hHS : Summable (fun n => ‖T (b₂ n)‖ ^ 2)) :
    Summable (fun m => ‖ContinuousLinearMap.adjoint T (b₁ m)‖ ^ 2) ∧
    hsNormSq b₁ (ContinuousLinearMap.adjoint T) = hsNormSq b₂ T := by
  have hP1 : ∀ n : ℕ,
      ENNReal.ofReal (‖T (b₂ n)‖ ^ 2) =
        ∑' m : ℕ, ENNReal.ofReal (‖inner ℂ (b₁ m) (T (b₂ n))‖ ^ 2) := by
    intro n
    have hsum := b₁.hasSum_norm_inner_sq (T (b₂ n))
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum.summable]
  have hP2 : ∀ m : ℕ,
      ENNReal.ofReal (‖ContinuousLinearMap.adjoint T (b₁ m)‖ ^ 2) =
        ∑' n : ℕ, ENNReal.ofReal (‖inner ℂ (b₂ n) (ContinuousLinearMap.adjoint T (b₁ m))‖ ^ 2) := by
    intro m
    have hsum := b₂.hasSum_norm_inner_sq (ContinuousLinearMap.adjoint T (b₁ m))
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum.summable]
  have hENN :
      ∑' m : ℕ, ENNReal.ofReal (‖ContinuousLinearMap.adjoint T (b₁ m)‖ ^ 2) =
        ENNReal.ofReal (hsNormSq b₂ T) := by
    unfold hsNormSq
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hHS]
    calc ∑' m : ℕ, ENNReal.ofReal (‖ContinuousLinearMap.adjoint T (b₁ m)‖ ^ 2)
        = ∑' m : ℕ, ∑' n : ℕ,
            ENNReal.ofReal (‖inner ℂ (b₂ n) (ContinuousLinearMap.adjoint T (b₁ m))‖ ^ 2) := by
            congr 1; ext m; exact hP2 m
      _ = ∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal (‖inner ℂ (b₁ m) (T (b₂ n))‖ ^ 2) := by
            congr 1; ext m; congr 1; ext n
            rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
      _ = ∑' n : ℕ, ∑' m : ℕ, ENNReal.ofReal (‖inner ℂ (b₁ m) (T (b₂ n))‖ ^ 2) := tsum_comm
      _ = ∑' n : ℕ, ENNReal.ofReal (‖T (b₂ n)‖ ^ 2) := by
            congr 1; ext n; exact (hP1 n).symm
  have hFin : (∑' m : ℕ, ENNReal.ofReal (‖ContinuousLinearMap.adjoint T (b₁ m)‖ ^ 2)) ≠ ⊤ := by
    rw [hENN]; exact ENNReal.ofReal_ne_top
  have hSumAdj : Summable (fun m => ‖ContinuousLinearMap.adjoint T (b₁ m)‖ ^ 2) := by
    have hs := ENNReal.summable_toReal hFin
    refine hs.congr fun m => ENNReal.toReal_ofReal (sq_nonneg _)
  refine ⟨hSumAdj, ?_⟩
  have hEqENN : ENNReal.ofReal (hsNormSq b₁ (ContinuousLinearMap.adjoint T)) =
      ENNReal.ofReal (hsNormSq b₂ T) := by
    unfold hsNormSq
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hSumAdj]
    exact hENN
  exact (ENNReal.ofReal_eq_ofReal_iff (hsNormSq_nonneg _ _) (hsNormSq_nonneg _ _)).mp hEqENN

private lemma hs_transpose_summable_and_eq
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (J₁ : RealStructure H₁) (J₂ : RealStructure H₂)
    (b₁ : HilbertBasis ℕ ℂ H₁) (b₂ : HilbertBasis ℕ ℂ H₂) (T : H₂ →L[ℂ] H₁)
    (hHS : Summable (fun n => ‖T (b₂ n)‖ ^ 2)) :
    Summable (fun m => ‖opTransposeRect J₁ J₂ T (b₁ m)‖ ^ 2) ∧
    hsNormSq b₁ (opTransposeRect J₁ J₂ T) = hsNormSq b₂ T := by
  have hP1 : ∀ n : ℕ,
      ENNReal.ofReal (‖T (b₂ n)‖ ^ 2) =
        ∑' m : ℕ, ENNReal.ofReal (‖inner ℂ (b₁ m) (J₁.conj (T (b₂ n)))‖ ^ 2) := by
    intro n
    have hsum := b₁.hasSum_norm_inner_sq (J₁.conj (T (b₂ n)))
    rw [J₁.norm_conj] at hsum
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum.summable]
  have hP2 : ∀ m : ℕ,
      ENNReal.ofReal (‖opTransposeRect J₁ J₂ T (b₁ m)‖ ^ 2) =
        ∑' n : ℕ, ENNReal.ofReal (‖inner ℂ (b₂ n) (ContinuousLinearMap.adjoint T (J₁.conj (b₁ m)))‖ ^ 2) := by
    intro m
    have hnorm : ‖opTransposeRect J₁ J₂ T (b₁ m)‖ =
        ‖ContinuousLinearMap.adjoint T (J₁.conj (b₁ m))‖ := J₂.norm_conj _
    rw [hnorm]
    have hsum := b₂.hasSum_norm_inner_sq (ContinuousLinearMap.adjoint T (J₁.conj (b₁ m)))
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum.summable]
  have hENN :
      ∑' m : ℕ, ENNReal.ofReal (‖opTransposeRect J₁ J₂ T (b₁ m)‖ ^ 2) =
        ENNReal.ofReal (hsNormSq b₂ T) := by
    unfold hsNormSq
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hHS]
    calc ∑' m : ℕ, ENNReal.ofReal (‖opTransposeRect J₁ J₂ T (b₁ m)‖ ^ 2)
        = ∑' m : ℕ, ∑' n : ℕ,
            ENNReal.ofReal (‖inner ℂ (b₂ n) (ContinuousLinearMap.adjoint T (J₁.conj (b₁ m)))‖ ^ 2) := by
            congr 1; ext m; exact hP2 m
      _ = ∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal (‖inner ℂ (b₁ m) (J₁.conj (T (b₂ n)))‖ ^ 2) := by
            congr 1; ext m; congr 1; ext n
            rw [ContinuousLinearMap.adjoint_inner_right]
            have hconj : inner ℂ (T (b₂ n)) (J₁.conj (b₁ m)) =
                inner ℂ (b₁ m) (J₁.conj (T (b₂ n))) := by
              conv_lhs => rw [← J₁.conj_involutive (T (b₂ n))]
              exact J₁.inner_conj (J₁.conj (T (b₂ n))) (b₁ m)
            rw [hconj]
      _ = ∑' n : ℕ, ∑' m : ℕ, ENNReal.ofReal (‖inner ℂ (b₁ m) (J₁.conj (T (b₂ n)))‖ ^ 2) := tsum_comm
      _ = ∑' n : ℕ, ENNReal.ofReal (‖T (b₂ n)‖ ^ 2) := by
            congr 1; ext n; exact (hP1 n).symm
  have hFin : (∑' m : ℕ, ENNReal.ofReal (‖opTransposeRect J₁ J₂ T (b₁ m)‖ ^ 2)) ≠ ⊤ := by
    rw [hENN]; exact ENNReal.ofReal_ne_top
  have hSumT : Summable (fun m => ‖opTransposeRect J₁ J₂ T (b₁ m)‖ ^ 2) :=
    (ENNReal.summable_toReal hFin).congr fun m => ENNReal.toReal_ofReal (sq_nonneg _)
  refine ⟨hSumT, ?_⟩
  have hEqENN : ENNReal.ofReal (hsNormSq b₁ (opTransposeRect J₁ J₂ T)) =
      ENNReal.ofReal (hsNormSq b₂ T) := by
    unfold hsNormSq
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hSumT]
    exact hENN
  exact (ENNReal.ofReal_eq_ofReal_iff (hsNormSq_nonneg _ _) (hsNormSq_nonneg _ _)).mp hEqENN

private lemma hs_comp_left
    {H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    (b : HilbertBasis ℕ ℂ H₃) (M : H₂ →L[ℂ] H₁) (Y : H₃ →L[ℂ] H₂)
    (hY : Summable (fun n => ‖Y (b n)‖ ^ 2)) :
    Summable (fun n => ‖(M ∘L Y) (b n)‖ ^ 2) ∧
    hsNorm b (M ∘L Y) ≤ ‖M‖ * hsNorm b Y := by
  have hpt : ∀ n : ℕ, ‖(M ∘L Y) (b n)‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖Y (b n)‖ ^ 2 := fun n => by
    have h1 := M.le_opNorm (Y (b n))
    have h2 : ‖M (Y (b n))‖ ^ 2 ≤ (‖M‖ * ‖Y (b n)‖) ^ 2 := by
      nlinarith [norm_nonneg (M (Y (b n))), norm_nonneg M, norm_nonneg (Y (b n))]
    simpa [mul_pow] using h2
  have hSum : Summable (fun n => ‖(M ∘L Y) (b n)‖ ^ 2) :=
    (hY.mul_left (‖M‖ ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) hpt
  refine ⟨hSum, ?_⟩
  have hsq : hsNormSq b (M ∘L Y) ≤ (‖M‖ * hsNorm b Y) ^ 2 := by
    calc hsNormSq b (M ∘L Y)
        ≤ ∑' n, ‖M‖ ^ 2 * ‖Y (b n)‖ ^ 2 := hSum.tsum_le_tsum hpt (hY.mul_left _)
      _ = ‖M‖ ^ 2 * hsNormSq b Y := tsum_mul_left
      _ = (‖M‖ * hsNorm b Y) ^ 2 := by rw [mul_pow, hsNorm_sq]
  rw [hsNorm]
  calc Real.sqrt (hsNormSq b (M ∘L Y))
      ≤ Real.sqrt ((‖M‖ * hsNorm b Y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖M‖ * hsNorm b Y := Real.sqrt_sq (mul_nonneg (norm_nonneg M) (hsNorm_nonneg b Y))

private lemma hs_comp_right
    {H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    (b₁ : HilbertBasis ℕ ℂ H₁) (b₂ : HilbertBasis ℕ ℂ H₂) (b₃ : HilbertBasis ℕ ℂ H₃)
    (X : H₂ →L[ℂ] H₁) (N : H₃ →L[ℂ] H₂)
    (hX : Summable (fun n => ‖X (b₂ n)‖ ^ 2)) :
    Summable (fun n => ‖(X ∘L N) (b₃ n)‖ ^ 2) ∧
    hsNorm b₃ (X ∘L N) ≤ hsNorm b₂ X * ‖N‖ := by
  have ⟨hXadj, hXeq⟩ := hs_adjoint_summable_and_eq b₁ b₂ X hX
  have ⟨hCompAdj, hCompLe⟩ := hs_comp_left b₁ (ContinuousLinearMap.adjoint N)
    (ContinuousLinearMap.adjoint X) hXadj
  have hAdjEq : ContinuousLinearMap.adjoint (X ∘L N) =
      ContinuousLinearMap.adjoint N ∘L ContinuousLinearMap.adjoint X :=
    ContinuousLinearMap.adjoint_comp X N
  have hCompAdj' : Summable (fun m => ‖ContinuousLinearMap.adjoint (X ∘L N) (b₁ m)‖ ^ 2) := by
    simpa [hAdjEq] using hCompAdj
  have ⟨hSumXN, hEqXN⟩ := hs_adjoint_summable_and_eq b₃ b₁ (ContinuousLinearMap.adjoint (X ∘L N)) hCompAdj'
  rw [ContinuousLinearMap.adjoint_adjoint] at hSumXN hEqXN
  refine ⟨hSumXN, ?_⟩
  have hNormEq : hsNorm b₃ (X ∘L N) = hsNorm b₁ (ContinuousLinearMap.adjoint N ∘L ContinuousLinearMap.adjoint X) := by
    unfold hsNorm
    rw [hEqXN, hAdjEq]
  have hXNorm : hsNorm b₁ (ContinuousLinearMap.adjoint X) = hsNorm b₂ X := by
    unfold hsNorm; rw [hXeq]
  rw [hNormEq]
  calc hsNorm b₁ (ContinuousLinearMap.adjoint N ∘L ContinuousLinearMap.adjoint X)
      ≤ ‖ContinuousLinearMap.adjoint N‖ * hsNorm b₁ (ContinuousLinearMap.adjoint X) := hCompLe
    _ = ‖N‖ * hsNorm b₂ X := by rw [ContinuousLinearMap.adjoint.norm_map, hXNorm]
    _ = hsNorm b₂ X * ‖N‖ := mul_comm _ _

private lemma opNorm_le_hsNorm
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ℕ ℂ H₁) (b₂ : HilbertBasis ℕ ℂ H₂) (X : H₂ →L[ℂ] H₁)
    (hX : Summable (fun n => ‖X (b₂ n)‖ ^ 2)) :
    ‖X‖ ≤ hsNorm b₂ X := by
  have ⟨hXadj, hXeq⟩ := hs_adjoint_summable_and_eq b₁ b₂ X hX
  apply ContinuousLinearMap.opNorm_le_bound _ (hsNorm_nonneg b₂ X)
  intro u
  have hsum_u := b₁.hasSum_norm_inner_sq (X u)
  have hpt : ∀ m : ℕ, ‖inner ℂ (b₁ m) (X u)‖ ^ 2 ≤
      ‖ContinuousLinearMap.adjoint X (b₁ m)‖ ^ 2 * ‖u‖ ^ 2 := fun m => by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    have h1 : ‖inner ℂ (ContinuousLinearMap.adjoint X (b₁ m)) u‖ ≤
        ‖ContinuousLinearMap.adjoint X (b₁ m)‖ * ‖u‖ :=
      norm_inner_le_norm (ContinuousLinearMap.adjoint X (b₁ m)) u
    have h2 : ‖inner ℂ (ContinuousLinearMap.adjoint X (b₁ m)) u‖ ^ 2 ≤
        (‖ContinuousLinearMap.adjoint X (b₁ m)‖ * ‖u‖) ^ 2 := by
      nlinarith [norm_nonneg (inner ℂ (ContinuousLinearMap.adjoint X (b₁ m)) u),
        norm_nonneg (ContinuousLinearMap.adjoint X (b₁ m)), norm_nonneg u]
    simpa [mul_pow] using h2
  have hsq : ‖X u‖ ^ 2 ≤ (hsNorm b₂ X * ‖u‖) ^ 2 := by
    calc ‖X u‖ ^ 2
        = ∑' m, ‖inner ℂ (b₁ m) (X u)‖ ^ 2 := hsum_u.tsum_eq.symm
      _ ≤ ∑' m, ‖ContinuousLinearMap.adjoint X (b₁ m)‖ ^ 2 * ‖u‖ ^ 2 :=
          hsum_u.summable.tsum_le_tsum hpt (hXadj.mul_right _)
      _ = hsNormSq b₁ (ContinuousLinearMap.adjoint X) * ‖u‖ ^ 2 := tsum_mul_right
      _ = hsNormSq b₂ X * ‖u‖ ^ 2 := by rw [hXeq]
      _ = (hsNorm b₂ X * ‖u‖) ^ 2 := by rw [mul_pow, hsNorm_sq]
  nlinarith [norm_nonneg (X u), mul_nonneg (hsNorm_nonneg b₂ X) (norm_nonneg u)]

private lemma hs_add_le
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b : HilbertBasis ℕ ℂ H₂) (X Y : H₂ →L[ℂ] H₁)
    (hX : Summable (fun n => ‖X (b n)‖ ^ 2))
    (hY : Summable (fun n => ‖Y (b n)‖ ^ 2)) :
    Summable (fun n => ‖(X + Y) (b n)‖ ^ 2) ∧
    hsNorm b (X + Y) ≤ hsNorm b X + hsNorm b Y := by
  have hpt2 : ∀ n : ℕ, ‖(X + Y) (b n)‖ ^ 2 ≤ 2 * ‖X (b n)‖ ^ 2 + 2 * ‖Y (b n)‖ ^ 2 := fun n => by
    have htri : ‖X (b n) + Y (b n)‖ ≤ ‖X (b n)‖ + ‖Y (b n)‖ := norm_add_le _ _
    have hsq : ‖X (b n) + Y (b n)‖ ^ 2 ≤ (‖X (b n)‖ + ‖Y (b n)‖) ^ 2 := by
      nlinarith [norm_nonneg (X (b n) + Y (b n)), norm_nonneg (X (b n)), norm_nonneg (Y (b n))]
    change ‖X (b n) + Y (b n)‖ ^ 2 ≤ _
    nlinarith [sq_nonneg (‖X (b n)‖ - ‖Y (b n)‖)]
  have hSum : Summable (fun n => ‖(X + Y) (b n)‖ ^ 2) :=
    ((hX.mul_left 2).add (hY.mul_left 2)).of_nonneg_of_le (fun _ => sq_nonneg _) hpt2
  have hProdSum : Summable (fun n => ‖X (b n)‖ * ‖Y (b n)‖) := by
    refine ((hX.add hY).mul_left (1 / 2 : ℝ)).of_nonneg_of_le
      (fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun n => ?_)
    nlinarith [sq_nonneg (‖X (b n)‖ - ‖Y (b n)‖)]
  have hCS : ∑' n, ‖X (b n)‖ * ‖Y (b n)‖ ≤ hsNorm b X * hsNorm b Y := by
    have hAMGM : ∀ t : ℝ, 0 < t →
        ∑' n, ‖X (b n)‖ * ‖Y (b n)‖ ≤ (t / 2) * hsNormSq b X + (1 / (2 * t)) * hsNormSq b Y := by
      intro t ht
      have hpt : ∀ n, ‖X (b n)‖ * ‖Y (b n)‖ ≤
          (t / 2) * ‖X (b n)‖ ^ 2 + (1 / (2 * t)) * ‖Y (b n)‖ ^ 2 := fun n => by
        have h0 : 0 ≤ (t * ‖X (b n)‖ - ‖Y (b n)‖) ^ 2 := sq_nonneg _
        have h1 : 2 * t * (‖X (b n)‖ * ‖Y (b n)‖) ≤ t ^ 2 * ‖X (b n)‖ ^ 2 + ‖Y (b n)‖ ^ 2 := by
          nlinarith
        have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * t)
        have hl : 2 * t * (‖X (b n)‖ * ‖Y (b n)‖) / (2 * t) = ‖X (b n)‖ * ‖Y (b n)‖ := by
          field_simp [ht.ne']
        have hr : (t ^ 2 * ‖X (b n)‖ ^ 2 + ‖Y (b n)‖ ^ 2) / (2 * t) =
            (t / 2) * ‖X (b n)‖ ^ 2 + (1 / (2 * t)) * ‖Y (b n)‖ ^ 2 := by field_simp [ht.ne']
        linarith
      calc ∑' n, ‖X (b n)‖ * ‖Y (b n)‖
          ≤ ∑' n, ((t / 2) * ‖X (b n)‖ ^ 2 + (1 / (2 * t)) * ‖Y (b n)‖ ^ 2) :=
            hProdSum.tsum_le_tsum hpt ((hX.mul_left _).add (hY.mul_left _))
        _ = (t / 2) * hsNormSq b X + (1 / (2 * t)) * hsNormSq b Y := by
            rw [(hX.mul_left _).tsum_add (hY.mul_left _), tsum_mul_left, tsum_mul_left]; rfl
    set Ix := hsNormSq b X
    set Iy := hsNormSq b Y
    set S := ∑' n, ‖X (b n)‖ * ‖Y (b n)‖
    by_cases hx0 : Ix = 0
    · change S ≤ Real.sqrt Ix * hsNorm b Y
      rw [hx0, Real.sqrt_zero, zero_mul]
      by_contra hlt; push Not at hlt
      have h1 := hAMGM ((Iy + 1) / S) (div_pos (by linarith [hsNormSq_nonneg b Y]) hlt)
      rw [hx0, mul_zero, zero_add] at h1
      have h2 : 1 / (2 * ((Iy + 1) / S)) * Iy = S * Iy / (2 * (Iy + 1)) := by
        field_simp [hlt.ne', (show (0 : ℝ) < Iy + 1 by linarith [hsNormSq_nonneg b Y]).ne']
      rw [h2] at h1
      have h3 : S * Iy / (2 * (Iy + 1)) < S := by
        rw [div_lt_iff₀ (by linarith [hsNormSq_nonneg b Y])]; nlinarith [hsNormSq_nonneg b Y]
      linarith
    · by_cases hy0 : Iy = 0
      · change S ≤ Real.sqrt Ix * Real.sqrt Iy
        rw [hy0, Real.sqrt_zero, mul_zero]
        by_contra hlt; push Not at hlt
        have h1 := hAMGM (S / (Ix + 1)) (div_pos hlt (by linarith [hsNormSq_nonneg b X]))
        rw [hy0, mul_zero, add_zero] at h1
        have h2 : S / (Ix + 1) / 2 * Ix = S * Ix / (2 * (Ix + 1)) := by
          field_simp [(show (0 : ℝ) < Ix + 1 by linarith [hsNormSq_nonneg b X]).ne']
        rw [h2] at h1
        have h3 : S * Ix / (2 * (Ix + 1)) < S := by
          rw [div_lt_iff₀ (by linarith [hsNormSq_nonneg b X])]; nlinarith [hsNormSq_nonneg b X]
        linarith
      · have hxp : 0 < Ix := lt_of_le_of_ne (hsNormSq_nonneg b X) (Ne.symm hx0)
        have hyp : 0 < Iy := lt_of_le_of_ne (hsNormSq_nonneg b Y) (Ne.symm hy0)
        have h1 := hAMGM (Real.sqrt Iy / Real.sqrt Ix)
          (div_pos (Real.sqrt_pos.mpr hyp) (Real.sqrt_pos.mpr hxp))
        have hcalc : (Real.sqrt Iy / Real.sqrt Ix / 2) * Ix +
            (1 / (2 * (Real.sqrt Iy / Real.sqrt Ix))) * Iy = Real.sqrt Ix * Real.sqrt Iy := by
          have hsx : Real.sqrt Ix ≠ 0 := (Real.sqrt_pos.mpr hxp).ne'
          have hsy : Real.sqrt Iy ≠ 0 := (Real.sqrt_pos.mpr hyp).ne'
          field_simp [hsx, hsy]
          nlinarith [Real.sq_sqrt hxp.le, Real.sq_sqrt hyp.le]
        rw [hsNorm, hsNorm]
        linarith
  refine ⟨hSum, ?_⟩
  have hsq : hsNormSq b (X + Y) ≤ (hsNorm b X + hsNorm b Y) ^ 2 := by
    have hpt : ∀ n, ‖(X + Y) (b n)‖ ^ 2 ≤
        ‖X (b n)‖ ^ 2 + 2 * (‖X (b n)‖ * ‖Y (b n)‖) + ‖Y (b n)‖ ^ 2 := fun n => by
      have htri : ‖X (b n) + Y (b n)‖ ≤ ‖X (b n)‖ + ‖Y (b n)‖ := norm_add_le _ _
      change ‖X (b n) + Y (b n)‖ ^ 2 ≤ _
      nlinarith [norm_nonneg (X (b n) + Y (b n)), norm_nonneg (X (b n)), norm_nonneg (Y (b n))]
    calc hsNormSq b (X + Y)
        ≤ ∑' n, (‖X (b n)‖ ^ 2 + 2 * (‖X (b n)‖ * ‖Y (b n)‖) + ‖Y (b n)‖ ^ 2) :=
          hSum.tsum_le_tsum hpt ((hX.add (hProdSum.mul_left 2)).add hY)
      _ = hsNormSq b X + 2 * (∑' n, ‖X (b n)‖ * ‖Y (b n)‖) + hsNormSq b Y := by
          rw [(hX.add (hProdSum.mul_left 2)).tsum_add hY, hX.tsum_add (hProdSum.mul_left 2),
            tsum_mul_left]; rfl
      _ ≤ hsNormSq b X + 2 * (hsNorm b X * hsNorm b Y) + hsNormSq b Y := by linarith
      _ = (hsNorm b X + hsNorm b Y) ^ 2 := by
          rw [add_sq, hsNorm_sq, hsNorm_sq]; ring
  rw [hsNorm]
  calc Real.sqrt (hsNormSq b (X + Y))
      ≤ Real.sqrt ((hsNorm b X + hsNorm b Y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = hsNorm b X + hsNorm b Y :=
        Real.sqrt_sq (add_nonneg (hsNorm_nonneg b X) (hsNorm_nonneg b Y))

private lemma hilbert_im_transpose
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : RealStructure H) (A : H →L[ℂ] H) (u : H) :
    (inner ℂ u (opTranspose J A u)).im = (inner ℂ (J.conj u) (A (J.conj u))).im := by
  have h2 : inner ℂ u (opTranspose J A u) = inner ℂ (J.conj u) (A (J.conj u)) := by
    calc inner ℂ u (opTranspose J A u)
        = inner ℂ (J.conj (J.conj u)) (J.conj (ContinuousLinearMap.adjoint A (J.conj u))) := by
          rw [J.conj_involutive, opTranspose_apply]
      _ = inner ℂ (ContinuousLinearMap.adjoint A (J.conj u)) (J.conj u) := J.inner_conj _ _
      _ = inner ℂ (J.conj u) (A (J.conj u)) :=
          ContinuousLinearMap.adjoint_inner_left A (J.conj u) (J.conj u)
  rw [h2]

private lemma hilbert_loewner_opBounds
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : RealStructure H) (χ S Sinv : H →L[ℂ] H) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hS_sa : ContinuousLinearMap.adjoint S = S)
    (hS_inv : S ∘L Sinv = 1) (hS_inv' : Sinv ∘L S = 1)
    (hS_sq : ∀ u : H, ‖S u‖ ^ 2 = (inner ℂ u (χ u)).im)
    (hNR : ∀ u v : H,
      ‖bilForm J u ((χ - opTranspose J χ) v)‖ ≤
        2 * Γ * Real.sqrt ((inner ℂ u (χ u)).im) * Real.sqrt ((inner ℂ v (χ v)).im)) :
    let Stinv := opTranspose J Sinv
    ‖S ∘L Stinv‖ ≤ loewnerLambda Γ ∧ ‖Stinv ∘L S‖ ≤ loewnerLambda Γ := by
  dsimp only
  set St := opTranspose J S
  set Stinv := opTranspose J Sinv
  have hSt_sq : ∀ u : H, ‖St u‖ ^ 2 = (inner ℂ (J.conj u) (χ (J.conj u))).im := fun u => by
    rw [opTranspose_apply, hS_sa, J.norm_conj, hS_sq]
  have hSandwich : ∀ u : H,
      (loewnerLambda Γ)⁻¹ ^ 2 * ‖St u‖ ^ 2 ≤ ‖S u‖ ^ 2 ∧
      ‖S u‖ ^ 2 ≤ (loewnerLambda Γ) ^ 2 * ‖St u‖ ^ 2 := by
    intro u
    have hqV : 0 ≤ ‖S u‖ ^ 2 := sq_nonneg _
    have hqVT : 0 ≤ ‖St u‖ ^ 2 := sq_nonneg _
    have hdiff : |‖S u‖ ^ 2 - ‖St u‖ ^ 2| ≤ 2 * Γ * Real.sqrt (‖St u‖ ^ 2) * Real.sqrt (‖S u‖ ^ 2) := by
      have h1 : inner ℂ u ((χ - opTranspose J χ) u) =
          bilForm J (J.conj u) ((χ - opTranspose J χ) u) := by
        unfold bilForm; rw [J.conj_involutive]
      have him : (inner ℂ u ((χ - opTranspose J χ) u)).im = ‖S u‖ ^ 2 - ‖St u‖ ^ 2 := by
        change (inner ℂ u (χ u - opTranspose J χ u)).im = ‖S u‖ ^ 2 - ‖St u‖ ^ 2
        rw [inner_sub_right, Complex.sub_im,
          ← hS_sq u, hilbert_im_transpose J χ u, ← hSt_sq u]
      have hle := hNR (J.conj u) u
      rw [← h1, ← hSt_sq u, ← hS_sq u] at hle
      calc |‖S u‖ ^ 2 - ‖St u‖ ^ 2|
          = |(inner ℂ u ((χ - opTranspose J χ) u)).im| := by rw [him]
        _ ≤ ‖inner ℂ u ((χ - opTranspose J χ) u)‖ := Complex.abs_im_le_norm _
        _ ≤ 2 * Γ * Real.sqrt (‖St u‖ ^ 2) * Real.sqrt (‖S u‖ ^ 2) := hle
    set a := Real.sqrt (‖S u‖ ^ 2)
    set b := Real.sqrt (‖St u‖ ^ 2)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    have ha2 : a ^ 2 = ‖S u‖ ^ 2 := Real.sq_sqrt hqV
    have hb2 : b ^ 2 = ‖St u‖ ^ 2 := Real.sq_sqrt hqVT
    have hab : |a ^ 2 - b ^ 2| ≤ 2 * Γ * b * a := by rw [ha2, hb2]; exact hdiff
    have hlam_pos : 0 < loewnerLambda Γ := by
      unfold loewnerLambda
      have : 0 < Real.sqrt (1 + Γ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      linarith
    have hlam_eq : (loewnerLambda Γ) ^ 2 - 2 * Γ * loewnerLambda Γ = 1 := by
      unfold loewnerLambda
      have hsq : Real.sqrt (1 + Γ ^ 2) ^ 2 = 1 + Γ ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    have h1 : a ≤ loewnerLambda Γ * b := by
      have hquad : a ^ 2 - 2 * Γ * b * a - b ^ 2 ≤ 0 := by linarith [(abs_le.mp hab).2]
      have hfac : (a - loewnerLambda Γ * b) * (a + (Real.sqrt (1 + Γ ^ 2) - Γ) * b) ≤ 0 := by
        unfold loewnerLambda
        have hsq : Real.sqrt (1 + Γ ^ 2) ^ 2 = 1 + Γ ^ 2 := Real.sq_sqrt (by positivity)
        nlinarith
      have hpos_fac : 0 ≤ a + (Real.sqrt (1 + Γ ^ 2) - Γ) * b := by
        have hrg : Γ < Real.sqrt (1 + Γ ^ 2) := by
          have : Γ ^ 2 < Real.sqrt (1 + Γ ^ 2) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; linarith
          nlinarith [Real.sqrt_nonneg (1 + Γ ^ 2)]
        nlinarith
      by_contra hgt; push Not at hgt
      have hprod_pos : 0 < (a - loewnerLambda Γ * b) * (a + (Real.sqrt (1 + Γ ^ 2) - Γ) * b) := by
        have : 0 < a + (Real.sqrt (1 + Γ ^ 2) - Γ) * b := by
          have hrg : Γ < Real.sqrt (1 + Γ ^ 2) := by
            have : Γ ^ 2 < Real.sqrt (1 + Γ ^ 2) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; linarith
            nlinarith [Real.sqrt_nonneg (1 + Γ ^ 2)]
          nlinarith
        exact mul_pos (by linarith) this
      linarith
    have h2 : b ≤ loewnerLambda Γ * a := by
      have hquad : b ^ 2 - 2 * Γ * a * b - a ^ 2 ≤ 0 := by linarith [(abs_le.mp hab).1]
      have hfac : (b - loewnerLambda Γ * a) * (b + (Real.sqrt (1 + Γ ^ 2) - Γ) * a) ≤ 0 := by
        unfold loewnerLambda
        have hsq : Real.sqrt (1 + Γ ^ 2) ^ 2 = 1 + Γ ^ 2 := Real.sq_sqrt (by positivity)
        nlinarith
      by_contra hgt; push Not at hgt
      have hrg : Γ < Real.sqrt (1 + Γ ^ 2) := by
        have : Γ ^ 2 < Real.sqrt (1 + Γ ^ 2) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; linarith
        nlinarith [Real.sqrt_nonneg (1 + Γ ^ 2)]
      have hprod_pos : 0 < (b - loewnerLambda Γ * a) * (b + (Real.sqrt (1 + Γ ^ 2) - Γ) * a) :=
        mul_pos (by linarith) (by nlinarith)
      linarith
    have hupper : ‖S u‖ ^ 2 ≤ (loewnerLambda Γ) ^ 2 * ‖St u‖ ^ 2 := by
      rw [← ha2, ← hb2]; nlinarith
    have hlower : (loewnerLambda Γ)⁻¹ ^ 2 * ‖St u‖ ^ 2 ≤ ‖S u‖ ^ 2 := by
      have hsq2 : ‖St u‖ ^ 2 ≤ (loewnerLambda Γ) ^ 2 * ‖S u‖ ^ 2 := by
        rw [← ha2, ← hb2]; nlinarith
      have hinv_nn : 0 ≤ (loewnerLambda Γ)⁻¹ ^ 2 := sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hsq2 hinv_nn
      have hcancel : (loewnerLambda Γ)⁻¹ ^ 2 * ((loewnerLambda Γ) ^ 2 * ‖S u‖ ^ 2) = ‖S u‖ ^ 2 := by
        field_simp [hlam_pos.ne']
      linarith
    exact ⟨hlower, hupper⟩
  have hlam_nn : 0 ≤ loewnerLambda Γ := by
    unfold loewnerLambda; linarith [Real.sqrt_nonneg (1 + Γ ^ 2)]
  have hSt_inv : St ∘L Stinv = 1 := by
    ext x
    change St (Stinv x) = x
    simp only [St, Stinv, opTranspose_apply, J.conj_involutive]
    have hadj : ContinuousLinearMap.adjoint S ∘L ContinuousLinearMap.adjoint Sinv = 1 := by
      rw [← ContinuousLinearMap.adjoint_comp, hS_inv', ContinuousLinearMap.adjoint_one]
    have hx := congr_arg (fun L : H →L[ℂ] H => L (J.conj x)) hadj
    simpa [J.conj_involutive] using congr_arg J.conj hx
  have hStinv_inv : Stinv ∘L St = 1 := by
    ext x
    change Stinv (St x) = x
    simp only [St, Stinv, opTranspose_apply, J.conj_involutive]
    have hadj : ContinuousLinearMap.adjoint Sinv ∘L ContinuousLinearMap.adjoint S = 1 := by
      rw [← ContinuousLinearMap.adjoint_comp, hS_inv, ContinuousLinearMap.adjoint_one]
    have hx := congr_arg (fun L : H →L[ℂ] H => L (J.conj x)) hadj
    simpa [J.conj_involutive] using congr_arg J.conj hx
  have hleft : ‖S ∘L Stinv‖ ≤ loewnerLambda Γ := by
    apply ContinuousLinearMap.opNorm_le_bound _ hlam_nn
    intro y
    have hy := (hSandwich (Stinv y)).2
    have hSty : St (Stinv y) = y := congr_arg (fun L : H →L[ℂ] H => L y) hSt_inv
    rw [hSty] at hy
    have hy2 : ‖S (Stinv y)‖ ^ 2 ≤ (loewnerLambda Γ * ‖y‖) ^ 2 := by rw [mul_pow]; exact hy
    change ‖S (Stinv y)‖ ≤ loewnerLambda Γ * ‖y‖
    nlinarith [norm_nonneg (S (Stinv y)), mul_nonneg hlam_nn (norm_nonneg y)]
  refine ⟨hleft, ?_⟩
  have hSinv_sa : ContinuousLinearMap.adjoint Sinv = Sinv := by
    have h1 : S ∘L ContinuousLinearMap.adjoint Sinv = 1 := by
      rw [← hS_sa, ← ContinuousLinearMap.adjoint_comp, hS_inv', ContinuousLinearMap.adjoint_one]
    calc ContinuousLinearMap.adjoint Sinv
        = (Sinv ∘L S) ∘L ContinuousLinearMap.adjoint Sinv := by rw [hS_inv']; rfl
      _ = Sinv ∘L (S ∘L ContinuousLinearMap.adjoint Sinv) := rfl
      _ = Sinv := by rw [h1]; rfl
  have hStinv_sa : ContinuousLinearMap.adjoint Stinv = Stinv := by
    dsimp [Stinv]; rw [opTranspose_adjoint, hSinv_sa]
  have heq_adj : ContinuousLinearMap.adjoint (Stinv ∘L S) = S ∘L Stinv := by
    rw [ContinuousLinearMap.adjoint_comp, hS_sa, hStinv_sa]
  rw [← ContinuousLinearMap.adjoint.norm_map, heq_adj]
  exact hleft

private lemma hilbert_nonrec_mid_opBound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : RealStructure H) (χ S Sinv : H →L[ℂ] H) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hS_sa : ContinuousLinearMap.adjoint S = S)
    (hS_inv : S ∘L Sinv = 1) (hS_inv' : Sinv ∘L S = 1)
    (hS_sq : ∀ u : H, ‖S u‖ ^ 2 = (inner ℂ u (χ u)).im)
    (hNRT : ∀ u v : H,
      ‖bilForm J u ((opTranspose J χ - χ) v)‖ ≤
        2 * Γ * Real.sqrt ((inner ℂ u (opTranspose J χ u)).im) *
          Real.sqrt ((inner ℂ v (opTranspose J χ v)).im)) :
    ‖Sinv ∘L (χ - opTranspose J χ) ∘L opTranspose J Sinv‖ ≤ 2 * Γ := by
  have hSinv_sa : ContinuousLinearMap.adjoint Sinv = Sinv := by
    have h1 : S ∘L ContinuousLinearMap.adjoint Sinv = 1 := by
      rw [← hS_sa, ← ContinuousLinearMap.adjoint_comp, hS_inv', ContinuousLinearMap.adjoint_one]
    calc ContinuousLinearMap.adjoint Sinv
        = (Sinv ∘L S) ∘L ContinuousLinearMap.adjoint Sinv := by rw [hS_inv']; rfl
      _ = Sinv ∘L (S ∘L ContinuousLinearMap.adjoint Sinv) := rfl
      _ = Sinv := by rw [h1]; rfl
  set M := Sinv ∘L (χ - opTranspose J χ) ∘L opTranspose J Sinv
  apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
  intro x
  set y := M x
  have hinner : ‖inner ℂ y (M x)‖ ≤ (2 * Γ) * ‖y‖ * ‖x‖ := by
    have h1 : inner ℂ y (M x) =
        -bilForm J (J.conj (Sinv y)) ((opTranspose J χ - χ) (opTranspose J Sinv x)) := by
      change inner ℂ y (Sinv (χ (opTranspose J Sinv x) - opTranspose J χ (opTranspose J Sinv x))) =
        -inner ℂ (J.conj (J.conj (Sinv y)))
          (opTranspose J χ (opTranspose J Sinv x) - χ (opTranspose J Sinv x))
      rw [← ContinuousLinearMap.adjoint_inner_left Sinv, hSinv_sa, J.conj_involutive,
        inner_sub_right, inner_sub_right]
      ring
    rw [h1, norm_neg]
    have hbd := hNRT (J.conj (Sinv y)) (opTranspose J Sinv x)
    have hA : (inner ℂ (J.conj (Sinv y)) (opTranspose J χ (J.conj (Sinv y)))).im = ‖y‖ ^ 2 := by
      rw [hilbert_im_transpose J χ (J.conj (Sinv y)), J.conj_involutive, ← hS_sq (Sinv y)]
      have hSy : S (Sinv y) = y := congr_arg (fun L : H →L[ℂ] H => L y) hS_inv
      rw [hSy]
    have hB : (inner ℂ (opTranspose J Sinv x) (opTranspose J χ (opTranspose J Sinv x))).im = ‖x‖ ^ 2 := by
      rw [hilbert_im_transpose J χ (opTranspose J Sinv x), ← hS_sq (J.conj (opTranspose J Sinv x))]
      simp only [opTranspose_apply, J.conj_involutive, hSinv_sa]
      have hSx : S (Sinv (J.conj x)) = J.conj x := congr_arg (fun L : H →L[ℂ] H => L (J.conj x)) hS_inv
      rw [hSx, J.norm_conj]
    rw [hA, hB, Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq (norm_nonneg x)] at hbd
    exact hbd
  have hsq : ‖y‖ ^ 2 ≤ 2 * Γ * ‖x‖ * ‖y‖ := by
    have heq : ‖inner ℂ y (M x)‖ = ‖y‖ ^ 2 := by
      dsimp [y]
      rw [inner_self_eq_norm_sq_to_K]
      simp
    rw [heq] at hinner
    linarith
  by_cases hy0 : ‖y‖ = 0
  · rw [hy0]; exact mul_nonneg (by linarith) (norm_nonneg x)
  · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
    nlinarith

private lemma opTranspose_inv_pair
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : RealStructure H) (P Pinv : H →L[ℂ] H)
    (h1 : P ∘L Pinv = 1) (h2 : Pinv ∘L P = 1) :
    opTranspose J P ∘L opTranspose J Pinv = 1 ∧ opTranspose J Pinv ∘L opTranspose J P = 1 := by
  refine ⟨?_, ?_⟩
  · ext x
    change opTranspose J P (opTranspose J Pinv x) = x
    simp only [opTranspose_apply, J.conj_involutive]
    have hadj : ContinuousLinearMap.adjoint P ∘L ContinuousLinearMap.adjoint Pinv = 1 := by
      rw [← ContinuousLinearMap.adjoint_comp, h2, ContinuousLinearMap.adjoint_one]
    have hx := congr_arg (fun L : H →L[ℂ] H => L (J.conj x)) hadj
    simpa [J.conj_involutive] using congr_arg J.conj hx
  · ext x
    change opTranspose J Pinv (opTranspose J P x) = x
    simp only [opTranspose_apply, J.conj_involutive]
    have hadj : ContinuousLinearMap.adjoint Pinv ∘L ContinuousLinearMap.adjoint P = 1 := by
      rw [← ContinuousLinearMap.adjoint_comp, h1, ContinuousLinearMap.adjoint_one]
    have hx := congr_arg (fun L : H →L[ℂ] H => L (J.conj x)) hadj
    simpa [J.conj_involutive] using congr_arg J.conj hx

private lemma hilbert_three_body_diff_bound
    {HA HB HC : Type*}
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [CompleteSpace HB]
    [NormedAddCommGroup HC] [InnerProductSpace ℂ HC] [CompleteSpace HC]
    (JA : RealStructure HA) (JB : RealStructure HB) (JC : RealStructure HC)
    (bA : HilbertBasis ℕ ℂ HA) (bB : HilbertBasis ℕ ℂ HB) (bC : HilbertBasis ℕ ℂ HC)
    (χA : HA →L[ℂ] HA) (χB : HB →L[ℂ] HB) (χC : HC →L[ℂ] HC)
    (SA SAinv : HA →L[ℂ] HA) (SB SBinv : HB →L[ℂ] HB) (SC SCinv : HC →L[ℂ] HC)
    (GAA : HA →L[ℂ] HA) (GAB : HB →L[ℂ] HA) (GAC : HC →L[ℂ] HA)
    (GBA : HA →L[ℂ] HB) (GBB : HB →L[ℂ] HB) (GBC : HC →L[ℂ] HB)
    (ΓA ΓB ΓC cB : ℝ) (hΓA : 0 ≤ ΓA) (hΓB : 0 ≤ ΓB) (hΓC : 0 ≤ ΓC) (hcB : 0 ≤ cB)
    (hSA_inv : SA ∘L SAinv = 1) (hSAtinv_inv : opTranspose JA SAinv ∘L opTranspose JA SA = 1)
    (hSB_inv : SB ∘L SBinv = 1) (hSBt_inv : opTranspose JB SB ∘L opTranspose JB SBinv = 1)
    (hSBtinv_inv : opTranspose JB SBinv ∘L opTranspose JB SB = 1)
    (hSC_inv : SC ∘L SCinv = 1) (hSCtinv_inv : opTranspose JC SCinv ∘L opTranspose JC SC = 1)
    (hBlock : GAB - opTransposeRect JB JA GBA =
      GAA ∘L (χA - opTranspose JA χA) ∘L opTransposeRect JB JA GBA +
      GAB ∘L (χB - opTranspose JB χB) ∘L opTranspose JB GBB +
      GAC ∘L (χC - opTranspose JC χC) ∘L opTransposeRect JB JC GBC)
    (hPassA : ‖SA ∘L GAA ∘L SA‖ ≤ 1)
    (hPassBT : ‖opTranspose JB SB ∘L opTranspose JB GBB ∘L opTranspose JB SB‖ ≤ 1)
    (hMidA : ‖SAinv ∘L (χA - opTranspose JA χA) ∘L opTranspose JA SAinv‖ ≤ 2 * ΓA)
    (hMidB : ‖SBinv ∘L (χB - opTranspose JB χB) ∘L opTranspose JB SBinv‖ ≤ 2 * ΓB)
    (hMidC : ‖SCinv ∘L (χC - opTranspose JC χC) ∘L opTranspose JC SCinv‖ ≤ 2 * ΓC)
    (hRB : ‖opTranspose JB SBinv ∘L SB‖ ≤ cB)
    (hHS_BA : Summable (fun n => ‖(SA ∘L GAB ∘L SB) (bB n)‖ ^ 2))
    (hHS_CA : Summable (fun n => ‖(SA ∘L GAC ∘L SC) (bC n)‖ ^ 2))
    (hHS_GBA_T : Summable (fun n => ‖(opTranspose JA SA ∘L opTransposeRect JB JA GBA ∘L opTranspose JB SB) (bB n)‖ ^ 2))
    (hHS_GBC_T : Summable (fun n => ‖(opTranspose JC SC ∘L opTransposeRect JB JC GBC ∘L opTranspose JB SB) (bB n)‖ ^ 2))
    (hNorm_GBA_T : hsNorm bB (opTranspose JA SA ∘L opTransposeRect JB JA GBA ∘L opTranspose JB SB) =
      hsNorm bA (SB ∘L GBA ∘L SA))
    (hNorm_GBC_T : hsNorm bB (opTranspose JC SC ∘L opTransposeRect JB JC GBC ∘L opTranspose JB SB) =
      hsNorm bC (SB ∘L GBC ∘L SC)) :
    2 * hsNorm bB (SA ∘L GAB ∘L SB - SA ∘L opTransposeRect JB JA GBA ∘L SB) ≤
      2 * ΓA * cB * (2 * hsNorm bA (SB ∘L GBA ∘L SA)) +
      2 * ΓB * cB * (2 * hsNorm bB (SA ∘L GAB ∘L SB)) +
      cB * ΓC * ((2 * hsNorm bC (SA ∘L GAC ∘L SC)) * (2 * hsNorm bC (SB ∘L GBC ∘L SC))) := by
  have _ := And.intro hΓA hΓC
  set SAt := opTranspose JA SA
  set SAtinv := opTranspose JA SAinv
  set SBt := opTranspose JB SB
  set SBtinv := opTranspose JB SBinv
  set SCt := opTranspose JC SC
  set SCtinv := opTranspose JC SCinv
  set TermA := SA ∘L (GAA ∘L (χA - opTranspose JA χA) ∘L opTransposeRect JB JA GBA) ∘L SB
  set TermB := SA ∘L (GAB ∘L (χB - opTranspose JB χB) ∘L opTranspose JB GBB) ∘L SB
  set TermC := SA ∘L (GAC ∘L (χC - opTranspose JC χC) ∘L opTransposeRect JB JC GBC) ∘L SB
  have hSand : SA ∘L GAB ∘L SB - SA ∘L opTransposeRect JB JA GBA ∘L SB =
      TermA + TermB + TermC := by
    ext x
    have hx : GAB (SB x) - opTransposeRect JB JA GBA (SB x) =
        GAA ((χA - opTranspose JA χA) (opTransposeRect JB JA GBA (SB x))) +
        GAB ((χB - opTranspose JB χB) (opTranspose JB GBB (SB x))) +
        GAC ((χC - opTranspose JC χC) (opTransposeRect JB JC GBC (SB x))) :=
      congr_arg (fun L : HB →L[ℂ] HA => L (SB x)) hBlock
    change SA (GAB (SB x)) - SA (opTransposeRect JB JA GBA (SB x)) =
      SA (GAA ((χA - opTranspose JA χA) (opTransposeRect JB JA GBA (SB x)))) +
      SA (GAB ((χB - opTranspose JB χB) (opTranspose JB GBB (SB x)))) +
      SA (GAC ((χC - opTranspose JC χC) (opTransposeRect JB JC GBC (SB x))))
    rw [← map_sub, hx, map_add, map_add]
  have hFacA : TermA =
      ((SA ∘L GAA ∘L SA) ∘L ((SAinv ∘L (χA - opTranspose JA χA) ∘L SAtinv) ∘L
        (SAt ∘L opTransposeRect JB JA GBA ∘L SBt))) ∘L (SBtinv ∘L SB) := by
    ext x
    have h1 : ∀ y, SA (SAinv y) = y := fun y => congr_arg (fun L : HA →L[ℂ] HA => L y) hSA_inv
    have h2 : ∀ y, SAtinv (SAt y) = y := fun y => congr_arg (fun L : HA →L[ℂ] HA => L y) hSAtinv_inv
    have h3 : ∀ y, SBt (SBtinv y) = y := fun y => congr_arg (fun L : HB →L[ℂ] HB => L y) hSBt_inv
    simp only [TermA, ContinuousLinearMap.comp_apply, h1, h2, h3]
  have hFacB : TermB =
      (((SA ∘L GAB ∘L SB) ∘L (SBinv ∘L (χB - opTranspose JB χB) ∘L SBtinv)) ∘L
        (SBt ∘L opTranspose JB GBB ∘L SBt)) ∘L (SBtinv ∘L SB) := by
    ext x
    have h1 : ∀ y, SB (SBinv y) = y := fun y => congr_arg (fun L : HB →L[ℂ] HB => L y) hSB_inv
    have h2 : ∀ y, SBtinv (SBt y) = y := fun y => congr_arg (fun L : HB →L[ℂ] HB => L y) hSBtinv_inv
    have h3 : ∀ y, SBt (SBtinv y) = y := fun y => congr_arg (fun L : HB →L[ℂ] HB => L y) hSBt_inv
    simp only [TermB, ContinuousLinearMap.comp_apply, h1, h2, h3]
  have hFacC : TermC =
      (((SA ∘L GAC ∘L SC) ∘L (SCinv ∘L (χC - opTranspose JC χC) ∘L SCtinv)) ∘L
        (SCt ∘L opTransposeRect JB JC GBC ∘L SBt)) ∘L (SBtinv ∘L SB) := by
    ext x
    have h1 : ∀ y, SC (SCinv y) = y := fun y => congr_arg (fun L : HC →L[ℂ] HC => L y) hSC_inv
    have h2 : ∀ y, SCtinv (SCt y) = y := fun y => congr_arg (fun L : HC →L[ℂ] HC => L y) hSCtinv_inv
    have h3 : ∀ y, SBt (SBtinv y) = y := fun y => congr_arg (fun L : HB →L[ℂ] HB => L y) hSBt_inv
    simp only [TermC, ContinuousLinearMap.comp_apply, h1, h2, h3]
  have ⟨hSumA1, hLeA1⟩ := hs_comp_left bB (SAinv ∘L (χA - opTranspose JA χA) ∘L SAtinv)
    (SAt ∘L opTransposeRect JB JA GBA ∘L SBt) hHS_GBA_T
  have ⟨hSumA2, hLeA2⟩ := hs_comp_left bB (SA ∘L GAA ∘L SA) _ hSumA1
  have ⟨hSumA3, hLeA3⟩ := hs_comp_right bA bB bB _ (SBtinv ∘L SB) hSumA2
  rw [← hFacA] at hSumA3 hLeA3
  have hBoundA : 2 * hsNorm bB TermA ≤ 2 * ΓA * cB * (2 * hsNorm bA (SB ∘L GBA ∘L SA)) := by
    have h1 : hsNorm bB TermA ≤ (1 * ((2 * ΓA) * hsNorm bA (SB ∘L GBA ∘L SA))) * cB := by
      calc hsNorm bB TermA
          ≤ hsNorm bB ((SA ∘L GAA ∘L SA) ∘L ((SAinv ∘L (χA - opTranspose JA χA) ∘L SAtinv) ∘L
              (SAt ∘L opTransposeRect JB JA GBA ∘L SBt))) * ‖SBtinv ∘L SB‖ := hLeA3
        _ ≤ (‖SA ∘L GAA ∘L SA‖ * hsNorm bB ((SAinv ∘L (χA - opTranspose JA χA) ∘L SAtinv) ∘L
              (SAt ∘L opTransposeRect JB JA GBA ∘L SBt))) * cB :=
            mul_le_mul hLeA2 hRB (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (hsNorm_nonneg _ _))
        _ ≤ (1 * ((2 * ΓA) * hsNorm bB (SAt ∘L opTransposeRect JB JA GBA ∘L SBt))) * cB := by
            refine mul_le_mul_of_nonneg_right ?_ hcB
            exact mul_le_mul hPassA
              (le_trans hLeA1 (mul_le_mul_of_nonneg_right hMidA (hsNorm_nonneg _ _)))
              (hsNorm_nonneg _ _) zero_le_one
        _ = (1 * ((2 * ΓA) * hsNorm bA (SB ∘L GBA ∘L SA))) * cB := by rw [hNorm_GBA_T]
    nlinarith
  have ⟨hSumB1, hLeB1⟩ := hs_comp_right bA bB bB (SA ∘L GAB ∘L SB)
    (SBinv ∘L (χB - opTranspose JB χB) ∘L SBtinv) hHS_BA
  have ⟨hSumB2, hLeB2⟩ := hs_comp_right bA bB bB _ (SBt ∘L opTranspose JB GBB ∘L SBt) hSumB1
  have ⟨hSumB3, hLeB3⟩ := hs_comp_right bA bB bB _ (SBtinv ∘L SB) hSumB2
  rw [← hFacB] at hSumB3 hLeB3
  have hBoundB : 2 * hsNorm bB TermB ≤ 2 * ΓB * cB * (2 * hsNorm bB (SA ∘L GAB ∘L SB)) := by
    have h1 : hsNorm bB TermB ≤ ((hsNorm bB (SA ∘L GAB ∘L SB) * (2 * ΓB)) * 1) * cB := by
      calc hsNorm bB TermB
          ≤ hsNorm bB (((SA ∘L GAB ∘L SB) ∘L (SBinv ∘L (χB - opTranspose JB χB) ∘L SBtinv)) ∘L
              (SBt ∘L opTranspose JB GBB ∘L SBt)) * ‖SBtinv ∘L SB‖ := hLeB3
        _ ≤ (hsNorm bB ((SA ∘L GAB ∘L SB) ∘L (SBinv ∘L (χB - opTranspose JB χB) ∘L SBtinv)) *
              ‖SBt ∘L opTranspose JB GBB ∘L SBt‖) * cB :=
            mul_le_mul hLeB2 hRB (norm_nonneg _)
              (mul_nonneg (hsNorm_nonneg _ _) (norm_nonneg _))
        _ ≤ ((hsNorm bB (SA ∘L GAB ∘L SB) * (2 * ΓB)) * 1) * cB := by
            refine mul_le_mul_of_nonneg_right ?_ hcB
            exact mul_le_mul
              (le_trans hLeB1 (mul_le_mul_of_nonneg_left hMidB (hsNorm_nonneg _ _)))
              hPassBT (norm_nonneg _) (mul_nonneg (hsNorm_nonneg _ _) (by linarith))
    nlinarith
  have ⟨hSumC1, hLeC1⟩ := hs_comp_right bA bC bC (SA ∘L GAC ∘L SC)
    (SCinv ∘L (χC - opTranspose JC χC) ∘L SCtinv) hHS_CA
  have hOpC1 : ‖(SA ∘L GAC ∘L SC) ∘L (SCinv ∘L (χC - opTranspose JC χC) ∘L SCtinv)‖ ≤
      hsNorm bC ((SA ∘L GAC ∘L SC) ∘L (SCinv ∘L (χC - opTranspose JC χC) ∘L SCtinv)) :=
    opNorm_le_hsNorm bA bC _ hSumC1
  have ⟨hSumC2, hLeC2⟩ := hs_comp_left bB
    ((SA ∘L GAC ∘L SC) ∘L (SCinv ∘L (χC - opTranspose JC χC) ∘L SCtinv))
    (SCt ∘L opTransposeRect JB JC GBC ∘L SBt) hHS_GBC_T
  have ⟨hSumC3, hLeC3⟩ := hs_comp_right bA bB bB _ (SBtinv ∘L SB) hSumC2
  rw [← hFacC] at hSumC3 hLeC3
  have hBoundC : 2 * hsNorm bB TermC ≤
      cB * ΓC * ((2 * hsNorm bC (SA ∘L GAC ∘L SC)) * (2 * hsNorm bC (SB ∘L GBC ∘L SC))) := by
    have h1 : hsNorm bB TermC ≤
        ((hsNorm bC (SA ∘L GAC ∘L SC) * (2 * ΓC)) * hsNorm bC (SB ∘L GBC ∘L SC)) * cB := by
      calc hsNorm bB TermC
          ≤ hsNorm bB (((SA ∘L GAC ∘L SC) ∘L (SCinv ∘L (χC - opTranspose JC χC) ∘L SCtinv)) ∘L
              (SCt ∘L opTransposeRect JB JC GBC ∘L SBt)) * ‖SBtinv ∘L SB‖ := hLeC3
        _ ≤ (‖(SA ∘L GAC ∘L SC) ∘L (SCinv ∘L (χC - opTranspose JC χC) ∘L SCtinv)‖ *
              hsNorm bB (SCt ∘L opTransposeRect JB JC GBC ∘L SBt)) * cB :=
            mul_le_mul hLeC2 hRB (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (hsNorm_nonneg _ _))
        _ ≤ ((hsNorm bC (SA ∘L GAC ∘L SC) * (2 * ΓC)) * hsNorm bC (SB ∘L GBC ∘L SC)) * cB := by
            refine mul_le_mul_of_nonneg_right ?_ hcB
            rw [hNorm_GBC_T]
            refine mul_le_mul_of_nonneg_right ?_ (hsNorm_nonneg _ _)
            exact le_trans hOpC1
              (le_trans hLeC1 (mul_le_mul_of_nonneg_left hMidC (hsNorm_nonneg _ _)))
    nlinarith
  have ⟨hSumAB, hTriAB⟩ := hs_add_le bB TermA TermB hSumA3 hSumB3
  have ⟨_, hTriABC⟩ := hs_add_le bB (TermA + TermB) TermC hSumAB hSumC3
  rw [hSand]
  linarith

/-- Infinite-dimensional Hilbert-space three-body persistent-current bound & Remark 2
(Eqs. (5.5)–(5.6) and Remark 2 of live v1): proved directly on arbitrary separable complex
Hilbert spaces `HA, HB, HC` (such as `L²(Ω_D; ℂ³)`) using Hilbert–Schmidt norms on
orthonormal bases `bA, bB, bC` without any finite-dimensional matrix restriction. -/
theorem theorem3_hilbert_three_body_and_remark2
    {HA HB HC : Type*}
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [CompleteSpace HB]
    [NormedAddCommGroup HC] [InnerProductSpace ℂ HC] [CompleteSpace HC]
    (JA : RealStructure HA) (JB : RealStructure HB) (JC : RealStructure HC)
    (bA : HilbertBasis ℕ ℂ HA) (bB : HilbertBasis ℕ ℂ HB) (bC : HilbertBasis ℕ ℂ HC)
    (χA : HA →L[ℂ] HA) (χB : HB →L[ℂ] HB) (χC : HC →L[ℂ] HC)
    (SA SAinv : HA →L[ℂ] HA) (SB SBinv : HB →L[ℂ] HB) (SC SCinv : HC →L[ℂ] HC)
    (GAA : HA →L[ℂ] HA) (GAB : HB →L[ℂ] HA) (GAC : HC →L[ℂ] HA)
    (GBA : HA →L[ℂ] HB) (GBB : HB →L[ℂ] HB) (GBC : HC →L[ℂ] HB)
    (ΓA ΓB ΓC : ℝ) (hΓA : 0 ≤ ΓA) (hΓB : 0 ≤ ΓB) (hΓC : 0 ≤ ΓC)
    (hSA_sa : ContinuousLinearMap.adjoint SA = SA)
    (hSA_inv : SA ∘L SAinv = 1) (hSA_inv' : SAinv ∘L SA = 1)
    (hSA_sq : ∀ u : HA, ‖SA u‖ ^ 2 = (inner ℂ u (χA u)).im)
    (hSB_sa : ContinuousLinearMap.adjoint SB = SB)
    (hSB_inv : SB ∘L SBinv = 1) (hSB_inv' : SBinv ∘L SB = 1)
    (hSB_sq : ∀ u : HB, ‖SB u‖ ^ 2 = (inner ℂ u (χB u)).im)
    (hSC_sa : ContinuousLinearMap.adjoint SC = SC)
    (hSC_inv : SC ∘L SCinv = 1) (hSC_inv' : SCinv ∘L SC = 1)
    (hSC_sq : ∀ u : HC, ‖SC u‖ ^ 2 = (inner ℂ u (χC u)).im)
    (hBlock : GAB - opTransposeRect JB JA GBA =
      GAA ∘L (χA - opTranspose JA χA) ∘L opTransposeRect JB JA GBA +
      GAB ∘L (χB - opTranspose JB χB) ∘L opTranspose JB GBB +
      GAC ∘L (χC - opTranspose JC χC) ∘L opTransposeRect JB JC GBC)
    (hNRA : ∀ u v : HA,
      ‖bilForm JA u ((χA - opTranspose JA χA) v)‖ ≤
        2 * ΓA * Real.sqrt ((inner ℂ u (χA u)).im) * Real.sqrt ((inner ℂ v (χA v)).im))
    (hNRAT : ∀ u v : HA,
      ‖bilForm JA u ((opTranspose JA χA - χA) v)‖ ≤
        2 * ΓA * Real.sqrt ((inner ℂ u (opTranspose JA χA u)).im) *
          Real.sqrt ((inner ℂ v (opTranspose JA χA v)).im))
    (hNRB : ∀ u v : HB,
      ‖bilForm JB u ((χB - opTranspose JB χB) v)‖ ≤
        2 * ΓB * Real.sqrt ((inner ℂ u (χB u)).im) * Real.sqrt ((inner ℂ v (χB v)).im))
    (hNRBT : ∀ u v : HB,
      ‖bilForm JB u ((opTranspose JB χB - χB) v)‖ ≤
        2 * ΓB * Real.sqrt ((inner ℂ u (opTranspose JB χB u)).im) *
          Real.sqrt ((inner ℂ v (opTranspose JB χB v)).im))
    (hNRCT : ∀ u v : HC,
      ‖bilForm JC u ((opTranspose JC χC - χC) v)‖ ≤
        2 * ΓC * Real.sqrt ((inner ℂ u (opTranspose JC χC u)).im) *
          Real.sqrt ((inner ℂ v (opTranspose JC χC v)).im))
    (hPassA : ‖SA ∘L GAA ∘L SA‖ ≤ 1)
    (hPassB : ‖SB ∘L GBB ∘L SB‖ ≤ 1)
    (hHS_BA : Summable (fun n => ‖(SA ∘L GAB ∘L SB) (bB n)‖ ^ 2))
    (hHS_AB : Summable (fun n => ‖(SB ∘L GBA ∘L SA) (bA n)‖ ^ 2))
    (hHS_CA : Summable (fun n => ‖(SA ∘L GAC ∘L SC) (bC n)‖ ^ 2))
    (hHS_CB : Summable (fun n => ‖(SB ∘L GBC ∘L SC) (bC n)‖ ^ 2)) :
    let τBA := 4 * hsNormSq bB (SA ∘L GAB ∘L SB)
    let τAB := 4 * hsNormSq bA (SB ∘L GBA ∘L SA)
    let τCA := 4 * hsNormSq bC (SA ∘L GAC ∘L SC)
    let τCB := 4 * hsNormSq bC (SB ∘L GBC ∘L SC)
    let lamA := loewnerLambda ΓA
    let lamB := loewnerLambda ΓB
    0 ≤ τBA ∧ 0 ≤ τAB ∧ 0 ≤ τCA ∧ 0 ≤ τCB ∧
    (Real.sqrt τBA - lamA * lamB * Real.sqrt τAB ≤
      2 * ΓA * lamB * Real.sqrt τAB + 2 * ΓB * lamB * Real.sqrt τBA +
        lamB * ΓC * Real.sqrt (τCA * τCB)) ∧
    (opTranspose JA SA = SA → opTranspose JB SB = SB →
      |Real.sqrt τBA - Real.sqrt τAB| ≤
        2 * ΓA * Real.sqrt τAB + 2 * ΓB * Real.sqrt τBA +
          ΓC * Real.sqrt (τCA * τCB)) ∧
    (ΓA = 0 → ΓB = 0 → opTranspose JA SA = SA → opTranspose JB SB = SB →
      |Real.sqrt τBA - Real.sqrt τAB| ≤ ΓC * Real.sqrt (τCA * τCB)) := by
  dsimp only
  set SAt := opTranspose JA SA
  set SAtinv := opTranspose JA SAinv
  set SBt := opTranspose JB SB
  set SBtinv := opTranspose JB SBinv
  set SCt := opTranspose JC SC
  set SCtinv := opTranspose JC SCinv
  set τBA := 4 * hsNormSq bB (SA ∘L GAB ∘L SB)
  set τAB := 4 * hsNormSq bA (SB ∘L GBA ∘L SA)
  set τCA := 4 * hsNormSq bC (SA ∘L GAC ∘L SC)
  set τCB := 4 * hsNormSq bC (SB ∘L GBC ∘L SC)
  set lamA := loewnerLambda ΓA
  set lamB := loewnerLambda ΓB
  have hτBA_nn : 0 ≤ τBA := mul_nonneg (by norm_num) (hsNormSq_nonneg _ _)
  have hτAB_nn : 0 ≤ τAB := mul_nonneg (by norm_num) (hsNormSq_nonneg _ _)
  have hτCA_nn : 0 ≤ τCA := mul_nonneg (by norm_num) (hsNormSq_nonneg _ _)
  have hτCB_nn : 0 ≤ τCB := mul_nonneg (by norm_num) (hsNormSq_nonneg _ _)
  have hsqrt_BA : Real.sqrt τBA = 2 * hsNorm bB (SA ∘L GAB ∘L SB) := by
    rw [show τBA = (2 * hsNorm bB (SA ∘L GAB ∘L SB)) ^ 2 by
      dsimp [τBA]; rw [mul_pow, hsNorm_sq]; ring]
    exact Real.sqrt_sq (mul_nonneg (by norm_num) (hsNorm_nonneg _ _))
  have hsqrt_AB : Real.sqrt τAB = 2 * hsNorm bA (SB ∘L GBA ∘L SA) := by
    rw [show τAB = (2 * hsNorm bA (SB ∘L GBA ∘L SA)) ^ 2 by
      dsimp [τAB]; rw [mul_pow, hsNorm_sq]; ring]
    exact Real.sqrt_sq (mul_nonneg (by norm_num) (hsNorm_nonneg _ _))
  have hsqrt_CA : Real.sqrt τCA = 2 * hsNorm bC (SA ∘L GAC ∘L SC) := by
    rw [show τCA = (2 * hsNorm bC (SA ∘L GAC ∘L SC)) ^ 2 by
      dsimp [τCA]; rw [mul_pow, hsNorm_sq]; ring]
    exact Real.sqrt_sq (mul_nonneg (by norm_num) (hsNorm_nonneg _ _))
  have hsqrt_CB : Real.sqrt τCB = 2 * hsNorm bC (SB ∘L GBC ∘L SC) := by
    rw [show τCB = (2 * hsNorm bC (SB ∘L GBC ∘L SC)) ^ 2 by
      dsimp [τCB]; rw [mul_pow, hsNorm_sq]; ring]
    exact Real.sqrt_sq (mul_nonneg (by norm_num) (hsNorm_nonneg _ _))
  have hGBA_T_eq : opTransposeRect JB JA (SB ∘L GBA ∘L SA) =
      SAt ∘L opTransposeRect JB JA GBA ∘L SBt := by
    ext x
    simp only [SAt, SBt, opTransposeRect, opTranspose, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_comp,
      JB.conj_involutive, JA.conj_involutive]
  have hGBC_T_eq : opTransposeRect JB JC (SB ∘L GBC ∘L SC) =
      SCt ∘L opTransposeRect JB JC GBC ∘L SBt := by
    ext x
    simp only [SCt, SBt, opTransposeRect, opTranspose, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_comp,
      JB.conj_involutive, JC.conj_involutive]
  have hGBB_T_eq : opTranspose JB (SB ∘L GBB ∘L SB) =
      SBt ∘L opTranspose JB GBB ∘L SBt := by
    ext x
    simp only [SBt, opTranspose, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_comp, JB.conj_involutive]
  have ⟨hHS_GBA_T, hNormSq_GBA_T⟩ := hs_transpose_summable_and_eq JB JA bB bA (SB ∘L GBA ∘L SA) hHS_AB
  rw [hGBA_T_eq] at hHS_GBA_T hNormSq_GBA_T
  have hNorm_GBA_T : hsNorm bB (SAt ∘L opTransposeRect JB JA GBA ∘L SBt) =
      hsNorm bA (SB ∘L GBA ∘L SA) := by unfold hsNorm; rw [hNormSq_GBA_T]
  have ⟨hHS_GBC_T, hNormSq_GBC_T⟩ := hs_transpose_summable_and_eq JB JC bB bC (SB ∘L GBC ∘L SC) hHS_CB
  rw [hGBC_T_eq] at hHS_GBC_T hNormSq_GBC_T
  have hNorm_GBC_T : hsNorm bB (SCt ∘L opTransposeRect JB JC GBC ∘L SBt) =
      hsNorm bC (SB ∘L GBC ∘L SC) := by unfold hsNorm; rw [hNormSq_GBC_T]
  have hPassBT : ‖SBt ∘L opTranspose JB GBB ∘L SBt‖ ≤ 1 := by
    rw [← hGBB_T_eq]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul, opTranspose_apply, JB.norm_conj]
    let AdjB : HB →L[ℂ] HB := ContinuousLinearMap.adjoint (SB ∘L GBB ∘L SB)
    calc ‖AdjB (JB.conj x)‖
        ≤ ‖AdjB‖ * ‖JB.conj x‖ := AdjB.le_opNorm (JB.conj x)
      _ = ‖SB ∘L GBB ∘L SB‖ * ‖x‖ := by rw [ContinuousLinearMap.adjoint.norm_map, JB.norm_conj]
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hPassB (norm_nonneg x)
      _ = ‖x‖ := one_mul _
  -- Loewner and middle operator bounds
  have ⟨hLA, _⟩ := hilbert_loewner_opBounds JA χA SA SAinv ΓA hΓA hSA_sa hSA_inv hSA_inv' hSA_sq hNRA
  have ⟨_, hLB⟩ := hilbert_loewner_opBounds JB χB SB SBinv ΓB hΓB hSB_sa hSB_inv hSB_inv' hSB_sq hNRB
  have hMidA := hilbert_nonrec_mid_opBound JA χA SA SAinv ΓA hΓA hSA_sa hSA_inv hSA_inv' hSA_sq hNRAT
  have hMidB := hilbert_nonrec_mid_opBound JB χB SB SBinv ΓB hΓB hSB_sa hSB_inv hSB_inv' hSB_sq hNRBT
  have hMidC := hilbert_nonrec_mid_opBound JC χC SC SCinv ΓC hΓC hSC_sa hSC_inv hSC_inv' hSC_sq hNRCT
  have ⟨_, hSAtinv_inv⟩ := opTranspose_inv_pair JA SA SAinv hSA_inv hSA_inv'
  have ⟨hSBt_inv, hSBtinv_inv⟩ := opTranspose_inv_pair JB SB SBinv hSB_inv hSB_inv'
  have ⟨_, hSCtinv_inv⟩ := opTranspose_inv_pair JC SC SCinv hSC_inv hSC_inv'
  have hDiff_bound : ∀ cB : ℝ, 0 ≤ cB → ‖SBtinv ∘L SB‖ ≤ cB →
      2 * hsNorm bB (SA ∘L GAB ∘L SB - SA ∘L opTransposeRect JB JA GBA ∘L SB) ≤
        2 * ΓA * cB * Real.sqrt τAB + 2 * ΓB * cB * Real.sqrt τBA +
          cB * ΓC * Real.sqrt (τCA * τCB) := by
    intro cB hcB hRB
    have h := hilbert_three_body_diff_bound JA JB JC bA bB bC χA χB χC SA SAinv SB SBinv SC SCinv
      GAA GAB GAC GBA GBB GBC ΓA ΓB ΓC cB hΓA hΓB hΓC hcB
      hSA_inv hSAtinv_inv hSB_inv hSBt_inv hSBtinv_inv hSC_inv hSCtinv_inv
      hBlock hPassA hPassBT hMidA hMidB hMidC hRB
      hHS_BA hHS_CA hHS_GBA_T hHS_GBC_T hNorm_GBA_T hNorm_GBC_T
    rw [Real.sqrt_mul hτCA_nn, hsqrt_BA, hsqrt_AB, hsqrt_CA, hsqrt_CB]
    exact h
  -- General circularly-dichroic bound (Remark 2)
  have hlamA_nn : 0 ≤ lamA := by
    dsimp [lamA, loewnerLambda]; linarith [Real.sqrt_nonneg (1 + ΓA ^ 2)]
  have hlamB_nn : 0 ≤ lamB := by
    dsimp [lamB, loewnerLambda]; linarith [Real.sqrt_nonneg (1 + ΓB ^ 2)]
  have hFacGBA : SA ∘L opTransposeRect JB JA GBA ∘L SB =
      ((SA ∘L SAtinv) ∘L (SAt ∘L opTransposeRect JB JA GBA ∘L SBt)) ∘L (SBtinv ∘L SB) := by
    ext x
    have h1 : ∀ y, SAtinv (SAt y) = y := fun y => congr_arg (fun L : HA →L[ℂ] HA => L y) hSAtinv_inv
    have h2 : ∀ y, SBt (SBtinv y) = y := fun y => congr_arg (fun L : HB →L[ℂ] HB => L y) hSBt_inv
    simp only [ContinuousLinearMap.comp_apply, h1, h2]
  have ⟨hSumG1, hLeG1⟩ := hs_comp_left bB (SA ∘L SAtinv)
    (SAt ∘L opTransposeRect JB JA GBA ∘L SBt) hHS_GBA_T
  have ⟨hSumG2, hLeG2⟩ := hs_comp_right bA bB bB _ (SBtinv ∘L SB) hSumG1
  rw [← hFacGBA] at hSumG2 hLeG2
  have hSumDiff : Summable (fun n => ‖(SA ∘L GAB ∘L SB - SA ∘L opTransposeRect JB JA GBA ∘L SB) (bB n)‖ ^ 2) := by
    have hneg : Summable (fun n => ‖(-(SA ∘L opTransposeRect JB JA GBA ∘L SB)) (bB n)‖ ^ 2) := by
      simpa [norm_neg] using hSumG2
    simpa [sub_eq_add_neg] using (hs_add_le bB (SA ∘L GAB ∘L SB) (-(SA ∘L opTransposeRect JB JA GBA ∘L SB)) hHS_BA hneg).1
  have hGen : Real.sqrt τBA - lamA * lamB * Real.sqrt τAB ≤
      2 * ΓA * lamB * Real.sqrt τAB + 2 * ΓB * lamB * Real.sqrt τBA +
        lamB * ΓC * Real.sqrt (τCA * τCB) := by
    have hBoundGBA : 2 * hsNorm bB (SA ∘L opTransposeRect JB JA GBA ∘L SB) ≤
        lamA * lamB * Real.sqrt τAB := by
      have h1 : hsNorm bB (SA ∘L opTransposeRect JB JA GBA ∘L SB) ≤
          (lamA * hsNorm bA (SB ∘L GBA ∘L SA)) * lamB := by
        calc hsNorm bB (SA ∘L opTransposeRect JB JA GBA ∘L SB)
            ≤ hsNorm bB ((SA ∘L SAtinv) ∘L (SAt ∘L opTransposeRect JB JA GBA ∘L SBt)) *
                ‖SBtinv ∘L SB‖ := hLeG2
          _ ≤ (‖SA ∘L SAtinv‖ * hsNorm bB (SAt ∘L opTransposeRect JB JA GBA ∘L SBt)) * lamB :=
              mul_le_mul hLeG1 hLB (norm_nonneg _)
                (mul_nonneg (norm_nonneg _) (hsNorm_nonneg _ _))
          _ ≤ (lamA * hsNorm bA (SB ∘L GBA ∘L SA)) * lamB := by
              rw [hNorm_GBA_T]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hLA (hsNorm_nonneg _ _)) hlamB_nn
      rw [hsqrt_AB]; nlinarith
    have htri := (hs_add_le bB (SA ∘L opTransposeRect JB JA GBA ∘L SB)
      (SA ∘L GAB ∘L SB - SA ∘L opTransposeRect JB JA GBA ∘L SB) hSumG2 hSumDiff).2
    have hcancel : SA ∘L opTransposeRect JB JA GBA ∘L SB +
        (SA ∘L GAB ∘L SB - SA ∘L opTransposeRect JB JA GBA ∘L SB) = SA ∘L GAB ∘L SB := by
      ext x; simp
    rw [hcancel] at htri
    have hD := hDiff_bound lamB hlamB_nn hLB
    rw [hsqrt_BA] at hD ⊢
    linarith
  -- Symmetric-dissipation bound (Eq. (5.5))
  have hSymm : SAt = SA → SBt = SB →
      |Real.sqrt τBA - Real.sqrt τAB| ≤
        2 * ΓA * Real.sqrt τAB + 2 * ΓB * Real.sqrt τBA +
          ΓC * Real.sqrt (τCA * τCB) := by
    intro hSAsym hSBsym
    have hRB1 : ‖SBtinv ∘L SB‖ ≤ 1 := by
      have heq : SBtinv ∘L SB = 1 := by rw [← hSBsym, hSBtinv_inv]
      rw [heq]; exact ContinuousLinearMap.norm_id_le
    have hNormEq : hsNorm bB (SA ∘L opTransposeRect JB JA GBA ∘L SB) =
        hsNorm bA (SB ∘L GBA ∘L SA) := by
      calc hsNorm bB (SA ∘L opTransposeRect JB JA GBA ∘L SB)
          = hsNorm bB (SAt ∘L opTransposeRect JB JA GBA ∘L SBt) := by rw [hSAsym, hSBsym]
        _ = hsNorm bA (SB ∘L GBA ∘L SA) := hNorm_GBA_T
    have hD := hDiff_bound 1 zero_le_one hRB1
    simp only [mul_one, one_mul] at hD
    have htri1 := (hs_add_le bB (SA ∘L opTransposeRect JB JA GBA ∘L SB)
      (SA ∘L GAB ∘L SB - SA ∘L opTransposeRect JB JA GBA ∘L SB) hSumG2 hSumDiff).2
    have hcancel1 : SA ∘L opTransposeRect JB JA GBA ∘L SB +
        (SA ∘L GAB ∘L SB - SA ∘L opTransposeRect JB JA GBA ∘L SB) = SA ∘L GAB ∘L SB := by
      ext x; simp
    rw [hcancel1] at htri1
    have hSumNegDiff : Summable (fun n => ‖(-(SA ∘L GAB ∘L SB - SA ∘L opTransposeRect JB JA GBA ∘L SB)) (bB n)‖ ^ 2) := by
      refine hSumDiff.congr fun n => ?_
      change ‖(SA ∘L GAB ∘L SB - SA ∘L opTransposeRect JB JA GBA ∘L SB) (bB n)‖ ^ 2 =
        ‖-((SA ∘L GAB ∘L SB - SA ∘L opTransposeRect JB JA GBA ∘L SB) (bB n))‖ ^ 2
      rw [norm_neg]
    have htri2 := (hs_add_le bB (SA ∘L GAB ∘L SB)
      (-(SA ∘L GAB ∘L SB - SA ∘L opTransposeRect JB JA GBA ∘L SB)) hHS_BA hSumNegDiff).2
    have hcancel2 : SA ∘L GAB ∘L SB + -(SA ∘L GAB ∘L SB - SA ∘L opTransposeRect JB JA GBA ∘L SB) =
        SA ∘L opTransposeRect JB JA GBA ∘L SB := by ext x; simp
    have hneg_norm : hsNorm bB (-(SA ∘L GAB ∘L SB - SA ∘L opTransposeRect JB JA GBA ∘L SB)) =
        hsNorm bB (SA ∘L GAB ∘L SB - SA ∘L opTransposeRect JB JA GBA ∘L SB) := by
      unfold hsNorm hsNormSq
      congr 1
      refine tsum_congr fun n => ?_
      change ‖-((SA ∘L GAB ∘L SB - SA ∘L opTransposeRect JB JA GBA ∘L SB) (bB n))‖ ^ 2 = _
      rw [norm_neg]
    rw [hcancel2, hneg_norm] at htri2
    rw [hNormEq] at htri1 htri2
    rw [hsqrt_BA, hsqrt_AB] at hD ⊢
    rw [abs_le]
    constructor <;> linarith
  have hRecip : ΓA = 0 → ΓB = 0 → SAt = SA → SBt = SB →
      |Real.sqrt τBA - Real.sqrt τAB| ≤ ΓC * Real.sqrt (τCA * τCB) := by
    intro hΓA0 hΓB0 hSAsym hSBsym
    have h := hSymm hSAsym hSBsym
    simp [hΓA0, hΓB0] at h
    exact h
  exact ⟨hτBA_nn, hτAB_nn, hτCA_nn, hτCB_nn, hGen, hSymm, hRecip⟩

/-- Matrix Green's-operator passivity identity `Im_H(G) = (1 + G χ) (Im_H G₀) (1 + G χ)ᴴ + G (Im_H χ) Gᴴ`,
proving `(Im_H G - G (Im_H χ) Gᴴ).PosSemidef` directly from `G (1 - χ G₀) = G₀` and `(Im_H G₀).PosSemidef`
(finite-matrix specialization of `theorem3_hilbert_block_green_passivity`). -/
theorem theorem3_block_green_passivity {n : ℕ}
    (G₀ χ G : Matrix (Fin n) (Fin n) ℂ)
    (hR : G * (1 - χ * G₀) = G₀)
    (hG₀Pass : (imH G₀).PosSemidef) :
    imH G = (1 + G * χ) * imH G₀ * (1 + G * χ)ᴴ + G * imH χ * Gᴴ ∧
    (imH G - G * imH χ * Gᴴ).PosSemidef := by
  have hG : G = (1 + G * χ) * G₀ := by
    have h1 : G - G * χ * G₀ = G₀ := by
      simpa [mul_sub, mul_one, Matrix.mul_assoc] using hR
    calc G = G₀ + G * χ * G₀ := eq_add_of_sub_eq h1
      _ = (1 + G * χ) * G₀ := by rw [add_mul, one_mul]
  have hGH : Gᴴ = G₀ᴴ * (1 + G * χ)ᴴ := by
    conv_lhs => rw [hG]
    rw [Matrix.conjTranspose_mul]
  have hDiff : G - Gᴴ = (1 + G * χ) * (G₀ - G₀ᴴ) * (1 + G * χ)ᴴ + G * (χ - χᴴ) * Gᴴ := by
    have hA : (1 + G * χ) * (G₀ - G₀ᴴ) * (1 + G * χ)ᴴ =
        G * (1 + G * χ)ᴴ - (1 + G * χ) * Gᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← hG, Matrix.mul_assoc, ← hGH]
    have hB : G * (1 + G * χ)ᴴ - (1 + G * χ) * Gᴴ =
        G - Gᴴ - G * (χ - χᴴ) * Gᴴ := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
      abel
    rw [hA, hB]
    abel
  have hIm : imH G = (1 + G * χ) * imH G₀ * (1 + G * χ)ᴴ + G * imH χ * Gᴴ := by
    unfold imH
    rw [hDiff, smul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨hIm, ?_⟩
  have hSub : imH G - G * imH χ * Gᴴ = (1 + G * χ) * imH G₀ * (1 + G * χ)ᴴ := by
    rw [hIm]; abel
  rw [hSub]
  exact hG₀Pass.mul_mul_conjTranspose_same (1 + G * χ)

end NonreciprocalMaxwell

end
