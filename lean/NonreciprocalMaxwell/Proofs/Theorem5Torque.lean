-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NonreciprocalMaxwell.Defs
public import NonreciprocalMaxwell.Proofs.Theorem2Kirchhoff
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Theorem 5 (`thm:torque`): Axisymmetric Radiative Angular-Momentum Torque Ceiling,
Rayleigh Drude-Sphere Attainment, and Arbitrary-Shape Chiral Spin-Resolved Kirchhoff Ceiling
-/

@[expose] public section

namespace NonreciprocalMaxwell

open scoped BigOperators
open Filter Topology

/-! ## Theorem 5(1): Axisymmetric Radiative Torque Ceiling & Rayleigh Drude Attainment -/

/-- Hilbert–Schmidt adjoint norm invariance `∑' ν, ‖T (b ν)‖² = ∑' ν, ‖T† (b ν)‖²`
proved directly from Parseval's identity and Tonelli's theorem on any Hilbert basis. -/
theorem hilbert_schmidt_adjoint_norm_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (b : HilbertBasis ℕ ℂ H)
    (hHS1 : Summable (fun ν => ‖T (b ν)‖ ^ 2))
    (hHS2 : Summable (fun ν => ‖ContinuousLinearMap.adjoint T (b ν)‖ ^ 2)) :
    ∑' ν, ‖T (b ν)‖ ^ 2 = ∑' ν, ‖ContinuousLinearMap.adjoint T (b ν)‖ ^ 2 := by
  have hParseval1 : ∀ ν : ℕ,
      ENNReal.ofReal (‖T (b ν)‖ ^ 2) =
        ∑' μ : ℕ, ENNReal.ofReal (‖inner ℂ (b μ) (T (b ν))‖ ^ 2) := by
    intro ν
    have hsum := b.hasSum_norm_inner_sq (T (b ν))
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun μ => sq_nonneg _) hsum.summable]
  have hParseval2 : ∀ μ : ℕ,
      ENNReal.ofReal (‖ContinuousLinearMap.adjoint T (b μ)‖ ^ 2) =
        ∑' ν : ℕ, ENNReal.ofReal (‖inner ℂ (b ν) (ContinuousLinearMap.adjoint T (b μ))‖ ^ 2) := by
    intro μ
    have hsum := b.hasSum_norm_inner_sq (ContinuousLinearMap.adjoint T (b μ))
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun ν => sq_nonneg _) hsum.summable]
  have hENN : ENNReal.ofReal (∑' ν, ‖T (b ν)‖ ^ 2) =
      ENNReal.ofReal (∑' μ, ‖ContinuousLinearMap.adjoint T (b μ)‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun ν => sq_nonneg _) hHS1,
      ENNReal.ofReal_tsum_of_nonneg (fun μ => sq_nonneg _) hHS2]
    calc ∑' ν : ℕ, ENNReal.ofReal (‖T (b ν)‖ ^ 2)
        = ∑' ν : ℕ, ∑' μ : ℕ, ENNReal.ofReal (‖inner ℂ (b μ) (T (b ν))‖ ^ 2) := by
            congr 1; ext ν; exact hParseval1 ν
      _ = ∑' μ : ℕ, ∑' ν : ℕ, ENNReal.ofReal (‖inner ℂ (b μ) (T (b ν))‖ ^ 2) :=
            tsum_comm
      _ = ∑' μ : ℕ, ∑' ν : ℕ,
            ENNReal.ofReal (‖inner ℂ (b ν) (ContinuousLinearMap.adjoint T (b μ))‖ ^ 2) := by
            congr 1; ext μ; congr 1; ext ν
            rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
      _ = ∑' μ : ℕ, ENNReal.ofReal (‖ContinuousLinearMap.adjoint T (b μ)‖ ^ 2) := by
            congr 1; ext μ; exact (hParseval2 μ).symm
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg (fun _ => sq_nonneg _))
    (tsum_nonneg (fun _ => sq_nonneg _))).mp hENN

/-- Exact azimuthal defect trace identity `∑_ν α_{+m,ν} = ∑_ν e_{+m,ν}` for any
scattering block `S = I + T` with Hilbert–Schmidt `T` and trace-class defects on a
Hilbert basis `b` (proving `‖T‖_HS = ‖T†‖_HS` directly via Parseval + Tonelli). -/
theorem theorem5_trace_balance
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (b : HilbertBasis ℕ ℂ H)
    (hHS1 : Summable (fun ν => ‖T (b ν)‖ ^ 2))
    (hHS2 : Summable (fun ν => ‖ContinuousLinearMap.adjoint T (b ν)‖ ^ 2))
    (hSumA : Summable (fun ν => 1 - ‖((1 : H →L[ℂ] H) + T) (b ν)‖ ^ 2))
    (hSumE : Summable (fun ν => 1 - ‖ContinuousLinearMap.adjoint ((1 : H →L[ℂ] H) + T) (b ν)‖ ^ 2)) :
    ∑' ν, (1 - ‖((1 : H →L[ℂ] H) + T) (b ν)‖ ^ 2) =
      ∑' ν, (1 - ‖ContinuousLinearMap.adjoint ((1 : H →L[ℂ] H) + T) (b ν)‖ ^ 2) := by
  have hHSeq := hilbert_schmidt_adjoint_norm_eq T b hHS1 hHS2
  have hdiff : ∀ ν : ℕ,
      (1 - ‖((1 : H →L[ℂ] H) + T) (b ν)‖ ^ 2) -
        (1 - ‖ContinuousLinearMap.adjoint ((1 : H →L[ℂ] H) + T) (b ν)‖ ^ 2) =
      ‖ContinuousLinearMap.adjoint T (b ν)‖ ^ 2 - ‖T (b ν)‖ ^ 2 := by
    intro ν
    have h1 : ‖((1 : H →L[ℂ] H) + T) (b ν)‖ ^ 2 =
        ‖b ν‖ ^ 2 + 2 * (inner ℂ (b ν) (T (b ν))).re + ‖T (b ν)‖ ^ 2 := by
      simpa using @norm_add_sq ℂ H _ _ _ (b ν) (T (b ν))
    have hadj : ContinuousLinearMap.adjoint ((1 : H →L[ℂ] H) + T) (b ν) =
        b ν + ContinuousLinearMap.adjoint T (b ν) := by
      simp [map_add]
    have h2 : ‖ContinuousLinearMap.adjoint ((1 : H →L[ℂ] H) + T) (b ν)‖ ^ 2 =
        ‖b ν‖ ^ 2 + 2 * (inner ℂ (b ν) (ContinuousLinearMap.adjoint T (b ν))).re +
          ‖ContinuousLinearMap.adjoint T (b ν)‖ ^ 2 := by
      rw [hadj]
      simpa using @norm_add_sq ℂ H _ _ _ (b ν) (ContinuousLinearMap.adjoint T (b ν))
    have hre : (inner ℂ (b ν) (ContinuousLinearMap.adjoint T (b ν))).re =
        (inner ℂ (b ν) (T (b ν))).re := by
      rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (b ν) (T (b ν))]
      exact Complex.conj_re _
    rw [h1, h2, hre]
    ring
  have hsub :
      (∑' ν, (1 - ‖((1 : H →L[ℂ] H) + T) (b ν)‖ ^ 2)) -
        (∑' ν, (1 - ‖ContinuousLinearMap.adjoint ((1 : H →L[ℂ] H) + T) (b ν)‖ ^ 2)) =
      (∑' ν, ‖ContinuousLinearMap.adjoint T (b ν)‖ ^ 2) - (∑' ν, ‖T (b ν)‖ ^ 2) := by
    rw [← hSumA.tsum_sub hSumE, ← hHS2.tsum_sub hHS1]
    exact tsum_congr hdiff
  linarith

/-- Theorem 5(1) (Eq. (31)): Unconditional multimode axisymmetric radiative angular-momentum
torque ceiling strictly tightening the paired-sector unity bound implied by Shah et al. (2026),
plus the decoupled subchannel `Δ_max(Γ_NR)` bound. -/
theorem theorem5_axisymmetric_torque_ceiling
    (m : ℕ) (hm : 1 ≤ m) (ω ΔΘ Γ : ℝ)
    (hω : 0 < ω) (hΔΘ : 0 < ΔΘ) (hΓ : 0 ≤ Γ)
    (α_p e_p e_m : ℕ → ℝ)
    (hNonneg : ∀ ν, 0 ≤ α_p ν ∧ 0 ≤ e_p ν ∧ 0 ≤ e_m ν)
    (hRel : ∀ ν, |α_p ν - e_m ν| ≤ relCeiling Γ * (α_p ν + e_m ν))
    (hSumA : Summable α_p) (hSumEp : Summable e_p) (hSumEm : Summable e_m)
    (hTrace : ∑' ν, α_p ν = ∑' ν, e_p ν) :
    let Φ_m := (ΔΘ / (2 * Real.pi)) * ∑' ν, (e_p ν + e_m ν)
    let τ_zm := ((m : ℝ) / ω) * (ΔΘ / (2 * Real.pi)) * ∑' ν, (e_p ν - e_m ν)
    |τ_zm| ≤ ((m : ℝ) / ω) * relCeiling Γ * Φ_m ∧
    (0 < Φ_m → |τ_zm| / (((m : ℝ) / ω) * Φ_m) ≤ relCeiling Γ ∧ relCeiling Γ < 1) ∧
    (∀ ν, e_p ν = α_p ν → |α_p ν - e_m ν| ≤ deltaMax Γ →
      |((m : ℝ) / ω) * (ΔΘ / (2 * Real.pi)) * (e_p ν - e_m ν)| ≤
        ((m : ℝ) / ω) * (ΔΘ / (2 * Real.pi)) * deltaMax Γ) := by
  dsimp only
  have _ := hNonneg
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hmw : 0 < (m : ℝ) / ω := div_pos hm_pos hω
  have hΔ : 0 < ΔΘ / (2 * Real.pi) := div_pos hΔΘ (by positivity)
  have hR_nonneg : 0 ≤ relCeiling Γ := div_nonneg hΓ (Real.sqrt_nonneg _)
  have hR_lt : relCeiling Γ < 1 := by
    unfold relCeiling
    rw [div_lt_one (Real.sqrt_pos.mpr (by positivity))]
    have hsq : Γ ^ 2 < 1 + Γ ^ 2 := by linarith
    calc Γ = Real.sqrt (Γ ^ 2) := (Real.sqrt_sq hΓ).symm
      _ < Real.sqrt (1 + Γ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg Γ) hsq
  have hSum_add : Summable (fun ν => α_p ν + e_m ν) := hSumA.add hSumEm
  have hSum_dom : Summable (fun ν => relCeiling Γ * (α_p ν + e_m ν)) := hSum_add.mul_left _
  have hSum_abs : Summable (fun ν => |α_p ν - e_m ν|) := by
    apply Summable.of_nonneg_of_le (fun ν => abs_nonneg _) hRel hSum_dom
  have hEqDiff : ∑' ν, (e_p ν - e_m ν) = ∑' ν, (α_p ν - e_m ν) := by
    rw [hSumEp.tsum_sub hSumEm, ← hTrace, ← hSumA.tsum_sub hSumEm]
  have hEqSum : ∑' ν, (e_p ν + e_m ν) = ∑' ν, (α_p ν + e_m ν) := by
    rw [hSumEp.tsum_add hSumEm, ← hTrace, ← hSumA.tsum_add hSumEm]
  have hSeries : |∑' ν, (e_p ν - e_m ν)| ≤ relCeiling Γ * ∑' ν, (e_p ν + e_m ν) := by
    rw [hEqDiff, hEqSum]
    calc |∑' ν, (α_p ν - e_m ν)|
        = ‖∑' ν, (α_p ν - e_m ν)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' ν, ‖α_p ν - e_m ν‖ := norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using hSum_abs)
      _ = ∑' ν, |α_p ν - e_m ν| := by simp [Real.norm_eq_abs]
      _ ≤ ∑' ν, (relCeiling Γ * (α_p ν + e_m ν)) := hSum_abs.tsum_le_tsum hRel hSum_dom
      _ = relCeiling Γ * ∑' ν, (α_p ν + e_m ν) := tsum_mul_left
  have hMain :
      |((m : ℝ) / ω) * (ΔΘ / (2 * Real.pi)) * ∑' ν, (e_p ν - e_m ν)| ≤
        ((m : ℝ) / ω) * relCeiling Γ * ((ΔΘ / (2 * Real.pi)) * ∑' ν, (e_p ν + e_m ν)) := by
    rw [abs_mul, abs_mul, abs_of_pos hmw, abs_of_pos hΔ]
    have := mul_le_mul_of_nonneg_left hSeries (mul_pos hmw hΔ).le
    linarith
  refine ⟨hMain, ?_, ?_⟩
  · intro hΦ
    refine ⟨?_, hR_lt⟩
    rw [div_le_iff₀ (mul_pos hmw hΦ)]
    linarith
  · intro ν hEq hΔle
    rw [hEq, abs_mul, abs_mul, abs_of_pos hmw, abs_of_pos hΔ]
    exact mul_le_mul_of_nonneg_left hΔle (mul_pos hmw hΔ).le

/-- Full Hilbert-space axisymmetric radiative angular-momentum torque ceiling (Eq. (31)):
derives the `+m ↔ -m` time-reversal pairing (`J.conj (ξ₊ ν) = ξ₋ ν`), per-subchannel
relative-contrast and `Δ_max` bounds directly from `HasBilinearNRBound J S Γ` and
`HasBilinearNRBound J (opTranspose J S) Γ`, and combines with azimuthal trace balance. -/
theorem theorem5_axisymmetric_torque_operator
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : RealStructure H) (S : H →L[ℂ] H) (Γ : ℝ)
    (hA : HasBilinearNRBound J S Γ)
    (hE : HasBilinearNRBound J (opTranspose J S) Γ)
    (m : ℕ) (hm : 1 ≤ m) (ω ΔΘ : ℝ) (hω : 0 < ω) (hΔΘ : 0 < ΔΘ)
    (eCos eSin : ℕ → H)
    (hCos : ∀ ν, ‖eCos ν‖ = 1 ∧ J.conj (eCos ν) = eCos ν)
    (hSin : ∀ ν, ‖eSin ν‖ = 1 ∧ J.conj (eSin ν) = eSin ν)
    (hOrth : ∀ ν, inner ℂ (eCos ν) (eSin ν) = 0)
    (hSumAp : Summable (fun ν => absorptivity S
      (((1 / Real.sqrt 2 : ℝ) : ℂ) • (eCos ν + Complex.I • eSin ν))))
    (hSumEp : Summable (fun ν => emissivity J S
      (((1 / Real.sqrt 2 : ℝ) : ℂ) • (eCos ν - Complex.I • eSin ν))))
    (hSumEm : Summable (fun ν => emissivity J S
      (((1 / Real.sqrt 2 : ℝ) : ℂ) • (eCos ν + Complex.I • eSin ν))))
    (hTrace :
      ∑' ν, absorptivity S (((1 / Real.sqrt 2 : ℝ) : ℂ) • (eCos ν + Complex.I • eSin ν)) =
      ∑' ν, emissivity J S (((1 / Real.sqrt 2 : ℝ) : ℂ) • (eCos ν - Complex.I • eSin ν))) :
    let ξp : ℕ → H := fun ν => ((1 / Real.sqrt 2 : ℝ) : ℂ) • (eCos ν + Complex.I • eSin ν)
    let ξm : ℕ → H := fun ν => ((1 / Real.sqrt 2 : ℝ) : ℂ) • (eCos ν - Complex.I • eSin ν)
    let α_p : ℕ → ℝ := fun ν => absorptivity S (ξp ν)
    let e_p : ℕ → ℝ := fun ν => emissivity J S (ξm ν)
    let e_m : ℕ → ℝ := fun ν => emissivity J S (ξp ν)
    let Φ_m := (ΔΘ / (2 * Real.pi)) * ∑' ν, (e_p ν + e_m ν)
    let τ_zm := ((m : ℝ) / ω) * (ΔΘ / (2 * Real.pi)) * ∑' ν, (e_p ν - e_m ν)
    (∀ ν, J.conj (ξp ν) = ξm ν ∧ ‖ξp ν‖ = 1 ∧ ‖ξm ν‖ = 1) ∧
    |τ_zm| ≤ ((m : ℝ) / ω) * relCeiling Γ * Φ_m ∧
    (0 < Φ_m → |τ_zm| / (((m : ℝ) / ω) * Φ_m) ≤ relCeiling Γ ∧ relCeiling Γ < 1) ∧
    (∀ ν, e_p ν = α_p ν →
      |((m : ℝ) / ω) * (ΔΘ / (2 * Real.pi)) * (e_p ν - e_m ν)| ≤
        ((m : ℝ) / ω) * (ΔΘ / (2 * Real.pi)) * deltaMax Γ) := by
  dsimp only
  set ξp : ℕ → H := fun ν => ((1 / Real.sqrt 2 : ℝ) : ℂ) • (eCos ν + Complex.I • eSin ν)
  set ξm : ℕ → H := fun ν => ((1 / Real.sqrt 2 : ℝ) : ℂ) • (eCos ν - Complex.I • eSin ν)
  have hPair : ∀ ν, J.conj (ξp ν) = ξm ν ∧ ‖ξp ν‖ = 1 ∧ ‖ξm ν‖ = 1 := by
    intro ν
    have hJ : J.conj (ξp ν) = ξm ν := by
      change J.conj (((1 / Real.sqrt 2 : ℝ) : ℂ) • (eCos ν + Complex.I • eSin ν)) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • (eCos ν - Complex.I • eSin ν)
      rw [J.conj_smul, J.conj_add, J.conj_smul, (hCos ν).2, (hSin ν).2]
      simp [sub_eq_add_neg]
    have hnormP : ‖ξp ν‖ = 1 := by
      have hsq : ‖ξp ν‖ ^ 2 = 1 := by
        change ‖((1 / Real.sqrt 2 : ℝ) : ℂ) • (eCos ν + Complex.I • eSin ν)‖ ^ 2 = 1
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt 2),
          mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hadd : ‖eCos ν + Complex.I • eSin ν‖ ^ 2 =
            ‖eCos ν‖ ^ 2 + 2 * (inner ℂ (eCos ν) (Complex.I • eSin ν)).re +
              ‖Complex.I • eSin ν‖ ^ 2 := by
          simpa using @norm_add_sq ℂ H _ _ _ (eCos ν) (Complex.I • eSin ν)
        rw [hadd, inner_smul_right, hOrth ν, mul_zero, Complex.zero_re, mul_zero, add_zero,
          norm_smul, Complex.norm_I, one_mul, (hCos ν).1, (hSin ν).1]
        norm_num
      nlinarith [norm_nonneg (ξp ν)]
    have hnormM : ‖ξm ν‖ = 1 := by
      rw [← hJ, J.norm_conj, hnormP]
    exact ⟨hJ, hnormP, hnormM⟩
  have hNonneg : ∀ ν, 0 ≤ absorptivity S (ξp ν) ∧ 0 ≤ emissivity J S (ξm ν) ∧
      0 ≤ emissivity J S (ξp ν) := by
    intro ν
    have hp := theorem2_hyperbolic_law J S Γ hA hE (ξp ν) (hPair ν).2.1
    have hm' := theorem2_hyperbolic_law J S Γ hA hE (ξm ν) (hPair ν).2.2
    exact ⟨hp.1, hm'.2.2.1, hp.2.2.1⟩
  have hRel : ∀ ν, |absorptivity S (ξp ν) - emissivity J S (ξp ν)| ≤
      relCeiling Γ * (absorptivity S (ξp ν) + emissivity J S (ξp ν)) := by
    intro ν
    have h1 := (theorem2_relative_contrast J S Γ hA hE (ξp ν) (hPair ν).2.1).1
    rw [abs_sub_comm, add_comm] at h1
    exact h1
  have hCore := theorem5_axisymmetric_torque_ceiling m hm ω ΔΘ Γ hω hΔΘ hA.1
    (fun ν => absorptivity S (ξp ν)) (fun ν => emissivity J S (ξm ν))
    (fun ν => emissivity J S (ξp ν)) hNonneg hRel hSumAp hSumEp hSumEm hTrace
  refine ⟨hPair, hCore.1, hCore.2.1, ?_⟩
  intro ν hEq
  have hΔ := (theorem2_kirchhoff_ceiling J S Γ hA hE (ξp ν) (hPair ν).2.1).1
  rw [abs_sub_comm] at hΔ
  exact hCore.2.2 ν hEq hΔ

/-- Theorem 5(1) Physical Attainment: For any magnetized Drude sphere (`ε_∞ ≥ 1`, `ω_p > 0`,
`γ > 0`, `ω_c ≠ 0`), there exists a unique Fröhlich-detuned frequency `ω_* > 0` solving
`X(ω_*) = √(1 + Γ²)`, at which the Rayleigh-limit electric-dipole `m = ±1` doublet attains
exact 100% equality `|e_{+1} - e_{-1}| / (e_{+1} + e_{-1}) = Γ / √(1 + Γ²)`. -/
theorem theorem5_rayleigh_drude_sphere_attainment
    (εinf ωp γ ωc : ℝ) (hεinf : 1 ≤ εinf) (hωp : 0 < ωp) (hγ : 0 < γ) (hωc : ωc ≠ 0) :
    let Γ := |ωc| / γ
    ∃! ω_star : ℝ, 0 < ω_star ∧
      rayleighDrudeX εinf ωp γ ω_star = Real.sqrt (1 + Γ ^ 2) ∧
      let εm := drudeEps 1 εinf ωp γ ω_star ωc (-1)
      let εp := drudeEps 1 εinf ωp γ ω_star ωc 1
      let ePlus := ((εm - 1) / (εm + 2)).im
      let eMinus := ((εp - 1) / (εp + 2)).im
      0 < ePlus + eMinus ∧
      |ePlus - eMinus| / (ePlus + eMinus) = relCeiling Γ := by
  dsimp only
  set Γ := |ωc| / γ
  set R := Real.sqrt (1 + Γ ^ 2)
  set a := εinf + 2
  have ha : 0 < a := by linarith
  have hΓ : 0 < Γ := div_pos (abs_pos.mpr hωc) hγ
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 1 + Γ ^ 2 := Real.sq_sqrt (by positivity)
  set b := a * γ * R
  have hb_pos : 0 < b := by positivity
  set disc := b ^ 2 + 4 * a * ωp ^ 2
  have hdisc_pos : 0 < disc := by positivity
  set ω_star := (b + Real.sqrt disc) / (2 * a)
  have hω_star_pos : 0 < ω_star := by positivity
  have hquad : a * ω_star ^ 2 - b * ω_star - ωp ^ 2 = 0 := by
    dsimp [ω_star]
    have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
    field_simp [ha.ne']
    nlinarith [hsq]
  have hX_star : rayleighDrudeX εinf ωp γ ω_star = R := by
    unfold rayleighDrudeX
    have hden : a * ω_star * γ ≠ 0 := by positivity
    rw [div_eq_iff hden]
    have : b * ω_star = R * (a * ω_star * γ) := by dsimp [b]; ring
    linarith
  -- Compute ((ε_s - 1) / (ε_s + 2)).im explicitly for any s : ℝ
  have him_formula : ∀ s : ℝ,
      let εs := drudeEps 1 εinf ωp γ ω_star ωc s
      ((εs - 1) / (εs + 2)).im =
        (3 * ωp ^ 2 / (a ^ 2 * ω_star * γ)) / ((R + s * (ωc / γ)) ^ 2 + 1) := by
    intro s
    dsimp only
    set D : ℂ := (ω_star : ℂ) * (((ω_star + s * ωc : ℝ) : ℂ) + Complex.I * (γ : ℂ))
    have hD_im : D.im = ω_star * γ := by
      simp [D, Complex.mul_im]
    have hD_re : D.re = ω_star * (ω_star + s * ωc) := by
      simp [D, Complex.mul_re]
    have hD_ne : D ≠ 0 := by
      intro h0
      have h1 := congr_arg Complex.im h0
      rw [hD_im, Complex.zero_im] at h1
      nlinarith
    set W : ℂ := (a : ℂ) * D - ((ωp ^ 2 : ℝ) : ℂ)
    have hW_re : W.re = a * ω_star * γ * (R + s * (ωc / γ)) := by
      have h1 : W.re = a * (ω_star * (ω_star + s * ωc)) - ωp ^ 2 := by
        dsimp only [W]
        rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.ofReal_re, hD_re]
        ring
      rw [h1]
      have h2 : a * ω_star ^ 2 - ωp ^ 2 = a * ω_star * γ * R := by
        have : b * ω_star = a * ω_star * γ * R := by dsimp [b]; ring
        linarith
      field_simp [hγ.ne']
      linarith
    have hW_im : W.im = a * ω_star * γ := by
      dsimp only [W]
      rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_im, hD_im]
      ring
    have hW_ne : W ≠ 0 := by
      intro h0
      have h1 := congr_arg Complex.im h0
      rw [hW_im, Complex.zero_im] at h1
      have : 0 < a * ω_star * γ := by positivity
      linarith
    have hfrac : (drudeEps 1 εinf ωp γ ω_star ωc s - 1) /
        (drudeEps 1 εinf ωp γ ω_star ωc s + 2) =
        (((εinf - 1) / a : ℝ) : ℂ) - (((3 * ωp ^ 2 / a : ℝ) : ℂ)) * W⁻¹ := by
      unfold drudeEps
      change ((1 : ℂ) * ((εinf : ℂ) - ((ωp ^ 2 : ℝ) : ℂ) / D) - 1) /
          ((1 : ℂ) * ((εinf : ℂ) - ((ωp ^ 2 : ℝ) : ℂ) / D) + 2) = _
      have hε_sub : (1 : ℂ) * ((εinf : ℂ) - ((ωp ^ 2 : ℝ) : ℂ) / D) - 1 =
          (((εinf - 1 : ℝ) : ℂ) * D - ((ωp ^ 2 : ℝ) : ℂ)) / D := by
        field_simp [hD_ne]
        push_cast
        ring
      have hε_add : (1 : ℂ) * ((εinf : ℂ) - ((ωp ^ 2 : ℝ) : ℂ) / D) + 2 = W / D := by
        dsimp [W, a]
        field_simp [hD_ne]
        push_cast
        ring
      rw [hε_sub, hε_add, div_div_div_cancel_right₀ hD_ne]
      have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      push_cast
      field_simp [hW_ne, haC]
      dsimp [W, a]
      push_cast
      ring
    rw [hfrac]
    have him1 : ((((εinf - 1) / a : ℝ) : ℂ) - (((3 * ωp ^ 2 / a : ℝ) : ℂ)) * W⁻¹).im =
        -(3 * ωp ^ 2 / a) * (W⁻¹).im := by
      rw [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [him1, Complex.inv_im, Complex.normSq_apply]
    have hnormSq : W.re * W.re + W.im * W.im =
        (a * ω_star * γ) ^ 2 * ((R + s * (ωc / γ)) ^ 2 + 1) := by
      rw [hW_re, hW_im]
      ring
    rw [hnormSq, hW_im]
    have hden1 : (R + s * (ωc / γ)) ^ 2 + 1 ≠ 0 := by positivity
    have hden2 : a * ω_star * γ ≠ 0 := by positivity
    field_simp [ha.ne', hω_star_pos.ne', hγ.ne', hden1, hden2]
  refine ⟨ω_star, ⟨hω_star_pos, hX_star, ?_, ?_⟩, ?_⟩
  · have hp := him_formula (-1)
    have hm := him_formula 1
    dsimp only at hp hm ⊢
    rw [hp, hm]
    have hC : 0 < 3 * ωp ^ 2 / (a ^ 2 * ω_star * γ) := by positivity
    have hd1 : 0 < (R + -1 * (ωc / γ)) ^ 2 + 1 := by positivity
    have hd2 : 0 < (R + 1 * (ωc / γ)) ^ 2 + 1 := by positivity
    positivity
  · have hp := him_formula (-1)
    have hm := him_formula 1
    dsimp only at hp hm ⊢
    rw [hp, hm]
    set C := 3 * ωp ^ 2 / (a ^ 2 * ω_star * γ)
    have hC : 0 < C := by positivity
    set g := ωc / γ
    have hg_sq : g ^ 2 = Γ ^ 2 := by
      dsimp [g, Γ]
      rw [div_pow, div_pow, sq_abs]
    have hg_abs : |g| = Γ := by
      dsimp [g, Γ]
      rw [abs_div, abs_of_pos hγ]
    set d1 := (R + -1 * g) ^ 2 + 1
    set d2 := (R + 1 * g) ^ 2 + 1
    have hd1 : 0 < d1 := by positivity
    have hd2 : 0 < d2 := by positivity
    have hnum : |C / d1 - C / d2| = C * (4 * R * Γ) / (d1 * d2) := by
      have h1 : C / d1 - C / d2 = C * (4 * R * g) / (d1 * d2) := by
        dsimp [d1, d2]
        field_simp [hd1.ne', hd2.ne']
        ring
      rw [h1, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hC, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos hR_pos, hg_abs, abs_of_pos (mul_pos hd1 hd2)]
    have hden : C / d1 + C / d2 = C * (4 * R ^ 2) / (d1 * d2) := by
      have hsum : d2 + d1 = 4 * R ^ 2 := by
        dsimp [d1, d2]
        nlinarith [hR_sq, hg_sq]
      calc C / d1 + C / d2 = C * (d2 + d1) / (d1 * d2) := by
              field_simp [hd1.ne', hd2.ne']
        _ = C * (4 * R ^ 2) / (d1 * d2) := by rw [hsum]
    rw [hnum, hden]
    unfold relCeiling
    change (C * (4 * R * Γ) / (d1 * d2)) / (C * (4 * R ^ 2) / (d1 * d2)) = Γ / R
    field_simp [hC.ne', hR_pos.ne', hd1.ne', hd2.ne']
  · intro ω hω
    rcases hω with ⟨hω_pos, hX_eq, _, _⟩
    unfold rayleighDrudeX at hX_eq
    have hden : a * ω * γ ≠ 0 := by positivity
    have h1 : a * ω ^ 2 - ωp ^ 2 = R * (a * ω * γ) := by
      exact (div_eq_iff hden).mp hX_eq
    have hq : a * ω ^ 2 - b * ω - ωp ^ 2 = 0 := by
      have : b * ω = R * (a * ω * γ) := by dsimp [b]; ring
      linarith
    have hsq : (2 * a * ω - b) ^ 2 = disc := by
      dsimp [disc]
      nlinarith [hq]
    have hpos : 0 < 2 * a * ω - b := by
      have : a * ω ^ 2 - b * ω = ωp ^ 2 := by linarith
      have : a * ω ^ 2 > b * ω := by nlinarith
      have : a * ω > b := by nlinarith
      nlinarith
    have hrt : 2 * a * ω - b = Real.sqrt disc := by
      rw [← hsq, Real.sqrt_sq hpos.le]
    dsimp [ω_star]
    field_simp [ha.ne']
    linarith

/-! ## Theorem 5(2): Arbitrary-Shape Chiral Spin-Resolved Kirchhoff Ceilings -/

/-- Theorem 5(2) (Eqs. (32)–(33)): Arbitrary-shape (possibly chiral) spin-resolved Kirchhoff
ceilings, vanishing identically for all reciprocal chiral bodies (`Γ = 0`). -/
theorem theorem5_chiral_spin_kirchhoff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : RealStructure H) (S : H →L[ℂ] H) (Γ : ℝ)
    (hA : HasBilinearNRBound J S Γ)
    (hE : HasBilinearNRBound J (opTranspose J S) Γ)
    (ξR ξL : H) (hR : ‖ξR‖ = 1) (hL : ‖ξL‖ = 1) :
    let eR := emissivity J S ξR
    let eL := emissivity J S ξL
    let αR := absorptivity S ξR
    let αL := absorptivity S ξL
    (Γ = 0 → deltaSpin eR eL αR αL = 0) ∧
    |deltaSpin eR eL αR αL| ≤ 2 * deltaMax Γ ∧
    |deltaSpin eR eL αR αL| ≤ relCeiling Γ * (eR + eL + αR + αL) := by
  dsimp only
  have hKR := (theorem2_kirchhoff_ceiling J S Γ hA hE ξR hR).1
  have hKL := (theorem2_kirchhoff_ceiling J S Γ hA hE ξL hL).1
  have hRR := (theorem2_relative_contrast J S Γ hA hE ξR hR).1
  have hRL := (theorem2_relative_contrast J S Γ hA hE ξL hL).1
  have hrew : deltaSpin (emissivity J S ξR) (emissivity J S ξL)
      (absorptivity S ξR) (absorptivity S ξL) =
      (emissivity J S ξR - absorptivity S ξR) - (emissivity J S ξL - absorptivity S ξL) := by
    unfold deltaSpin
    ring
  have htri : |deltaSpin (emissivity J S ξR) (emissivity J S ξL)
      (absorptivity S ξR) (absorptivity S ξL)| ≤
      |emissivity J S ξR - absorptivity S ξR| + |emissivity J S ξL - absorptivity S ξL| := by
    rw [hrew]
    exact abs_sub _ _
  refine ⟨?_, ?_, ?_⟩
  · intro hΓ0
    subst hΓ0
    have hd0 : deltaMax 0 = 0 := theorem2_deltaMax_properties.2.1.2
    rw [hd0] at hKR hKL
    have h1 : |deltaSpin (emissivity J S ξR) (emissivity J S ξL)
        (absorptivity S ξR) (absorptivity S ξL)| ≤ 0 := by linarith
    exact abs_nonpos_iff.mp h1
  · linarith
  · calc |deltaSpin (emissivity J S ξR) (emissivity J S ξL)
          (absorptivity S ξR) (absorptivity S ξL)|
        ≤ |emissivity J S ξR - absorptivity S ξR| + |emissivity J S ξL - absorptivity S ξL| := htri
      _ ≤ relCeiling Γ * (emissivity J S ξR + absorptivity S ξR) +
          relCeiling Γ * (emissivity J S ξL + absorptivity S ξL) := add_le_add hRR hRL
      _ = relCeiling Γ * (emissivity J S ξR + emissivity J S ξL +
            absorptivity S ξR + absorptivity S ξL) := by ring

/-- Theorem 5(2) Plane-wave cross-section truncation ceiling for arbitrary bounded 3D
(possibly chiral) scatterers in open vacuum. -/
theorem theorem5_chiral_spin_cross_section
    (Γ σ_emR σ_emL σ_absR σ_absL : ℝ) (hΓ : 0 ≤ Γ)
    (hR : |σ_emR - σ_absR| ≤ relCeiling Γ * (σ_emR + σ_absR))
    (hL : |σ_emL - σ_absL| ≤ relCeiling Γ * (σ_emL + σ_absL)) :
    (Γ = 0 → deltaSpin σ_emR σ_emL σ_absR σ_absL = 0) ∧
    |deltaSpin σ_emR σ_emL σ_absR σ_absL| ≤
      relCeiling Γ * (σ_emR + σ_emL + σ_absR + σ_absL) := by
  have hrew : deltaSpin σ_emR σ_emL σ_absR σ_absL = (σ_emR - σ_absR) - (σ_emL - σ_absL) := by
    unfold deltaSpin
    ring
  have htri : |deltaSpin σ_emR σ_emL σ_absR σ_absL| ≤ |σ_emR - σ_absR| + |σ_emL - σ_absL| := by
    rw [hrew]
    exact abs_sub _ _
  have hMain : |deltaSpin σ_emR σ_emL σ_absR σ_absL| ≤
      relCeiling Γ * (σ_emR + σ_emL + σ_absR + σ_absL) := by
    calc |deltaSpin σ_emR σ_emL σ_absR σ_absL|
        ≤ |σ_emR - σ_absR| + |σ_emL - σ_absL| := htri
      _ ≤ relCeiling Γ * (σ_emR + σ_absR) + relCeiling Γ * (σ_emL + σ_absL) := add_le_add hR hL
      _ = relCeiling Γ * (σ_emR + σ_emL + σ_absR + σ_absL) := by ring
  refine ⟨?_, hMain⟩
  intro hΓ0
  subst hΓ0
  have hrc0 : relCeiling 0 = 0 := by simp [relCeiling]
  rw [hrc0, zero_mul] at hMain
  exact abs_nonpos_iff.mp hMain

end NonreciprocalMaxwell

end
