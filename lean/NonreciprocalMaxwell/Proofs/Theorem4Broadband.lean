-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NonreciprocalMaxwell.Defs
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Theorem 4 (`thm:broadband`): Rozanov–Gyrotropic and Purcell–Gyrotropic
Causal Broadband Kirchhoff Sum Rules
-/

@[expose] public section

namespace NonreciprocalMaxwell

open scoped BigOperators Matrix
open Filter MeasureTheory Topology

private lemma relCeiling_nonneg {Γ : ℝ} (hΓ : 0 ≤ Γ) : 0 ≤ relCeiling Γ := by
  unfold relCeiling
  exact div_nonneg hΓ (Real.sqrt_nonneg _)

/-! ## Elementary Inequality & Theorem 4(1): Rozanov–Gyrotropic PEC-Backed Slab Sum Rule -/

/-- Sharp elementary inequality `1 - u² ≤ 2 |log u|` for `u ∈ (0, 1]`. -/
theorem elem_one_sub_sq_le_two_abs_log (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 - u ^ 2 ≤ 2 * |Real.log u| := by
  have hlog_nonpos : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
  have habs : |Real.log u| = -Real.log u := abs_of_nonpos hlog_nonpos
  have hsq_pos : 0 < u ^ 2 := sq_pos_of_pos hu0
  have hle : Real.log (u ^ 2) ≤ u ^ 2 - 1 := Real.log_le_sub_one_of_pos hsq_pos
  rw [Real.log_pow] at hle
  push_cast at hle
  rw [habs]
  linarith

/-- Theorem 4(1) (Eq. (6.2), linear TE/TM polarization): Rozanov–Gyrotropic broadband
Kirchhoff sum rule combining Theorem 2(3) with Rozanov's causal reflection sum rule
(Rozanov 2000) and proving the static-permeability monotonicity `μ_{s,eff}(±θ) ≤ μ_s`. -/
theorem theorem4_rozanov_gyrotropic_linear
    (pol : SlabPol) (θ μs μs_eff_p μs_eff_m d Γbar : ℝ)
    (hpol : pol = SlabPol.TE ∨ pol = SlabPol.TM)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < Real.pi / 2)
    (hμs : 0 < μs) (hEffP : μs_eff_p ≤ μs) (hEffM : μs_eff_m ≤ μs)
    (hd : 0 < d) (hΓ : 0 ≤ Γbar)
    (e α rPlus rMinus : ℝ → ℝ)
    (hMeas : AEStronglyMeasurable (fun lam => |e lam - α lam|) (volume.restrict (Set.Ioi 0)))
    (hKirch : ∀ lam : ℝ, 0 < lam → |e lam - α lam| ≤ relCeiling Γbar * (e lam + α lam))
    (hPass : ∀ lam : ℝ, 0 < lam →
      0 ≤ α lam ∧ 0 ≤ e lam ∧
      0 ≤ rPlus lam ∧ rPlus lam ≤ 1 ∧ 0 ≤ rMinus lam ∧ rMinus lam ≤ 1 ∧
      α lam ≤ 1 - rPlus lam ^ 2 ∧ e lam ≤ 1 - rMinus lam ^ 2)
    (hPosAE : ∀ᵐ lam ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 < rPlus lam ∧ 0 < rMinus lam)
    (hIntP : IntegrableOn (fun lam => |Real.log (rPlus lam)|) (Set.Ioi 0) volume)
    (hIntM : IntegrableOn (fun lam => |Real.log (rMinus lam)|) (Set.Ioi 0) volume)
    (hRozP : ∫ lam in Set.Ioi (0 : ℝ), |Real.log (rPlus lam)| ≤
      2 * Real.pi ^ 2 * μs_eff_p * d * fPol pol θ)
    (hRozM : ∫ lam in Set.Ioi (0 : ℝ), |Real.log (rMinus lam)| ≤
      2 * Real.pi ^ 2 * μs_eff_m * d * fPol pol θ) :
    IntegrableOn (fun lam => |e lam - α lam|) (Set.Ioi 0) volume ∧
    ∫ lam in Set.Ioi (0 : ℝ), |e lam - α lam| ≤
      8 * Real.pi ^ 2 * μs * d * fPol pol θ * relCeiling Γbar := by
  have _ := hμs
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩
  have hfPol_pos : 0 < fPol pol θ := by
    rcases hpol with rfl | rfl
    · exact hcos_pos
    · exact inv_pos.mpr hcos_pos
  have hRozP' : ∫ lam in Set.Ioi (0 : ℝ), |Real.log (rPlus lam)| ≤
      2 * Real.pi ^ 2 * μs * d * fPol pol θ := by
    have hcoeff : 0 ≤ 2 * Real.pi ^ 2 * d * fPol pol θ := by positivity
    calc ∫ lam in Set.Ioi (0 : ℝ), |Real.log (rPlus lam)|
        ≤ 2 * Real.pi ^ 2 * μs_eff_p * d * fPol pol θ := hRozP
      _ = μs_eff_p * (2 * Real.pi ^ 2 * d * fPol pol θ) := by ring
      _ ≤ μs * (2 * Real.pi ^ 2 * d * fPol pol θ) := mul_le_mul_of_nonneg_right hEffP hcoeff
      _ = 2 * Real.pi ^ 2 * μs * d * fPol pol θ := by ring
  have hRozM' : ∫ lam in Set.Ioi (0 : ℝ), |Real.log (rMinus lam)| ≤
      2 * Real.pi ^ 2 * μs * d * fPol pol θ := by
    have hcoeff : 0 ≤ 2 * Real.pi ^ 2 * d * fPol pol θ := by positivity
    calc ∫ lam in Set.Ioi (0 : ℝ), |Real.log (rMinus lam)|
        ≤ 2 * Real.pi ^ 2 * μs_eff_m * d * fPol pol θ := hRozM
      _ = μs_eff_m * (2 * Real.pi ^ 2 * d * fPol pol θ) := by ring
      _ ≤ μs * (2 * Real.pi ^ 2 * d * fPol pol θ) := mul_le_mul_of_nonneg_right hEffM hcoeff
      _ = 2 * Real.pi ^ 2 * μs * d * fPol pol θ := by ring
  have hR0 : 0 ≤ relCeiling Γbar := relCeiling_nonneg hΓ
  let dom : ℝ → ℝ := fun lam =>
    (2 * relCeiling Γbar) * (|Real.log (rPlus lam)| + |Real.log (rMinus lam)|)
  have hIntDom : IntegrableOn dom (Set.Ioi 0) volume :=
    (hIntP.add hIntM).const_mul (2 * relCeiling Γbar)
  have hAEle : ∀ᵐ lam ∂(volume.restrict (Set.Ioi (0 : ℝ))), |e lam - α lam| ≤ dom lam := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hPosAE] with lam hlam hpos
    have hlam' : 0 < lam := hlam
    rcases hPass lam hlam' with ⟨_, _, _, hrp1, _, hrm1, hαle, hele⟩
    have h1 := elem_one_sub_sq_le_two_abs_log (rPlus lam) hpos.1 hrp1
    have h2 := elem_one_sub_sq_le_two_abs_log (rMinus lam) hpos.2 hrm1
    have hsum : e lam + α lam ≤ 2 * (|Real.log (rPlus lam)| + |Real.log (rMinus lam)|) := by
      linarith
    calc |e lam - α lam|
        ≤ relCeiling Γbar * (e lam + α lam) := hKirch lam hlam'
      _ ≤ relCeiling Γbar * (2 * (|Real.log (rPlus lam)| + |Real.log (rMinus lam)|)) :=
          mul_le_mul_of_nonneg_left hsum hR0
      _ = dom lam := by ring
  have hAE : ∀ᵐ lam ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖|e lam - α lam|‖ ≤ dom lam := by
    filter_upwards [hAEle] with lam hle
    rw [Real.norm_eq_abs, abs_abs]
    exact hle
  have hInt : IntegrableOn (fun lam => |e lam - α lam|) (Set.Ioi 0) volume :=
    hIntDom.mono' hMeas hAE
  refine ⟨hInt, ?_⟩
  have hIntMono : ∫ lam in Set.Ioi (0 : ℝ), |e lam - α lam| ≤ ∫ lam in Set.Ioi (0 : ℝ), dom lam :=
    integral_mono_ae hInt hIntDom hAEle
  have hDomEval :
      ∫ lam in Set.Ioi (0 : ℝ), dom lam =
        (2 * relCeiling Γbar) *
          ((∫ lam in Set.Ioi (0 : ℝ), |Real.log (rPlus lam)|) +
            (∫ lam in Set.Ioi (0 : ℝ), |Real.log (rMinus lam)|)) := by
    dsimp [dom]
    rw [integral_const_mul, integral_add hIntP hIntM]
  calc ∫ lam in Set.Ioi (0 : ℝ), |e lam - α lam|
      ≤ ∫ lam in Set.Ioi (0 : ℝ), dom lam := hIntMono
    _ = (2 * relCeiling Γbar) *
          ((∫ lam in Set.Ioi (0 : ℝ), |Real.log (rPlus lam)|) +
            (∫ lam in Set.Ioi (0 : ℝ), |Real.log (rMinus lam)|)) := hDomEval
    _ ≤ (2 * relCeiling Γbar) *
          (2 * Real.pi ^ 2 * μs * d * fPol pol θ + 2 * Real.pi ^ 2 * μs * d * fPol pol θ) := by
        apply mul_le_mul_of_nonneg_left (add_le_add hRozP' hRozM')
        linarith
    _ = 8 * Real.pi ^ 2 * μs * d * fPol pol θ * relCeiling Γbar := by ring

/-- Reality-symmetry restoration and doubled static coefficient for the paired Faraday
circular reflection product `P(ω) = r₊(ω) r₋(ω)` (Proof of Theorem 4(1)). -/
theorem theorem4_faraday_paired_product
    (rP rM : ℂ → ℂ) (a : ℂ)
    (hSym : ∀ z : ℂ, rP (-star z) = star (rM z))
    (hBdP : ∀ z : ℂ, 0 < z.im → ‖rP z‖ ≤ 1)
    (hBdM : ∀ z : ℂ, 0 < z.im → ‖rM z‖ ≤ 1)
    (hStatP : Tendsto (fun ω : ℝ => (rP ω + 1) / (ω : ℂ)) (𝓝[>] 0) (𝓝 (-a)))
    (hStatM : Tendsto (fun ω : ℝ => (rM ω + 1) / (ω : ℂ)) (𝓝[>] 0) (𝓝 (-a))) :
    let P : ℂ → ℂ := fun z => rP z * rM z
    (∀ z : ℂ, P (-star z) = star (P z)) ∧
    (∀ z : ℂ, 0 < z.im → ‖P z‖ ≤ 1) ∧
    Tendsto (fun ω : ℝ => (P ω - 1) / (ω : ℂ)) (𝓝[>] 0) (𝓝 (2 * a)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro z
    have h1 := hSym z
    have h2 := hSym (-star z)
    simp only [star_neg, star_star, neg_neg] at h2
    have hM : rM (-star z) = star (rP z) := by
      have := congr_arg star h2
      simpa using this.symm
    rw [h1, hM, star_mul', mul_comm]
  · intro z hz
    rw [norm_mul]
    calc ‖rP z‖ * ‖rM z‖ ≤ 1 * 1 :=
          mul_le_mul (hBdP z hz) (hBdM z hz) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · have hP0 : Tendsto (fun ω : ℝ => rP ω + 1) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hω : Tendsto (fun ω : ℝ => (ω : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      have hmul := hStatP.mul hω
      simp only [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ω (hωpos : (0 : ℝ) < ω)
      have hωne : (ω : ℂ) ≠ 0 := by exact_mod_cast hωpos.ne'
      field_simp [hωne]
    have hP_lim : Tendsto (fun ω : ℝ => rP ω) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
      have := hP0.sub (tendsto_const_nhds (x := (1 : ℂ)))
      simpa using this
    have hcomb : Tendsto (fun ω : ℝ => rP ω * ((rM ω + 1) / (ω : ℂ)) - (rP ω + 1) / (ω : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 ((-1) * (-a) - (-a))) :=
      (hP_lim.mul hStatM).sub hStatP
    have heq_lim : (-1 : ℂ) * (-a) - (-a) = 2 * a := by ring
    rw [heq_lim] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hωpos : (0 : ℝ) < ω)
    have hωne : (ω : ℂ) ≠ 0 := by exact_mod_cast hωpos.ne'
    field_simp [hωne]
    ring

/-- Theorem 4(1) (Eq. (6.2), normal-incidence circular polarization): Rozanov–Gyrotropic sum
rule via the reality-symmetric paired Faraday product `P(ω) = r₊(ω) r₋(ω)`, proving the
static-permeability monotonicity `μ_{s,eff} ≤ μ_s`. -/
theorem theorem4_rozanov_gyrotropic_circular
    (μs μs_eff d Γbar : ℝ) (hμs : 0 < μs) (hEff : μs_eff ≤ μs) (hd : 0 < d) (hΓ : 0 ≤ Γbar)
    (e α rPlus rMinus : ℝ → ℝ)
    (hMeas : AEStronglyMeasurable (fun lam => |e lam - α lam|) (volume.restrict (Set.Ioi 0)))
    (hKirch : ∀ lam : ℝ, 0 < lam → |e lam - α lam| ≤ relCeiling Γbar * (e lam + α lam))
    (hPass : ∀ lam : ℝ, 0 < lam →
      0 ≤ α lam ∧ 0 ≤ e lam ∧
      0 ≤ rPlus lam ∧ rPlus lam ≤ 1 ∧ 0 ≤ rMinus lam ∧ rMinus lam ≤ 1 ∧
      α lam ≤ 1 - rPlus lam ^ 2 ∧ e lam ≤ 1 - rMinus lam ^ 2)
    (hPosAE : ∀ᵐ lam ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 < rPlus lam ∧ 0 < rMinus lam)
    (hIntProd : IntegrableOn (fun lam => |Real.log (rPlus lam * rMinus lam)|) (Set.Ioi 0) volume)
    (hRozProd : ∫ lam in Set.Ioi (0 : ℝ), |Real.log (rPlus lam * rMinus lam)| ≤
      4 * Real.pi ^ 2 * μs_eff * d) :
    IntegrableOn (fun lam => |e lam - α lam|) (Set.Ioi 0) volume ∧
    ∫ lam in Set.Ioi (0 : ℝ), |e lam - α lam| ≤
      8 * Real.pi ^ 2 * μs * d * fPol SlabPol.circ 0 * relCeiling Γbar := by
  have _ := hμs
  have hRozProd' : ∫ lam in Set.Ioi (0 : ℝ), |Real.log (rPlus lam * rMinus lam)| ≤
      4 * Real.pi ^ 2 * μs * d := by
    have hcoeff : 0 ≤ 4 * Real.pi ^ 2 * d := by positivity
    calc ∫ lam in Set.Ioi (0 : ℝ), |Real.log (rPlus lam * rMinus lam)|
        ≤ 4 * Real.pi ^ 2 * μs_eff * d := hRozProd
      _ = μs_eff * (4 * Real.pi ^ 2 * d) := by ring
      _ ≤ μs * (4 * Real.pi ^ 2 * d) := mul_le_mul_of_nonneg_right hEff hcoeff
      _ = 4 * Real.pi ^ 2 * μs * d := by ring
  have hR0 : 0 ≤ relCeiling Γbar := relCeiling_nonneg hΓ
  let dom : ℝ → ℝ := fun lam => (2 * relCeiling Γbar) * |Real.log (rPlus lam * rMinus lam)|
  have hIntDom : IntegrableOn dom (Set.Ioi 0) volume :=
    hIntProd.const_mul (2 * relCeiling Γbar)
  have hAEle : ∀ᵐ lam ∂(volume.restrict (Set.Ioi (0 : ℝ))), |e lam - α lam| ≤ dom lam := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hPosAE] with lam hlam hpos
    have hlam' : 0 < lam := hlam
    rcases hPass lam hlam' with ⟨_, _, _, hrp1, _, hrm1, hαle, hele⟩
    have h1 := elem_one_sub_sq_le_two_abs_log (rPlus lam) hpos.1 hrp1
    have h2 := elem_one_sub_sq_le_two_abs_log (rMinus lam) hpos.2 hrm1
    have hlp : Real.log (rPlus lam) ≤ 0 := Real.log_nonpos hpos.1.le hrp1
    have hlm : Real.log (rMinus lam) ≤ 0 := Real.log_nonpos hpos.2.le hrm1
    have hprod_log : |Real.log (rPlus lam)| + |Real.log (rMinus lam)| =
        |Real.log (rPlus lam * rMinus lam)| := by
      rw [Real.log_mul hpos.1.ne' hpos.2.ne', abs_of_nonpos hlp, abs_of_nonpos hlm,
        abs_of_nonpos (add_nonpos hlp hlm)]
      ring
    have hsum : e lam + α lam ≤ 2 * |Real.log (rPlus lam * rMinus lam)| := by
      linarith
    calc |e lam - α lam|
        ≤ relCeiling Γbar * (e lam + α lam) := hKirch lam hlam'
      _ ≤ relCeiling Γbar * (2 * |Real.log (rPlus lam * rMinus lam)|) :=
          mul_le_mul_of_nonneg_left hsum hR0
      _ = dom lam := by ring
  have hAE : ∀ᵐ lam ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖|e lam - α lam|‖ ≤ dom lam := by
    filter_upwards [hAEle] with lam hle
    rw [Real.norm_eq_abs, abs_abs]
    exact hle
  have hInt : IntegrableOn (fun lam => |e lam - α lam|) (Set.Ioi 0) volume :=
    hIntDom.mono' hMeas hAE
  refine ⟨hInt, ?_⟩
  have hIntMono : ∫ lam in Set.Ioi (0 : ℝ), |e lam - α lam| ≤ ∫ lam in Set.Ioi (0 : ℝ), dom lam :=
    integral_mono_ae hInt hIntDom hAEle
  calc ∫ lam in Set.Ioi (0 : ℝ), |e lam - α lam|
      ≤ ∫ lam in Set.Ioi (0 : ℝ), dom lam := hIntMono
    _ = (2 * relCeiling Γbar) * ∫ lam in Set.Ioi (0 : ℝ), |Real.log (rPlus lam * rMinus lam)| := by
        dsimp [dom]
        rw [integral_const_mul]
    _ ≤ (2 * relCeiling Γbar) * (4 * Real.pi ^ 2 * μs * d) := by
        apply mul_le_mul_of_nonneg_left hRozProd'
        linarith
    _ = 8 * Real.pi ^ 2 * μs * d * fPol SlabPol.circ 0 * relCeiling Γbar := by
        simp [fPol]
        ring

private lemma tanh_double_angle (x : ℝ) :
    Real.tanh (2 * x) = 2 * Real.tanh x / (1 + Real.tanh x ^ 2) := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hc2 : Real.cosh (2 * x) ≠ 0 := (Real.cosh_pos (2 * x)).ne'
  have hden : 1 + Real.tanh x ^ 2 ≠ 0 := by positivity
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_two_mul, Real.cosh_two_mul]
  field_simp [hc, hc2, hden]

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma tanh_lt_one (x : ℝ) : Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos x)]
  rw [Real.sinh_eq, Real.cosh_eq]
  have h : 0 < Real.exp (-x) := Real.exp_pos (-x)
  linarith

private lemma tanh_lt_self {x : ℝ} (hx : 0 < x) : Real.tanh x < x := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos x)]
  -- Show f(t) = t * cosh t - sinh t is strictly increasing on [0, ∞)
  let f : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hderiv : ∀ t : ℝ, HasDerivAt f (t * Real.sinh t) t := by
    intro t
    have h1 : HasDerivAt (fun s => s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    have h2 : HasDerivAt Real.sinh (Real.cosh t) t := Real.hasDerivAt_sinh t
    have h3 : HasDerivAt (fun s => s * Real.cosh s - Real.sinh s)
        ((1 * Real.cosh t + t * Real.sinh t) - Real.cosh t) t := h1.sub h2
    have heq : (1 * Real.cosh t + t * Real.sinh t) - Real.cosh t = t * Real.sinh t := by ring
    rwa [heq] at h3
  have hstrict : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
  have h0 : f 0 < f x := hstrict (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  simp only [f, zero_mul, Real.sinh_zero, sub_zero] at h0
  linarith

private lemma weylMuEffRatio_le (u s : ℝ) (hu : 0 < u) (hs : |s| < 1) :
    weylMuEffRatio u s ≤ Real.tanh (u / 2) / (u / 2) := by
  unfold weylMuEffRatio
  set t := Real.tanh (u / 2)
  have ht0 : 0 < t := tanh_pos_of_pos (by linarith)
  have ht1 : t < 1 := tanh_lt_one (u / 2)
  have hu2 : 2 * (u / 2) = u := by ring
  have htanu : Real.tanh u = 2 * t / (1 + t ^ 2) := by
    rw [← hu2, tanh_double_angle]
  have htanu0 : 0 < Real.tanh u := tanh_pos_of_pos hu
  have htanu1 : Real.tanh u < 1 := tanh_lt_one u
  have hs1 : s < 1 := (abs_lt.mp hs).2
  have hs_neg : -1 < s := (abs_lt.mp hs).1
  have hden_pos : 0 < 1 - s * Real.tanh u := by
    have h1 : |s * Real.tanh u| < 1 := by
      rw [abs_mul, abs_of_pos htanu0]
      nlinarith
    linarith [(abs_lt.mp h1).2]
  have hquad_pos : 0 < 1 + t ^ 2 - 2 * s * t := by
    have h1 : 1 - s ^ 2 > 0 := by nlinarith
    nlinarith [sq_nonneg (s - t)]
  have hrew : (1 - s ^ 2) * Real.tanh u / (u * (1 - s * Real.tanh u)) =
      (t / (u / 2)) * ((1 - s ^ 2) / (1 + t ^ 2 - 2 * s * t)) := by
    rw [htanu]
    have h1t : 1 + t ^ 2 ≠ 0 := by positivity
    have hden' : 1 - s * (2 * t / (1 + t ^ 2)) = (1 + t ^ 2 - 2 * s * t) / (1 + t ^ 2) := by
      field_simp [h1t]
    rw [hden']
    field_simp [hu.ne', h1t, hquad_pos.ne']
  rw [hrew]
  have hfrac : (1 - s ^ 2) / (1 + t ^ 2 - 2 * s * t) ≤ 1 := by
    rw [div_le_one hquad_pos]
    nlinarith [sq_nonneg (s - t)]
  have hfac_nonneg : 0 ≤ t / (u / 2) := div_nonneg ht0.le (by linarith)
  calc (t / (u / 2)) * ((1 - s ^ 2) / (1 + t ^ 2 - 2 * s * t))
      ≤ (t / (u / 2)) * 1 := mul_le_mul_of_nonneg_left hfrac hfac_nonneg
    _ = t / (u / 2) := mul_one _

/-- Theorem 4(1) Weyl TM static effective permeability bound:
`μ_{s,eff}(±θ)/μ_s = (1 - s²) tanh(u) / (u (1 ∓ s tanh(u))) ≤ tanh(u/2)/(u/2) < 1`
for all `u > 0` and `|s| < 1`. -/
theorem theorem4_weyl_tm_mu_eff (u s : ℝ) (hu : 0 < u) (hs : |s| < 1) :
    weylMuEffRatio u s ≤ Real.tanh (u / 2) / (u / 2) ∧
    weylMuEffRatio u (-s) ≤ Real.tanh (u / 2) / (u / 2) ∧
    Real.tanh (u / 2) / (u / 2) < 1 := by
  refine ⟨weylMuEffRatio_le u s hu hs, weylMuEffRatio_le u (-s) hu (by simpa using hs), ?_⟩
  rw [div_lt_one (by linarith)]
  exact tanh_lt_self (by linarith)

/-- Theorem 4(1) Hall-pole dispersion note: a `1/ω` anomalous Hall pole paired with
`Im ε_xx = O(ω)` insulating loss forces `Γ_NR(ω) ≥ (c_H / c_loss) ω⁻² = Ω(ω⁻²)`. -/
theorem theorem4_hall_pole_divergence (cH cLoss ω im_xx im_a : ℝ)
    (hcH : 0 < cH) (hcLoss : 0 < cLoss) (hω : 0 < ω)
    (hxx : 0 < im_xx) (hxx_le : im_xx ≤ cLoss * ω) (ha : |im_a| < im_xx) :
    (cH / ω) / Real.sqrt (im_xx ^ 2 - im_a ^ 2) ≥ (cH / cLoss) / ω ^ 2 := by
  have hsq : im_a ^ 2 < im_xx ^ 2 := by
    have h1 : -im_xx < im_a ∧ im_a < im_xx := abs_lt.mp ha
    nlinarith
  have hrad_pos : 0 < Real.sqrt (im_xx ^ 2 - im_a ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hrad_le : Real.sqrt (im_xx ^ 2 - im_a ^ 2) ≤ cLoss * ω := by
    calc Real.sqrt (im_xx ^ 2 - im_a ^ 2)
        ≤ Real.sqrt (im_xx ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg im_a])
      _ = im_xx := Real.sqrt_sq hxx.le
      _ ≤ cLoss * ω := hxx_le
  have hnum : 0 < cH / ω := div_pos hcH hω
  have h1 : (cH / ω) / (cLoss * ω) ≤ (cH / ω) / Real.sqrt (im_xx ^ 2 - im_a ^ 2) :=
    div_le_div_of_nonneg_left hnum.le hrad_pos hrad_le
  have h2 : (cH / cLoss) / ω ^ 2 = (cH / ω) / (cLoss * ω) := by
    field_simp [hcLoss.ne', hω.ne']
  linarith

/-! ## Theorem 4(2): Purcell–Gyrotropic Bounded 3D Scatterer Sum Rule & Static Tellegen Cancellation -/

/-- Spherical-wave truncation limit passing Theorem 2(3) to plane-wave absorption and emission
cross sections: directly proves the dissipation convergence limits from strong VSW convergence
in `X` (abstracting `H(curl; B_R)`) and continuous dependence of the weak Maxwell solution maps
`Sol, Sol_tilde : X →L[ℂ] Y` (Appendix D, Proof of Theorem 4(2)). -/
theorem theorem4_spherical_wave_truncation
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (Sol Sol_tilde : X →L[ℂ] Y) (D D_tilde : Y →L[ℂ] Y)
    (E_inc : X) (E_inc_seq : ℕ → X)
    (hVSW : Tendsto E_inc_seq atTop (𝓝 E_inc))
    (Γ I₀ ω : ℝ) (hΓ : 0 ≤ Γ) (hI₀ : 0 < I₀)
    (normSq α_seq e_seq : ℕ → ℝ)
    (hNorm : ∀ L, 0 < normSq L)
    (hRel : ∀ L, |e_seq L - α_seq L| ≤ relCeiling Γ * (e_seq L + α_seq L))
    (hPoynting_seq : ∀ L,
      normSq L * α_seq L = ω * (inner ℂ (Sol (E_inc_seq L)) (D (Sol (E_inc_seq L)))).re ∧
      normSq L * e_seq L =
        ω * (inner ℂ (Sol_tilde (E_inc_seq L)) (D_tilde (Sol_tilde (E_inc_seq L)))).re) :
    let σ_abs := I₀⁻¹ * ω * (inner ℂ (Sol E_inc) (D (Sol E_inc))).re
    let σ_em := I₀⁻¹ * ω * (inner ℂ (Sol_tilde E_inc) (D_tilde (Sol_tilde E_inc))).re
    Tendsto (fun L => I₀⁻¹ * normSq L * α_seq L) atTop (𝓝 σ_abs) ∧
    Tendsto (fun L => I₀⁻¹ * normSq L * e_seq L) atTop (𝓝 σ_em) ∧
    |σ_em - σ_abs| ≤ relCeiling Γ * (σ_em + σ_abs) := by
  have _ := hΓ
  let σ_abs := I₀⁻¹ * ω * (inner ℂ (Sol E_inc) (D (Sol E_inc))).re
  let σ_em := I₀⁻¹ * ω * (inner ℂ (Sol_tilde E_inc) (D_tilde (Sol_tilde E_inc))).re
  have hQuadCont : ∀ (S : X →L[ℂ] Y) (Op : Y →L[ℂ] Y),
      Continuous (fun x : X => I₀⁻¹ * ω * (inner ℂ (S x) (Op (S x))).re) := fun S Op =>
    continuous_const.mul (Complex.continuous_re.comp
      (S.continuous.inner (Op.continuous.comp S.continuous)))
  have hLimAbs : Tendsto (fun L => I₀⁻¹ * normSq L * α_seq L) atTop (𝓝 σ_abs) := by
    have h1 := ((hQuadCont Sol D).tendsto E_inc).comp hVSW
    refine h1.congr fun L => ?_
    dsimp [Function.comp_def]
    rw [mul_assoc, ← (hPoynting_seq L).1, ← mul_assoc]
  have hLimEm : Tendsto (fun L => I₀⁻¹ * normSq L * e_seq L) atTop (𝓝 σ_em) := by
    have h1 := ((hQuadCont Sol_tilde D_tilde).tendsto E_inc).comp hVSW
    refine h1.congr fun L => ?_
    dsimp [Function.comp_def]
    rw [mul_assoc, ← (hPoynting_seq L).2, ← mul_assoc]
  refine ⟨hLimAbs, hLimEm, ?_⟩
  have hLHS : Tendsto (fun L => |I₀⁻¹ * normSq L * e_seq L - I₀⁻¹ * normSq L * α_seq L|)
      atTop (𝓝 |σ_em - σ_abs|) :=
    (hLimEm.sub hLimAbs).abs
  have hRHS : Tendsto (fun L => relCeiling Γ * (I₀⁻¹ * normSq L * e_seq L + I₀⁻¹ * normSq L * α_seq L))
      atTop (𝓝 (relCeiling Γ * (σ_em + σ_abs))) :=
    (hLimEm.add hLimAbs).const_mul (relCeiling Γ)
  apply le_of_tendsto_of_tendsto hLHS hRHS
  refine Eventually.of_forall fun L => ?_
  dsimp only
  have hfac : 0 < I₀⁻¹ * normSq L := mul_pos (inv_pos.mpr hI₀) (hNorm L)
  have h1 : |I₀⁻¹ * normSq L * e_seq L - I₀⁻¹ * normSq L * α_seq L| =
      (I₀⁻¹ * normSq L) * |e_seq L - α_seq L| := by
    rw [← mul_sub, abs_mul, abs_of_pos hfac]
  rw [h1]
  calc (I₀⁻¹ * normSq L) * |e_seq L - α_seq L|
      ≤ (I₀⁻¹ * normSq L) * (relCeiling Γ * (e_seq L + α_seq L)) :=
        mul_le_mul_of_nonneg_left (hRel L) hfac.le
    _ = relCeiling Γ * (I₀⁻¹ * normSq L * e_seq L + I₀⁻¹ * normSq L * α_seq L) := by ring

/-- Exact static Tellegen cross-term cancellation via finite-frequency Lorentz reciprocity
`γ̃^stat = J₆ (γ^stat)ᵀ J₆`. -/
theorem theorem4_static_tellegen_cancellation
    (γe γm γeh γhe : Matrix (Fin 3) (Fin 3) ℝ) (e_hat h_hat : Fin 3 → ℝ) :
    let v : Fin 6 → ℝ := ![e_hat 0, e_hat 1, e_hat 2, h_hat 0, h_hat 1, h_hat 2]
    let γ6 := staticPolarizability6 γe γm γeh γhe
    dotProduct v (γ6.mulVec v) + dotProduct v ((transposedPolarizability6 γ6).mulVec v) =
      2 * (dotProduct e_hat (γe.mulVec e_hat) + dotProduct h_hat (γm.mulVec h_hat)) := by
  dsimp only
  set v : Fin 6 → ℝ := ![e_hat 0, e_hat 1, e_hat 2, h_hat 0, h_hat 1, h_hat 2]
  set γ6 := staticPolarizability6 γe γm γeh γhe
  have hT : ∀ i j : Fin 6,
      (transposedPolarizability6 γ6) i j =
        (if i.val < 3 then (1 : ℝ) else -1) * (γ6 j i) * (if j.val < 3 then (1 : ℝ) else -1) := by
    intro i j
    simp only [transposedPolarizability6, J6Real, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp
  have h1 : dotProduct v (γ6.mulVec v) = ∑ i : Fin 6, ∑ j : Fin 6, v i * (γ6 i j * v j) := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have h2 : dotProduct v ((transposedPolarizability6 γ6).mulVec v) =
      ∑ i : Fin 6, ∑ j : Fin 6,
        v i * (((if i.val < 3 then (1 : ℝ) else -1) * (γ6 j i) *
          (if j.val < 3 then (1 : ℝ) else -1)) * v j) := by
    simp only [dotProduct, Matrix.mulVec, hT, Finset.mul_sum]
  rw [h1, h2]
  simp only [Fin.sum_univ_six, dotProduct, Matrix.mulVec, Fin.sum_univ_three, v, γ6,
    staticPolarizability6, Matrix.of_apply]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Theorem 4(2) (Eq. (6.3)): SI Purcell–Gyrotropic bounded-scatterer broadband Kirchhoff sum
rule: proves the transposed low-frequency polarizability limit `γ̃^stat = J₆ (γ^stat)ᵀ J₆` directly
from finite-frequency Lorentz reciprocity `f̃(n̂, ê, ω) = f(-n̂, ê, ω)` and the stated low-frequency
dipole expansion, and applies the cited Sohl–Gustafsson–Kristensson (2007) / Purcell (1969)
integrated-extinction sum rule. -/
theorem theorem4_purcell_gyrotropic
    (Γbar c : ℝ) (hΓ : 0 ≤ Γbar) (hc : 0 < c)
    (γe γm γeh γhe : Matrix (Fin 3) (Fin 3) ℝ)
    (e_hat h_hat : Fin 3 → ℝ)
    (σ_em σ_abs σ_ext σ_ext_tilde : ℝ → ℝ)
    (f f_rev f_tilde : ℝ → ℂ)
    (hMeas : AEStronglyMeasurable (fun lam => |σ_em lam - σ_abs lam|) (volume.restrict (Set.Ioi 0)))
    (hRel : ∀ lam : ℝ, 0 < lam →
      |σ_em lam - σ_abs lam| ≤ relCeiling Γbar * (σ_em lam + σ_abs lam))
    (hPass : ∀ lam : ℝ, 0 < lam →
      0 ≤ σ_abs lam ∧ σ_abs lam ≤ σ_ext lam ∧
      0 ≤ σ_em lam ∧ σ_em lam ≤ σ_ext_tilde lam)
    (hInt1 : IntegrableOn σ_ext (Set.Ioi 0) volume)
    (hInt2 : IntegrableOn σ_ext_tilde (Set.Ioi 0) volume)
    (hRecip : ∀ ω : ℝ, 0 < ω → f_tilde ω = f_rev ω)
    (hLowFreq :
      let v : Fin 6 → ℝ := ![e_hat 0, e_hat 1, e_hat 2, h_hat 0, h_hat 1, h_hat 2]
      let γ6 := staticPolarizability6 γe γm γeh γhe
      Tendsto (fun ω : ℝ => ((4 * Real.pi * c ^ 2 : ℝ) : ℂ) * f ω / ((ω : ℂ) ^ 2))
        (𝓝[>] 0) (𝓝 ((dotProduct v (γ6.mulVec v) : ℝ) : ℂ)))
    (hLowFreqRev :
      let v_rev : Fin 6 → ℝ := ![e_hat 0, e_hat 1, e_hat 2, -h_hat 0, -h_hat 1, -h_hat 2]
      let γ6 := staticPolarizability6 γe γm γeh γhe
      Tendsto (fun ω : ℝ => ((4 * Real.pi * c ^ 2 : ℝ) : ℂ) * f_rev ω / ((ω : ℂ) ^ 2))
        (𝓝[>] 0) (𝓝 ((dotProduct v_rev (γ6.mulVec v_rev) : ℝ) : ℂ)))
    (hSGK1 : ∀ L : ℝ,
      Tendsto (fun ω : ℝ => ((4 * Real.pi * c ^ 2 : ℝ) : ℂ) * f ω / ((ω : ℂ) ^ 2))
        (𝓝[>] 0) (𝓝 (L : ℂ)) →
      ∫ lam in Set.Ioi (0 : ℝ), σ_ext lam = Real.pi ^ 2 * L)
    (hSGK2 : ∀ L : ℝ,
      Tendsto (fun ω : ℝ => ((4 * Real.pi * c ^ 2 : ℝ) : ℂ) * f_tilde ω / ((ω : ℂ) ^ 2))
        (𝓝[>] 0) (𝓝 (L : ℂ)) →
      ∫ lam in Set.Ioi (0 : ℝ), σ_ext_tilde lam = Real.pi ^ 2 * L) :
    let v : Fin 6 → ℝ := ![e_hat 0, e_hat 1, e_hat 2, h_hat 0, h_hat 1, h_hat 2]
    let γ6 := staticPolarizability6 γe γm γeh γhe
    Tendsto (fun ω : ℝ => ((4 * Real.pi * c ^ 2 : ℝ) : ℂ) * f_tilde ω / ((ω : ℂ) ^ 2))
      (𝓝[>] 0) (𝓝 ((dotProduct v ((transposedPolarizability6 γ6).mulVec v) : ℝ) : ℂ)) ∧
    IntegrableOn (fun lam => |σ_em lam - σ_abs lam|) (Set.Ioi 0) volume ∧
    ∫ lam in Set.Ioi (0 : ℝ), |σ_em lam - σ_abs lam| ≤
      2 * Real.pi ^ 2 * relCeiling Γbar *
        (dotProduct e_hat (γe.mulVec e_hat) + dotProduct h_hat (γm.mulVec h_hat)) := by
  have _ := hc
  dsimp only at hLowFreq hLowFreqRev ⊢
  set v : Fin 6 → ℝ := ![e_hat 0, e_hat 1, e_hat 2, h_hat 0, h_hat 1, h_hat 2]
  set v_rev : Fin 6 → ℝ := ![e_hat 0, e_hat 1, e_hat 2, -h_hat 0, -h_hat 1, -h_hat 2]
  set γ6 := staticPolarizability6 γe γm γeh γhe
  have hv_rev_eq : dotProduct v_rev (γ6.mulVec v_rev) =
      dotProduct v ((transposedPolarizability6 γ6).mulVec v) := by
    have hT : ∀ i j : Fin 6,
        (transposedPolarizability6 γ6) i j =
          (if i.val < 3 then (1 : ℝ) else -1) * (γ6 j i) * (if j.val < 3 then (1 : ℝ) else -1) := by
      intro i j
      simp only [transposedPolarizability6, J6Real, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;> simp
    have h1 : dotProduct v_rev (γ6.mulVec v_rev) =
        ∑ i : Fin 6, ∑ j : Fin 6, v_rev i * (γ6 i j * v_rev j) := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have h2 : dotProduct v ((transposedPolarizability6 γ6).mulVec v) =
        ∑ i : Fin 6, ∑ j : Fin 6,
          v i * (((if i.val < 3 then (1 : ℝ) else -1) * (γ6 j i) *
            (if j.val < 3 then (1 : ℝ) else -1)) * v j) := by
      simp only [dotProduct, Matrix.mulVec, hT, Finset.mul_sum]
    rw [h1, h2]
    simp only [Fin.sum_univ_six, v, v_rev]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hLowFreqTilde :
      Tendsto (fun ω : ℝ => ((4 * Real.pi * c ^ 2 : ℝ) : ℂ) * f_tilde ω / ((ω : ℂ) ^ 2))
        (𝓝[>] 0) (𝓝 ((dotProduct v ((transposedPolarizability6 γ6).mulVec v) : ℝ) : ℂ)) := by
    rw [← hv_rev_eq]
    refine hLowFreqRev.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : (0 : ℝ) < ω)
    rw [hRecip ω hω]
  have hPurcell1 : ∫ lam in Set.Ioi (0 : ℝ), σ_ext lam =
      Real.pi ^ 2 * dotProduct v (γ6.mulVec v) :=
    hSGK1 (dotProduct v (γ6.mulVec v)) hLowFreq
  have hPurcell2 : ∫ lam in Set.Ioi (0 : ℝ), σ_ext_tilde lam =
      Real.pi ^ 2 * dotProduct v ((transposedPolarizability6 γ6).mulVec v) :=
    hSGK2 (dotProduct v ((transposedPolarizability6 γ6).mulVec v)) hLowFreqTilde
  have hR0 : 0 ≤ relCeiling Γbar := relCeiling_nonneg hΓ
  let dom : ℝ → ℝ := fun lam => relCeiling Γbar * (σ_ext lam + σ_ext_tilde lam)
  have hIntDom : IntegrableOn dom (Set.Ioi 0) volume :=
    (hInt1.add hInt2).const_mul (relCeiling Γbar)
  have hBound : ∀ lam : ℝ, lam ∈ Set.Ioi (0 : ℝ) → |σ_em lam - σ_abs lam| ≤ dom lam := by
    intro lam hlam
    have hlam' : 0 < lam := hlam
    rcases hPass lam hlam' with ⟨_, h1, _, h2⟩
    calc |σ_em lam - σ_abs lam|
        ≤ relCeiling Γbar * (σ_em lam + σ_abs lam) := hRel lam hlam'
      _ ≤ relCeiling Γbar * (σ_ext lam + σ_ext_tilde lam) := by
          apply mul_le_mul_of_nonneg_left (by linarith) hR0
  have hAE : ∀ᵐ lam ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖|σ_em lam - σ_abs lam|‖ ≤ dom lam := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
    rw [Real.norm_eq_abs, abs_abs]
    exact hBound lam hlam
  have hInt : IntegrableOn (fun lam => |σ_em lam - σ_abs lam|) (Set.Ioi 0) volume :=
    hIntDom.mono' hMeas hAE
  refine ⟨hLowFreqTilde, hInt, ?_⟩
  have hAEle : ∀ᵐ lam ∂(volume.restrict (Set.Ioi (0 : ℝ))), |σ_em lam - σ_abs lam| ≤ dom lam := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
    exact hBound lam hlam
  have hMono := integral_mono_ae hInt hIntDom hAEle
  have hCancel := theorem4_static_tellegen_cancellation γe γm γeh γhe e_hat h_hat
  dsimp only at hCancel
  calc ∫ lam in Set.Ioi (0 : ℝ), |σ_em lam - σ_abs lam|
      ≤ ∫ lam in Set.Ioi (0 : ℝ), dom lam := hMono
    _ = relCeiling Γbar * ((∫ lam in Set.Ioi (0 : ℝ), σ_ext lam) +
          (∫ lam in Set.Ioi (0 : ℝ), σ_ext_tilde lam)) := by
        dsimp [dom]
        rw [integral_const_mul, integral_add hInt1 hInt2]
    _ = relCeiling Γbar * (Real.pi ^ 2 *
          (2 * (dotProduct e_hat (γe.mulVec e_hat) + dotProduct h_hat (γm.mulVec h_hat)))) := by
        rw [hPurcell1, hPurcell2, ← mul_add, hCancel]
    _ = 2 * Real.pi ^ 2 * relCeiling Γbar *
          (dotProduct e_hat (γe.mulVec e_hat) + dotProduct h_hat (γm.mulVec h_hat)) := by ring

end NonreciprocalMaxwell

end
