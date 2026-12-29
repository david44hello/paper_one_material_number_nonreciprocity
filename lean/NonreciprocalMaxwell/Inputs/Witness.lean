-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NonreciprocalMaxwell.Defs

/-!
# Concrete Non-Vacuous Witnesses

Compiled concrete examples demonstrating that all core definitions (`RealStructure`,
`HasBilinearNRBound`, `IsPassiveMatrix`, `SatisfiesPointwiseGamma`, `HasExactNetGamma`,
`uniaxialGyroEps`, `drudeEps`) are jointly inhabited by non-trivial nonreciprocal physical
objects (with `S ≠ Sᵀ` and `𝒩(ℳ) ≠ 0`).
-/

@[expose] public section

namespace NonreciprocalMaxwell

open scoped BigOperators Matrix

/-- Concrete witness 1: The ideal 2-port gyrator-resistor impedance matrix `Z_g = I₂ + J₂`
has `Re_H(Z_g) = I₂ ≻ 0`, nonzero skew part `J₂ ≠ 0`, and satisfies `HasExactNetGamma Z_g 1`. -/
theorem witness_gyrator_impedance :
    let Zg : Matrix (Fin 2) (Fin 2) ℝ := 1 + (1 : ℝ) • J2
    realSkewPart Zg ≠ 0 ∧ HasExactNetGamma Zg 1 := by
  intro Zg
  have hJ2T : J2ᵀ = -J2 := by
    ext i j
    rw [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [J2]
  have hSym : realSymPart Zg = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp [Zg, realSymPart, Matrix.transpose_add, hJ2T]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hSkew : realSkewPart Zg = J2 := by
    simp [Zg, realSkewPart, Matrix.transpose_add, hJ2T]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J2] <;> norm_num
  refine ⟨?_, ⟨by norm_num, ?_, ?_⟩, ?_⟩
  · rw [hSkew]
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [J2] at h01
  · rw [hSym]
    exact Matrix.PosDef.one
  · intro u v
    rw [hSym, hSkew]
    have hu : 0 ≤ u 0 ^ 2 + u 1 ^ 2 := by positivity
    have hv : 0 ≤ v 0 ^ 2 + v 1 ^ 2 := by positivity
    have hdu : dotProduct u ((1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec u) = u 0 ^ 2 + u 1 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two, pow_two]
    have hdv : dotProduct v ((1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec v) = v 0 ^ 2 + v 1 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two, pow_two]
    have hsk : dotProduct u (J2.mulVec v) = u 0 * v 1 - u 1 * v 0 := by
      simp [dotProduct, Matrix.mulVec, J2, Fin.sum_univ_two]
      ring
    rw [hdu, hdv, hsk, one_mul, ← Real.sqrt_mul hu]
    have hcs : (u 0 * v 1 - u 1 * v 0) ^ 2 ≤ (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
      nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1)]
    have hsq := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq_eq_abs] at hsq
  · refine ⟨![1, 0], ![0, 1], ?_, ?_, ?_⟩
    · rw [hSym]
      simp [dotProduct, Fin.sum_univ_two]
    · rw [hSym]
      simp [dotProduct, Fin.sum_univ_two]
    · rw [hSym, hSkew]
      simp [dotProduct, Matrix.mulVec, J2, Fin.sum_univ_two]

/-- Concrete witness 2: The ideal 2-port absorptive isolator matrix `S = [[0, 0], [1/√2, 0]]`
on `EuclideanSpace ℂ (Fin 2)` with `euclideanRealStructure 2` is nonreciprocal (`S ≠ Sᵀ`)
and satisfies `HasBilinearNRBound` with `Γ = 1`. -/
theorem witness_ideal_isolator_operator :
    let Smat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; ((1 / Real.sqrt 2 : ℝ) : ℂ), 0]
    let S := matrixToCLM Smat
    let J := euclideanRealStructure 2
    S ≠ opTranspose J S ∧ HasBilinearNRBound J S 1 := by
  intro Smat S J
  have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv2 : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, hsqrt2]
  have hSapply : ∀ x : EuclideanSpace ℂ (Fin 2),
      (S x).ofLp 0 = 0 ∧ (S x).ofLp 1 = ((1 / Real.sqrt 2 : ℝ) : ℂ) * x.ofLp 0 := by
    intro x
    constructor <;> simp [S, Smat, matrixToCLM, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hSnormSq : ∀ x : EuclideanSpace ℂ (Fin 2),
      ‖S x‖ ^ 2 = (1 / 2 : ℝ) * ‖x.ofLp 0‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, (hSapply x).1, (hSapply x).2]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2)]
    rw [mul_pow, hinv2]
  have hnormSq : ∀ x : EuclideanSpace ℂ (Fin 2),
      ‖x‖ ^ 2 = ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hbil : ∀ a b : EuclideanSpace ℂ (Fin 2),
      bilForm J a (S b) = ((1 / Real.sqrt 2 : ℝ) : ℂ) * a.ofLp 1 * b.ofLp 0 := by
    intro a b
    unfold bilForm
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [J, euclideanRealStructure, dotProduct, Fin.sum_univ_two, Pi.star_apply, star_star,
      (hSapply b).1, (hSapply b).2]
    ring
  refine ⟨?_, ⟨by norm_num, ?_, ?_⟩⟩
  · intro hEq
    let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have h1 := congrArg (fun T => bilForm J e1 (T e0)) hEq
    rw [bilForm_opTranspose, hbil, hbil] at h1
    simp [e0, e1] at h1
  · intro x
    have hle : ‖S x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hSnormSq, hnormSq]
      nlinarith [sq_nonneg ‖x.ofLp 0‖, sq_nonneg ‖x.ofLp 1‖]
    nlinarith [norm_nonneg (S x), norm_nonneg x]
  · intro a b
    have hdiff : bilForm J a ((S - opTranspose J S) b) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (a.ofLp 1 * b.ofLp 0 - b.ofLp 1 * a.ofLp 0) := by
      change inner ℂ (J.conj a) (S b - opTranspose J S b) = _
      rw [inner_sub_right]
      change bilForm J a (S b) - bilForm J a (opTranspose J S b) = _
      rw [bilForm_opTranspose, hbil, hbil]
      ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2), one_mul]
    have ha_def : ‖a‖ ^ 2 - ‖S a‖ ^ 2 = (1 / 2 : ℝ) * ‖a.ofLp 0‖ ^ 2 + ‖a.ofLp 1‖ ^ 2 := by
      rw [hnormSq, hSnormSq]; ring
    have hb_def : ‖b‖ ^ 2 - ‖S b‖ ^ 2 = (1 / 2 : ℝ) * ‖b.ofLp 0‖ ^ 2 + ‖b.ofLp 1‖ ^ 2 := by
      rw [hnormSq, hSnormSq]; ring
    rw [ha_def, hb_def]
    have ha0 : 0 ≤ (1 / 2 : ℝ) * ‖a.ofLp 0‖ ^ 2 + ‖a.ofLp 1‖ ^ 2 := by positivity
    have hb0 : 0 ≤ (1 / 2 : ℝ) * ‖b.ofLp 0‖ ^ 2 + ‖b.ofLp 1‖ ^ 2 := by positivity
    rw [← Real.sqrt_mul ha0]
    have htri : ‖a.ofLp 1 * b.ofLp 0 - b.ofLp 1 * a.ofLp 0‖ ≤
        ‖a.ofLp 1‖ * ‖b.ofLp 0‖ + ‖b.ofLp 1‖ * ‖a.ofLp 0‖ := by
      calc ‖a.ofLp 1 * b.ofLp 0 - b.ofLp 1 * a.ofLp 0‖
          ≤ ‖a.ofLp 1 * b.ofLp 0‖ + ‖b.ofLp 1 * a.ofLp 0‖ := norm_sub_le _ _
        _ = ‖a.ofLp 1‖ * ‖b.ofLp 0‖ + ‖b.ofLp 1‖ * ‖a.ofLp 0‖ := by rw [norm_mul, norm_mul]
    have hsq : ((1 / Real.sqrt 2) * (‖a.ofLp 1‖ * ‖b.ofLp 0‖ + ‖b.ofLp 1‖ * ‖a.ofLp 0‖)) ^ 2 ≤
        ((1 / 2 : ℝ) * ‖a.ofLp 0‖ ^ 2 + ‖a.ofLp 1‖ ^ 2) *
          ((1 / 2 : ℝ) * ‖b.ofLp 0‖ ^ 2 + ‖b.ofLp 1‖ ^ 2) := by
      rw [mul_pow, hinv2]
      nlinarith [sq_nonneg (‖a.ofLp 1‖ * ‖b.ofLp 1‖ - (1 / 2 : ℝ) * ‖a.ofLp 0‖ * ‖b.ofLp 0‖),
        sq_nonneg (‖a.ofLp 1‖ * ‖b.ofLp 0‖ - ‖b.ofLp 1‖ * ‖a.ofLp 0‖)]
    have hle1 : (1 / Real.sqrt 2) * ‖a.ofLp 1 * b.ofLp 0 - b.ofLp 1 * a.ofLp 0‖ ≤
        (1 / Real.sqrt 2) * (‖a.ofLp 1‖ * ‖b.ofLp 0‖ + ‖b.ofLp 1‖ * ‖a.ofLp 0‖) :=
      mul_le_mul_of_nonneg_left htri (by positivity)
    have hle2 : (1 / Real.sqrt 2) * (‖a.ofLp 1‖ * ‖b.ofLp 0‖ + ‖b.ofLp 1‖ * ‖a.ofLp 0‖) ≤
        Real.sqrt (((1 / 2 : ℝ) * ‖a.ofLp 0‖ ^ 2 + ‖a.ofLp 1‖ ^ 2) *
          ((1 / 2 : ℝ) * ‖b.ofLp 0‖ ^ 2 + ‖b.ofLp 1‖ ^ 2)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / Real.sqrt 2) *
        (‖a.ofLp 1‖ * ‖b.ofLp 0‖ + ‖b.ofLp 1‖ * ‖a.ofLp 0‖))]
      exact Real.sqrt_le_sqrt hsq
    exact le_trans hle1 hle2

/-- Concrete witness 3: A magnetized Drude semiconductor (`ε₀ = 1, ε_∞ = 12, ω_p = 1, γ = 1,
ω = 1, ω_c = 1`) has strictly positive circular imaginary parts and nonzero `nonrecTensor`. -/
theorem witness_drude_medium_nonreciprocal :
    let εp := drudeEps 1 12 1 1 1 1 1
    let εm := drudeEps 1 12 1 1 1 1 (-1)
    let εpar := drudeEps 1 12 1 1 1 1 0
    let M := electricMedium (uniaxialGyroEps εp εm εpar) (1 : Matrix (Fin 3) (Fin 3) ℂ)
    0 < εp.im ∧ 0 < εm.im ∧ 0 < εpar.im ∧ nonrecTensor M ≠ 0 := by
  intro εp εm εpar M
  have hp : εp.im = 1 / 5 := by
    simp [εp, drudeEps, Complex.normSq_apply]
    norm_num
  have hm : εm.im = 1 := by
    simp [εm, drudeEps]
  have hpar : εpar.im = 1 / 2 := by
    simp [εpar, drudeEps, Complex.normSq_apply]
    norm_num
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  intro h0
  have h01 := congrFun (congrFun h0 0) 1
  simp only [M, nonrecTensor, J6, electricMedium, uniaxialGyroEps, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_six] at h01
  norm_num [εp, εm, drudeEps] at h01
  have hre := congrArg Complex.re h01
  simp [Complex.normSq_apply] at hre
  norm_num at hre

end NonreciprocalMaxwell

end
