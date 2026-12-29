-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NonreciprocalMaxwell.Defs

/-!
# Theorem 2 (`thm:kirchhoff`): Universal 3D Kirchhoff-Violation Ceiling,
Hyperbolic-Distance Law, Relative-Contrast Law, and Subwavelength Dichotomy
-/

@[expose] public section

namespace NonreciprocalMaxwell

open scoped BigOperators Matrix

/-! ### Auxiliary Hyperbolic Lemmas -/

private lemma arsinh_arg_pos (x : ℝ) : 0 < x + Real.sqrt (1 + x ^ 2) := by
  have h1 : x ^ 2 < 1 + x ^ 2 := by linarith
  have h2 : |x| < Real.sqrt (1 + x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg x) h1
  linarith [neg_le_abs x]

private lemma sinh_arsinh (x : ℝ) : Real.sinh (arsinh x) = x := by
  have hpos : 0 < x + Real.sqrt (1 + x ^ 2) := arsinh_arg_pos x
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hinv : (x + Real.sqrt (1 + x ^ 2))⁻¹ = Real.sqrt (1 + x ^ 2) - x := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith [hsq]
  rw [arsinh, Real.sinh_eq, Real.exp_neg, Real.exp_log hpos, hinv]
  ring

private lemma arsinh_pos {x : ℝ} (hx : 0 < x) : 0 < arsinh x := by
  rw [arsinh]
  apply Real.log_pos
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + x ^ 2) := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + x ^ 2 by nlinarith)
    rwa [Real.sqrt_one] at h
  linarith

private lemma arsech_arg_pos {u : ℝ} (hu0 : 0 < u) :
    0 < (1 + Real.sqrt (1 - u ^ 2)) / u :=
  div_pos (by linarith [Real.sqrt_nonneg (1 - u ^ 2)]) hu0

private lemma arsech_nonneg {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : 0 ≤ arsech u := by
  rw [arsech]
  apply Real.log_nonneg
  rw [one_le_div hu0]
  linarith [Real.sqrt_nonneg (1 - u ^ 2)]

private lemma sinh_arsech {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    Real.sinh (arsech u) = Real.sqrt (1 - u ^ 2) / u := by
  have hpos : 0 < (1 + Real.sqrt (1 - u ^ 2)) / u := arsech_arg_pos hu0
  have hsq : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by nlinarith)
  have hinv : ((1 + Real.sqrt (1 - u ^ 2)) / u)⁻¹ = (1 - Real.sqrt (1 - u ^ 2)) / u := by
    apply inv_eq_of_mul_eq_one_right
    field_simp [hu0.ne']
    nlinarith [hsq]
  rw [arsech, Real.sinh_eq, Real.exp_neg, Real.exp_log hpos, hinv]
  ring

private lemma cosh_arsech {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    Real.cosh (arsech u) = 1 / u := by
  have hpos : 0 < (1 + Real.sqrt (1 - u ^ 2)) / u := arsech_arg_pos hu0
  have hsq : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by nlinarith)
  have hinv : ((1 + Real.sqrt (1 - u ^ 2)) / u)⁻¹ = (1 - Real.sqrt (1 - u ^ 2)) / u := by
    apply inv_eq_of_mul_eq_one_right
    field_simp [hu0.ne']
    nlinarith [hsq]
  rw [arsech, Real.cosh_eq, Real.exp_neg, Real.exp_log hpos, hinv]
  ring

private lemma sech_arsech {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    sech (arsech u) = u := by
  rw [sech, cosh_arsech hu0 hu1, one_div, inv_inv]

private lemma sinh_lt_of_lt {x y : ℝ} (h : x < y) : Real.sinh x < Real.sinh y := by
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr h
  have h2 : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma le_of_sinh_le {x y : ℝ} (h : Real.sinh x ≤ Real.sinh y) : x ≤ y := by
  by_contra hlt
  push Not at hlt
  linarith [sinh_lt_of_lt hlt]

private lemma eq_of_sinh_eq {x y : ℝ} (h : Real.sinh x = Real.sinh y) : x = y :=
  le_antisymm (le_of_sinh_le h.le) (le_of_sinh_le h.ge)

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma abs_sinh (x : ℝ) : |Real.sinh x| = Real.sinh |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (sinh_nonneg_of_nonneg hx)]
  · have hnx : 0 ≤ -x := by linarith
    have hsn : 0 ≤ Real.sinh (-x) := sinh_nonneg_of_nonneg hnx
    have hsx : Real.sinh x ≤ 0 := by
      have hneg := Real.sinh_neg x
      linarith
    rw [abs_of_nonpos hx, abs_of_nonpos hsx, Real.sinh_neg]

private lemma one_le_cosh (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have hnonneg : 0 ≤ (Real.exp x - 1) ^ 2 / Real.exp x :=
    div_nonneg (sq_nonneg _) hexp.le
  have hEq : Real.exp x + (Real.exp x)⁻¹ - 2 = (Real.exp x - 1) ^ 2 / Real.exp x := by
    field_simp [hexp.ne']
    ring
  linarith

private lemma sinh_arsech_sub {α e : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (he0 : 0 < e) (he1 : e ≤ 1) :
    Real.sinh (arsech (Real.sqrt α) - arsech (Real.sqrt e)) =
      (Real.sqrt (1 - α) - Real.sqrt (1 - e)) / Real.sqrt (α * e) := by
  have hsα0 : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hsα1 : Real.sqrt α ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hα1
  have hse0 : 0 < Real.sqrt e := Real.sqrt_pos.mpr he0
  have hse1 : Real.sqrt e ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt he1
  rw [Real.sinh_sub, sinh_arsech hsα0 hsα1, cosh_arsech hse0 hse1,
    cosh_arsech hsα0 hsα1, sinh_arsech hse0 hse1,
    Real.sq_sqrt hα0.le, Real.sq_sqrt he0.le, Real.sqrt_mul hα0.le]
  ring

/-! ### Auxiliary Algebraic Lemmas for `pStar` and `deltaMax` -/

private lemma pStar_quad (Γ : ℝ) :
    Γ ^ 2 * pStar Γ ^ 2 + (Γ ^ 2 + 3) * pStar Γ = 1 := by
  set R := Real.sqrt ((Γ ^ 2 + 1) * (Γ ^ 2 + 9))
  have hR_sq : R ^ 2 = (Γ ^ 2 + 1) * (Γ ^ 2 + 9) := Real.sq_sqrt (by positivity)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hden_pos : 0 < R + Γ ^ 2 + 3 := by nlinarith
  have hp : pStar Γ = 2 / (R + Γ ^ 2 + 3) := rfl
  rw [hp]
  field_simp [hden_pos.ne']
  nlinarith [hR_sq]

private lemma pStar_bounds {Γ : ℝ} :
    0 < pStar Γ ∧ pStar Γ ≤ 1 / 3 := by
  set R := Real.sqrt ((Γ ^ 2 + 1) * (Γ ^ 2 + 9))
  have hR_ge3 : 3 ≤ R := by
    have h9 : (9 : ℝ) ≤ (Γ ^ 2 + 1) * (Γ ^ 2 + 9) := by nlinarith [sq_nonneg Γ]
    have hsq3 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← hsq3]
    exact Real.sqrt_le_sqrt h9
  have hden_ge6 : 6 ≤ R + Γ ^ 2 + 3 := by nlinarith [sq_nonneg Γ]
  have hden_pos : 0 < R + Γ ^ 2 + 3 := by linarith
  refine ⟨div_pos (by norm_num) hden_pos, ?_⟩
  rw [pStar, div_le_iff₀ hden_pos]
  linarith

private lemma pStar_lt_third {Γ : ℝ} (hΓ : 0 < Γ) : pStar Γ < 1 / 3 := by
  have hq := pStar_quad Γ
  have hp0 := pStar_bounds (Γ := Γ) |>.1
  have hΓ2 : 0 < Γ ^ 2 := sq_pos_of_pos hΓ
  nlinarith

private lemma deltaMax_sq (Γ : ℝ) :
    deltaMax Γ ^ 2 = (1 - 3 * pStar Γ) * (1 + pStar Γ) := by
  have hp0 : 0 < pStar Γ := pStar_bounds.1
  have hq : Γ ^ 2 * pStar Γ * (1 + pStar Γ) = 1 - 3 * pStar Γ := by
    linarith [pStar_quad Γ]
  rw [deltaMax]
  calc (Γ * (1 + pStar Γ) * Real.sqrt (pStar Γ)) ^ 2
      = Γ ^ 2 * (1 + pStar Γ) ^ 2 * Real.sqrt (pStar Γ) ^ 2 := by ring
    _ = Γ ^ 2 * (1 + pStar Γ) ^ 2 * pStar Γ := by rw [Real.sq_sqrt hp0.le]
    _ = (Γ ^ 2 * pStar Γ * (1 + pStar Γ)) * (1 + pStar Γ) := by ring
    _ = (1 - 3 * pStar Γ) * (1 + pStar Γ) := by rw [hq]

private lemma pStar_and_deltaMax_bounds {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    0 < pStar Γ ∧ pStar Γ ≤ 1 / 3 ∧ 0 ≤ deltaMax Γ ∧ deltaMax Γ < 1 := by
  obtain ⟨hp0, hp1⟩ := pStar_bounds (Γ := Γ)
  have hdm0 : 0 ≤ deltaMax Γ := by
    rw [deltaMax]
    positivity
  have hdm_sq : deltaMax Γ ^ 2 < 1 := by
    rw [deltaMax_sq]
    nlinarith
  have hdm1 : deltaMax Γ < 1 := by nlinarith
  exact ⟨hp0, hp1, hdm0, hdm1⟩

private lemma sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  nlinarith

private lemma abs_le_of_sq_le_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : |a| ≤ b := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hb]
  exact Real.sqrt_le_sqrt h

private lemma eq_of_sq_eq_sq {a b : ℝ} (h : a ^ 2 = b ^ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) : a = b := by
  rw [← Real.sqrt_sq ha, ← Real.sqrt_sq hb, h]

private lemma extremizer_xy {Γ : ℝ} (hΓ : 0 < Γ) :
    let p := pStar Γ
    let x := (Real.sqrt (1 + p) + Real.sqrt (1 - 3 * p)) / 2
    let y := (Real.sqrt (1 + p) - Real.sqrt (1 - 3 * p)) / 2
    0 < y ∧ y < x ∧ x < 1 ∧
    x ^ 2 + x * y + y ^ 2 = 1 ∧
    x * y = p ∧
    x ^ 2 - y ^ 2 = deltaMax Γ ∧
    x - y = Γ * Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2)) := by
  dsimp only
  set p := pStar Γ
  set x := (Real.sqrt (1 + p) + Real.sqrt (1 - 3 * p)) / 2
  set y := (Real.sqrt (1 + p) - Real.sqrt (1 - 3 * p)) / 2
  have hp0 : 0 < p := pStar_bounds.1
  have hp1 : p < 1 / 3 := pStar_lt_third hΓ
  have h1p_pos : 0 < 1 + p := by linarith
  have h13p_pos : 0 < 1 - 3 * p := by linarith
  have hs1p_sq : Real.sqrt (1 + p) ^ 2 = 1 + p := Real.sq_sqrt h1p_pos.le
  have hs13p_sq : Real.sqrt (1 - 3 * p) ^ 2 = 1 - 3 * p := Real.sq_sqrt h13p_pos.le
  have hs13p_pos : 0 < Real.sqrt (1 - 3 * p) := Real.sqrt_pos.mpr h13p_pos
  have hlt : Real.sqrt (1 - 3 * p) < Real.sqrt (1 + p) :=
    Real.sqrt_lt_sqrt h13p_pos.le (by linarith)
  have hy0 : 0 < y := by dsimp only [y]; linarith
  have hyx : y < x := by dsimp only [x, y]; linarith
  have hxy_p : x * y = p := by
    dsimp only [x, y]
    nlinarith [hs1p_sq, hs13p_sq]
  have hxy_ell : x ^ 2 + x * y + y ^ 2 = 1 := by
    dsimp only [x, y]
    nlinarith [hs1p_sq, hs13p_sq]
  have hx1 : x < 1 := by nlinarith
  have hdm0 : 0 ≤ deltaMax Γ := (pStar_and_deltaMax_bounds hΓ.le).2.2.1
  have hxy_dm : x ^ 2 - y ^ 2 = deltaMax Γ := by
    have hxy_nn : 0 ≤ x ^ 2 - y ^ 2 := by nlinarith
    have hsq : (x ^ 2 - y ^ 2) ^ 2 = deltaMax Γ ^ 2 := by
      rw [deltaMax_sq]
      have h1 : x ^ 2 - y ^ 2 = Real.sqrt (1 + p) * Real.sqrt (1 - 3 * p) := by
        dsimp only [x, y]; ring
      rw [h1, mul_pow, hs1p_sq, hs13p_sq]
      ring
    exact eq_of_sq_eq_sq hsq hxy_nn hdm0
  have hprod : (1 - x ^ 2) * (1 - y ^ 2) = p * (1 + p) := by
    nlinarith [hxy_ell, hxy_p]
  have hsub : x - y = Γ * Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2)) := by
    rw [hprod]
    have hq : Γ ^ 2 * (p * (1 + p)) = 1 - 3 * p := by
      have := pStar_quad Γ
      dsimp only [p]
      nlinarith
    have hsub_eq : x - y = Real.sqrt (1 - 3 * p) := by dsimp only [x, y]; ring
    rw [hsub_eq, ← hq, Real.sqrt_mul (sq_nonneg Γ), Real.sqrt_sq hΓ.le]
  exact ⟨hy0, hyx, hx1, hxy_ell, hxy_p, hxy_dm, hsub⟩

/-! ## Theorem 2(1): Exact Hyperbolic-Distance Law -/

private lemma hyp_one_sided
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : RealStructure H) (S : H →L[ℂ] H) (Γ : ℝ)
    (hA : HasBilinearNRBound J S Γ)
    (ξ : H) (hξ : ‖ξ‖ = 1) :
    Real.sqrt (1 - emissivity J S ξ) - Real.sqrt (1 - absorptivity S ξ) ≤
      Γ * Real.sqrt (absorptivity S ξ * emissivity J S ξ) := by
  set w : H := ContinuousLinearMap.adjoint S (J.conj ξ)
  have hα_nonneg : 0 ≤ absorptivity S ξ := by
    rw [absorptivity]
    have h1 : ‖S ξ‖ ≤ 1 := by simpa [hξ] using hA.2.1 ξ
    nlinarith [norm_nonneg (S ξ)]
  have hsqrt_e : Real.sqrt (1 - emissivity J S ξ) = ‖w‖ := by
    rw [emissivity, sub_sub_cancel, Real.sqrt_sq (norm_nonneg w)]
  have hsqrt_α : Real.sqrt (1 - absorptivity S ξ) = ‖S ξ‖ := by
    rw [absorptivity, sub_sub_cancel, Real.sqrt_sq (norm_nonneg (S ξ))]
  rw [hsqrt_e, hsqrt_α]
  by_cases hw : ‖w‖ = 0
  · rw [hw, zero_sub]
    have h1 : -‖S ξ‖ ≤ 0 := by linarith [norm_nonneg (S ξ)]
    have h2 : 0 ≤ Γ * Real.sqrt (absorptivity S ξ * emissivity J S ξ) :=
      mul_nonneg hA.1 (Real.sqrt_nonneg _)
    linarith
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    set η : H := ((‖w‖⁻¹ : ℝ) : ℂ) • w
    have hη : ‖η‖ = 1 := by
      dsimp only [η]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
        inv_mul_cancel₀ hw_pos.ne']
    have h_inner_ge : ‖w‖ ≤ ‖inner ℂ (J.conj ξ) (S η)‖ := by
      have hadj : inner ℂ (J.conj ξ) (S η) = ((‖w‖⁻¹ : ℝ) : ℂ) * inner ℂ w w := by
        rw [← ContinuousLinearMap.adjoint_inner_left]
        change inner ℂ w (((‖w‖⁻¹ : ℝ) : ℂ) • w) = _
        rw [inner_smul_right]
      have hww : ‖w‖ ^ 2 ≤ ‖inner ℂ w w‖ := by
        have h1 : ‖w‖ ^ 2 = RCLike.re (inner ℂ w w) :=
          InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) w
        rw [RCLike.re_eq_complex_re] at h1
        have h2 : (inner ℂ w w).re ≤ ‖inner ℂ w w‖ :=
          le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
        linarith
      rw [hadj, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos)]
      calc ‖w‖ = ‖w‖⁻¹ * ‖w‖ ^ 2 := by field_simp [hw_pos.ne']
        _ ≤ ‖w‖⁻¹ * ‖inner ℂ w w‖ := mul_le_mul_of_nonneg_left hww (inv_nonneg.mpr hw_pos.le)
    have hw_le_Sη : ‖w‖ ≤ ‖S η‖ := by
      calc ‖w‖ ≤ ‖inner ℂ (J.conj ξ) (S η)‖ := h_inner_ge
        _ ≤ ‖J.conj ξ‖ * ‖S η‖ := norm_inner_le_norm _ _
        _ = ‖ξ‖ * ‖S η‖ := by rw [J.norm_conj]
        _ = ‖S η‖ := by rw [hξ, one_mul]
    have hterm2 : ‖bilForm J ξ (opTranspose J S η)‖ ≤ ‖S ξ‖ := by
      rw [bilForm_opTranspose, bilForm]
      calc ‖inner ℂ (J.conj η) (S ξ)‖ ≤ ‖J.conj η‖ * ‖S ξ‖ := norm_inner_le_norm _ _
        _ = ‖η‖ * ‖S ξ‖ := by rw [J.norm_conj]
        _ = ‖S ξ‖ := by rw [hη, one_mul]
    have hbil_eq :
        bilForm J ξ ((S - opTranspose J S) η) =
          inner ℂ (J.conj ξ) (S η) - bilForm J ξ (opTranspose J S η) := by
      have hsub : (S - opTranspose J S) η = S η - opTranspose J S η := by simp
      rw [bilForm, hsub, inner_sub_right, bilForm]
    have hbil_ge : ‖w‖ - ‖S ξ‖ ≤ ‖bilForm J ξ ((S - opTranspose J S) η)‖ := by
      rw [hbil_eq]
      calc ‖w‖ - ‖S ξ‖
          ≤ ‖inner ℂ (J.conj ξ) (S η)‖ - ‖bilForm J ξ (opTranspose J S η)‖ := by linarith
        _ ≤ ‖inner ℂ (J.conj ξ) (S η) - bilForm J ξ (opTranspose J S η)‖ :=
            norm_sub_norm_le _ _
    have hη_abs : ‖η‖ ^ 2 - ‖S η‖ ^ 2 ≤ emissivity J S ξ := by
      rw [hη, one_pow, emissivity]
      nlinarith [norm_nonneg w]
    have hnr := hA.2.2 ξ η
    rw [hξ, one_pow] at hnr
    calc ‖w‖ - ‖S ξ‖
        ≤ ‖bilForm J ξ ((S - opTranspose J S) η)‖ := hbil_ge
      _ ≤ Γ * Real.sqrt (1 - ‖S ξ‖ ^ 2) * Real.sqrt (‖η‖ ^ 2 - ‖S η‖ ^ 2) := hnr
      _ ≤ Γ * Real.sqrt (absorptivity S ξ) * Real.sqrt (emissivity J S ξ) := by
          rw [absorptivity]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hη_abs)
            (mul_nonneg hA.1 (Real.sqrt_nonneg _))
      _ = Γ * (Real.sqrt (absorptivity S ξ) * Real.sqrt (emissivity J S ξ)) := by ring
      _ = Γ * Real.sqrt (absorptivity S ξ * emissivity J S ξ) := by
          rw [← Real.sqrt_mul hα_nonneg]

/-- Theorem 2(1) (Eq. (15)): Exact hyperbolic-distance law for any unit channel state `ξ`
in any complex Hilbert space `H` with `HasBilinearNRBound J S Γ` and dual bound for `Sᵀ`. -/
theorem theorem2_hyperbolic_law
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : RealStructure H) (S : H →L[ℂ] H) (Γ : ℝ)
    (hA : HasBilinearNRBound J S Γ)
    (hE : HasBilinearNRBound J (opTranspose J S) Γ)
    (ξ : H) (hξ : ‖ξ‖ = 1) :
    let α := absorptivity S ξ
    let e := emissivity J S ξ
    0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ e ∧ e ≤ 1 ∧
    |Real.sqrt (1 - α) - Real.sqrt (1 - e)| ≤ Γ * Real.sqrt (α * e) ∧
    (α = 0 ∨ e = 0 → α = 0 ∧ e = 0) ∧
    (0 < α → 0 < e → |arsech (Real.sqrt α) - arsech (Real.sqrt e)| ≤ arsinh Γ) := by
  dsimp only
  set α := absorptivity S ξ
  set e := emissivity J S ξ
  have hα0 : 0 ≤ α := by
    dsimp only [α, absorptivity]
    have h1 : ‖S ξ‖ ≤ 1 := by simpa [hξ] using hA.2.1 ξ
    nlinarith [norm_nonneg (S ξ)]
  have hα1 : α ≤ 1 := by
    dsimp only [α, absorptivity]
    nlinarith [norm_nonneg (S ξ)]
  have he0 : 0 ≤ e := by
    dsimp only [e]
    rw [emissivity_eq_absorptivity_transpose, absorptivity]
    have h1 : ‖opTranspose J S ξ‖ ≤ 1 := by simpa [hξ] using hE.2.1 ξ
    nlinarith [norm_nonneg (opTranspose J S ξ)]
  have he1 : e ≤ 1 := by
    dsimp only [e, emissivity]
    nlinarith [norm_nonneg (ContinuousLinearMap.adjoint S (J.conj ξ))]
  have hside1 : Real.sqrt (1 - e) - Real.sqrt (1 - α) ≤ Γ * Real.sqrt (α * e) :=
    hyp_one_sided J S Γ hA ξ hξ
  have hside2 : Real.sqrt (1 - α) - Real.sqrt (1 - e) ≤ Γ * Real.sqrt (α * e) := by
    have h := hyp_one_sided J (opTranspose J S) Γ hE ξ hξ
    rw [emissivity_eq_absorptivity_transpose, opTranspose_opTranspose,
      ← emissivity_eq_absorptivity_transpose] at h
    rw [mul_comm (emissivity J S ξ) (absorptivity S ξ)] at h
    exact h
  have hhyp : |Real.sqrt (1 - α) - Real.sqrt (1 - e)| ≤ Γ * Real.sqrt (α * e) :=
    abs_le.mpr ⟨by linarith, hside2⟩
  have hzero : α = 0 ∨ e = 0 → α = 0 ∧ e = 0 := by
    intro h0
    have hprod : α * e = 0 := by
      rcases h0 with h | h <;> simp [h]
    have habs0 : |Real.sqrt (1 - α) - Real.sqrt (1 - e)| ≤ 0 := by
      simpa [hprod] using hhyp
    have hsq_eq : Real.sqrt (1 - α) = Real.sqrt (1 - e) := by
      have := abs_nonpos_iff.mp habs0
      linarith
    have h1eq : 1 - α = 1 - e := by
      have := congrArg (fun t => t ^ 2) hsq_eq
      rwa [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)] at this
    rcases h0 with h | h <;> constructor <;> linarith
  have hdist : 0 < α → 0 < e → |arsech (Real.sqrt α) - arsech (Real.sqrt e)| ≤ arsinh Γ := by
    intro hαp hep
    have hsαe : 0 < Real.sqrt (α * e) := Real.sqrt_pos.mpr (mul_pos hαp hep)
    apply le_of_sinh_le
    rw [← abs_sinh, sinh_arsinh, sinh_arsech_sub hαp hα1 hep he1,
      abs_div, abs_of_pos hsαe, div_le_iff₀ hsαe]
    exact hhyp
  exact ⟨hα0, hα1, he0, he1, hhyp, hzero, hdist⟩

/-! ## Theorem 2(2): Sharp Universal Kirchhoff-Violation Ceiling `Δ_max(Γ)` -/

/-- Scalar algebraic ceiling: any `α, e ∈ [0, 1]` satisfying the hyperbolic-distance law
with constant `Γ ≥ 0` obey `|e - α| ≤ deltaMax Γ < 1`. -/
theorem scalar_kirchhoff_ceiling (α e Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hhyp : |Real.sqrt (1 - α) - Real.sqrt (1 - e)| ≤ Γ * Real.sqrt (α * e)) :
    |e - α| ≤ deltaMax Γ := by
  by_cases hΓ0 : Γ = 0
  · subst hΓ0
    have habs0 : |Real.sqrt (1 - α) - Real.sqrt (1 - e)| ≤ 0 := by simpa using hhyp
    have hsq_eq : Real.sqrt (1 - α) = Real.sqrt (1 - e) := by
      have := abs_nonpos_iff.mp habs0
      linarith
    have h1eq : 1 - α = 1 - e := by
      have := congrArg (fun t => t ^ 2) hsq_eq
      rwa [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)] at this
    have : e - α = 0 := by linarith
    rw [this, abs_zero, deltaMax]
    simp
  · have hΓ_pos : 0 < Γ := lt_of_le_of_ne hΓ (Ne.symm hΓ0)
    set x := Real.sqrt (1 - e)
    set y := Real.sqrt (1 - α)
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    have hx2 : x ^ 2 = 1 - e := Real.sq_sqrt (by linarith)
    have hy2 : y ^ 2 = 1 - α := Real.sq_sqrt (by linarith)
    have hx1 : x ≤ 1 := by nlinarith
    have hy1 : y ≤ 1 := by nlinarith
    set d := |x - y|
    set q := x * y
    have hq0 : 0 ≤ q := mul_nonneg hx0 hy0
    have hq1 : q ≤ 1 := by nlinarith
    have hd2_eq : d ^ 2 = (x - y) ^ 2 := sq_abs (x - y)
    have hhyp_sq : d ^ 2 ≤ Γ ^ 2 * ((1 - q) ^ 2 - d ^ 2) := by
      have h1 : d ≤ Γ * Real.sqrt (α * e) := by
        simpa only [d, x, y, abs_sub_comm] using hhyp
      have h2 : d ^ 2 ≤ (Γ * Real.sqrt (α * e)) ^ 2 :=
        sq_le_sq_of_nonneg (abs_nonneg (x - y)) h1
      have h3 : (Γ * Real.sqrt (α * e)) ^ 2 = Γ ^ 2 * (α * e) := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hα0 he0)]
      have h4 : α * e = (1 - q) ^ 2 - d ^ 2 := by
        rw [hd2_eq]
        have hα_eq : α = 1 - y ^ 2 := by linarith [hy2]
        have he_eq : e = 1 - x ^ 2 := by linarith [hx2]
        rw [hα_eq, he_eq]
        dsimp only [q]
        ring
      rw [h3, h4] at h2
      exact h2
    set p := pStar Γ
    have hp0 : 0 < p := pStar_bounds.1
    have hp1 : p < 1 / 3 := pStar_lt_third hΓ_pos
    have h1p_ne : 1 - p ≠ 0 := by linarith
    have hΓ2_p : Γ ^ 2 * p * (1 + p) = 1 - 3 * p := by
      have := pStar_quad Γ
      dsimp only [p]
      linarith
    have hc_eq : Γ ^ 2 / (1 + Γ ^ 2) = (1 - 3 * p) / (1 - p) ^ 2 := by
      have hden1 : 0 < 1 + Γ ^ 2 := by positivity
      have hden2 : 0 < (1 - p) ^ 2 := sq_pos_of_ne_zero h1p_ne
      rw [div_eq_div_iff hden1.ne' hden2.ne']
      nlinarith [hΓ2_p]
    set c := (1 - 3 * p) / (1 - p) ^ 2
    set D := c * (1 - q) ^ 2
    have hd2_le_D : d ^ 2 ≤ D := by
      have h1G : 0 < 1 + Γ ^ 2 := by positivity
      have hstep : (1 + Γ ^ 2) * d ^ 2 ≤ Γ ^ 2 * (1 - q) ^ 2 := by nlinarith
      have hdiv : d ^ 2 ≤ (Γ ^ 2 / (1 + Γ ^ 2)) * (1 - q) ^ 2 := by
        rw [mul_comm (1 + Γ ^ 2)] at hstep
        rw [div_mul_eq_mul_div, le_div_iff₀ h1G]
        linarith
      rwa [hc_eq] at hdiv
    have hdiff_id :
        (1 - 3 * p) * (1 + p) - D * (D + 4 * q) =
          (1 - 3 * p) * (q - p) ^ 2 *
            ((1 - p) ^ 2 * (1 + p) + (1 - q) * (1 - 2 * p ^ 2 + q + 3 * p * (1 - q))) /
            (1 - p) ^ 4 := by
      dsimp only [D, c]
      field_simp [h1p_ne]
      ring
    have hquad_nonneg :
        0 ≤ (1 - p) ^ 2 * (1 + p) + (1 - q) * (1 - 2 * p ^ 2 + q + 3 * p * (1 - q)) := by
      have h1 : 0 ≤ (1 - p) ^ 2 * (1 + p) := by positivity
      have h2 : 0 ≤ 1 - 2 * p ^ 2 + q + 3 * p * (1 - q) := by nlinarith
      have h3 : 0 ≤ (1 - q) * (1 - 2 * p ^ 2 + q + 3 * p * (1 - q)) :=
        mul_nonneg (by linarith) h2
      linarith
    have hD_le : D * (D + 4 * q) ≤ (1 - 3 * p) * (1 + p) := by
      have hnum : 0 ≤ (1 - 3 * p) * (q - p) ^ 2 *
          ((1 - p) ^ 2 * (1 + p) + (1 - q) * (1 - 2 * p ^ 2 + q + 3 * p * (1 - q))) := by
        exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hquad_nonneg
      have hpos : 0 ≤ (1 - 3 * p) * (1 + p) - D * (D + 4 * q) := by
        rw [hdiff_id]
        exact div_nonneg hnum (by positivity)
      linarith
    have hea_sq : (e - α) ^ 2 ≤ deltaMax Γ ^ 2 := by
      have hea_id : (e - α) ^ 2 = d ^ 2 * (d ^ 2 + 4 * q) := by
        rw [hd2_eq]
        have h1 : e - α = y ^ 2 - x ^ 2 := by linarith [hx2, hy2]
        rw [h1]
        dsimp only [q]
        ring
      have hmono : d ^ 2 * (d ^ 2 + 4 * q) ≤ D * (D + 4 * q) :=
        mul_le_mul hd2_le_D (by linarith) (by linarith [sq_nonneg d, hq0])
          (le_trans (sq_nonneg d) hd2_le_D)
      rw [hea_id, deltaMax_sq]
      exact le_trans hmono hD_le
    have hdm0 : 0 ≤ deltaMax Γ := (pStar_and_deltaMax_bounds hΓ).2.2.1
    exact abs_le_of_sq_le_sq hea_sq hdm0

/-- Theorem 2(2) (Eqs. (16)–(18)): Universal Kirchhoff-violation ceiling `|e(ξ) - α(ξ)| ≤ Δ_max(Γ) < 1`,
hyperbolic variational characterization, landmark `Δ_max(1) = √(10√5 - 22)`, and both asymptotics. -/
theorem theorem2_kirchhoff_ceiling
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : RealStructure H) (S : H →L[ℂ] H) (Γ : ℝ)
    (hA : HasBilinearNRBound J S Γ)
    (hE : HasBilinearNRBound J (opTranspose J S) Γ)
    (ξ : H) (hξ : ‖ξ‖ = 1) :
    |emissivity J S ξ - absorptivity S ξ| ≤ deltaMax Γ ∧
    deltaMax Γ < 1 := by
  have hlaw := theorem2_hyperbolic_law J S Γ hA hE ξ hξ
  exact ⟨scalar_kirchhoff_ceiling _ _ Γ hA.1 hlaw.1 hlaw.2.1 hlaw.2.2.1 hlaw.2.2.2.1
    hlaw.2.2.2.2.1, (pStar_and_deltaMax_bounds hA.1).2.2.2⟩

private lemma deltaMax_small_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ Γ : ℝ, 0 ≤ Γ → Γ ≤ 1 / 2 →
      |deltaMax Γ - (4 / (3 * Real.sqrt 3) * Γ - 4 / (9 * Real.sqrt 3) * Γ ^ 3)| ≤ C * Γ ^ 5 := by
  refine ⟨2, by norm_num, fun Γ hΓ hΓhalf => ?_⟩
  set p := pStar Γ
  have hp0 : 0 < p := pStar_bounds.1
  have hp1 : p ≤ 1 / 3 := pStar_bounds.2
  have hq : Γ ^ 2 * p ^ 2 + (Γ ^ 2 + 3) * p = 1 := pStar_quad Γ
  set d := 1 / 3 - p
  have hd0 : 0 ≤ d := by dsimp only [d]; linarith
  have hd_eq : d = Γ ^ 2 * p * (1 + p) / 3 := by dsimp only [d]; linarith
  have hp_prod : p * (1 + p) ≤ 4 / 9 := by nlinarith
  have hd_le : d ≤ 4 / 27 * Γ ^ 2 := by
    rw [hd_eq]
    have h1 : Γ ^ 2 * (p * (1 + p)) ≤ Γ ^ 2 * (4 / 9) :=
      mul_le_mul_of_nonneg_left hp_prod (sq_nonneg Γ)
    linarith
  have hG2_le : Γ ^ 2 ≤ 1 / 4 := by nlinarith
  have hd_le1 : d ≤ 1 := by linarith
  set e := 4 / 27 * Γ ^ 2 - d
  have he_eq : e = Γ ^ 2 / 3 * (d * (4 / 3 + p)) := by
    calc e = 4 / 27 * Γ ^ 2 - d := rfl
      _ = 4 / 27 * Γ ^ 2 - Γ ^ 2 * p * (1 + p) / 3 := by rw [hd_eq]
      _ = Γ ^ 2 / 3 * ((1 / 3 - p) * (4 / 3 + p)) := by ring
      _ = Γ ^ 2 / 3 * (d * (4 / 3 + p)) := rfl
  have he0 : 0 ≤ e := by
    rw [he_eq]
    positivity
  have he_le : e ≤ 20 / 243 * Γ ^ 4 := by
    have h43p : 4 / 3 + p ≤ 5 / 3 := by linarith
    have hdp : d * (4 / 3 + p) ≤ (4 / 27 * Γ ^ 2) * (5 / 3) :=
      mul_le_mul hd_le h43p (by linarith) (by positivity)
    have h1 : Γ ^ 2 / 3 * (d * (4 / 3 + p)) ≤ Γ ^ 2 / 3 * ((4 / 27 * Γ ^ 2) * (5 / 3)) :=
      mul_le_mul_of_nonneg_left hdp (by positivity)
    rw [he_eq]
    linarith
  set f := (1 + p) * Real.sqrt p
  set h := 4 / (3 * Real.sqrt 3) - 4 / (9 * Real.sqrt 3) * Γ ^ 2
  have hf0 : 0 ≤ f := by positivity
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_lt2 : Real.sqrt 3 < 2 := by
    have : Real.sqrt 3 ^ 2 < 2 ^ 2 := by rw [hs3_sq]; norm_num
    nlinarith [hs3_pos]
  have hh_eq : h = (12 - 4 * Γ ^ 2) / (9 * Real.sqrt 3) := by
    dsimp only [h]
    field_simp [hs3_pos.ne']
    ring
  have hh_ge : 1 / 2 ≤ h := by
    rw [hh_eq, le_div_iff₀ (by positivity)]
    linarith
  have hf2 : f ^ 2 = 16 / 27 - 8 / 3 * d + 3 * d ^ 2 - d ^ 3 := by
    dsimp only [f]
    rw [mul_pow, Real.sq_sqrt hp0.le]
    dsimp only [d]
    ring
  have hh2 : h ^ 2 = 16 / 27 - 32 / 81 * Γ ^ 2 + 16 / 243 * Γ ^ 4 := by
    rw [hh_eq, div_pow, mul_pow, hs3_sq]
    ring
  have hdiff : f ^ 2 - h ^ 2 = 8 / 3 * e + 3 * d ^ 2 - d ^ 3 - 16 / 243 * Γ ^ 4 := by
    rw [hf2, hh2]
    dsimp only [e]
    ring
  have hd3_le : d ^ 3 ≤ d ^ 2 := by
    have : d ^ 2 * d ≤ d ^ 2 * 1 := mul_le_mul_of_nonneg_left hd_le1 (sq_nonneg d)
    linarith
  have hd2_le : 3 * d ^ 2 ≤ 16 / 243 * Γ ^ 4 := by
    have h1 : d ^ 2 ≤ (4 / 27 * Γ ^ 2) ^ 2 := sq_le_sq_of_nonneg hd0 hd_le
    linarith
  have hG4_nn : 0 ≤ Γ ^ 4 := by positivity
  have habs2 : |f ^ 2 - h ^ 2| ≤ Γ ^ 4 := by
    rw [hdiff]
    have hd2_nn : 0 ≤ d ^ 2 := sq_nonneg d
    have hd3_nn : 0 ≤ d ^ 3 := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hfh : |f - h| * (f + h) = |f ^ 2 - h ^ 2| := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ f + h), ← abs_mul]
    congr 1
    ring
  have habs : |f - h| ≤ 2 * Γ ^ 4 := by
    have h1 : |f - h| * (1 / 2) ≤ |f - h| * (f + h) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  have hdm : deltaMax Γ - (4 / (3 * Real.sqrt 3) * Γ - 4 / (9 * Real.sqrt 3) * Γ ^ 3) =
      Γ * (f - h) := by
    dsimp only [deltaMax, f, h, p]
    ring
  rw [hdm, abs_mul, abs_of_nonneg hΓ]
  calc Γ * |f - h| ≤ Γ * (2 * Γ ^ 4) := mul_le_mul_of_nonneg_left habs hΓ
    _ = 2 * Γ ^ 5 := by ring

private lemma deltaMax_large_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ Γ : ℝ, 2 ≤ Γ →
      |deltaMax Γ - (1 - 1 / Γ ^ 2)| ≤ C / Γ ^ 4 := by
  refine ⟨16, by norm_num, fun Γ hΓ => ?_⟩
  have hΓpos : 0 < Γ := by linarith
  have hΓ2pos : 0 < Γ ^ 2 := by positivity
  have hΓ4pos : 0 < Γ ^ 4 := by positivity
  set p := pStar Γ
  have hp0 : 0 < p := pStar_bounds.1
  have hq : Γ ^ 2 * p ^ 2 + (Γ ^ 2 + 3) * p = 1 := pStar_quad Γ
  have hp_le : p ≤ 1 / Γ ^ 2 := by
    rw [le_div_iff₀ hΓ2pos]
    have h1 : 0 ≤ Γ ^ 2 * p ^ 2 + 3 * p := by positivity
    linarith
  set δ := 1 / Γ ^ 2 - p
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδ_eq : δ = (3 * p + Γ ^ 2 * p ^ 2) / Γ ^ 2 := by
    dsimp only [δ]
    field_simp [hΓpos.ne']
    linarith
  set inv4 := 1 / Γ ^ 4
  have hinv4_nn : 0 ≤ inv4 := by dsimp only [inv4]; positivity
  have hp2 : p ^ 2 ≤ inv4 := by
    have h1 : p ^ 2 ≤ (1 / Γ ^ 2) ^ 2 := sq_le_sq_of_nonneg hp0.le hp_le
    calc p ^ 2 ≤ (1 / Γ ^ 2) ^ 2 := h1
      _ = inv4 := by dsimp only [inv4]; ring
  have hδ_le : δ ≤ 4 * inv4 := by
    have hG2p2 : Γ ^ 2 * p ^ 2 ≤ 1 / Γ ^ 2 := by
      rw [le_div_iff₀ hΓ2pos]
      have h1 : p ^ 2 * Γ ^ 4 ≤ 1 := (le_div_iff₀ hΓ4pos).mp (show p ^ 2 ≤ 1 / Γ ^ 4 from hp2)
      linarith [show Γ ^ 2 * p ^ 2 * Γ ^ 2 = p ^ 2 * Γ ^ 4 by ring]
    have hnum : 3 * p + Γ ^ 2 * p ^ 2 ≤ 4 * (1 / Γ ^ 2) := by linarith
    rw [hδ_eq, div_le_iff₀ hΓ2pos]
    calc 3 * p + Γ ^ 2 * p ^ 2 ≤ 4 * (1 / Γ ^ 2) := hnum
      _ = 4 * inv4 * Γ ^ 2 := by dsimp only [inv4]; field_simp [hΓpos.ne']
  set h := 1 - 1 / Γ ^ 2
  have hh_ge : 1 / 2 ≤ h := by
    have h1 : 1 / Γ ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ hΓ2pos]
      have h4 : 4 ≤ Γ ^ 2 := by nlinarith
      linarith
    dsimp only [h]
    linarith
  have hdm0 : 0 ≤ deltaMax Γ := (pStar_and_deltaMax_bounds hΓpos.le).2.2.1
  have hdm2 : deltaMax Γ ^ 2 = 1 - 2 * p - 3 * p ^ 2 := by
    rw [deltaMax_sq]
    dsimp only [p]
    ring
  have hdiff : deltaMax Γ ^ 2 - h ^ 2 = 2 * δ - 3 * p ^ 2 - inv4 := by
    rw [hdm2]
    dsimp only [h, δ, inv4]
    ring
  have habs2 : |deltaMax Γ ^ 2 - h ^ 2| ≤ 8 * inv4 := by
    rw [hdiff]
    exact abs_le.mpr ⟨by linarith [hp2, hδ0, hinv4_nn],
      by linarith [hδ_le, sq_nonneg p, hinv4_nn]⟩
  have hfh : |deltaMax Γ - h| * (deltaMax Γ + h) = |deltaMax Γ ^ 2 - h ^ 2| := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ deltaMax Γ + h), ← abs_mul]
    congr 1
    ring
  have h1 : |deltaMax Γ - h| * (1 / 2) ≤ |deltaMax Γ - h| * (deltaMax Γ + h) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hfin : |deltaMax Γ - h| ≤ 16 * inv4 := by linarith
  calc |deltaMax Γ - h| ≤ 16 * inv4 := hfin
    _ = 16 / Γ ^ 4 := by dsimp only [inv4]; ring

/-- Properties of `p_*(Γ)` and `Δ_max(Γ)`: bounds, hyperbolic maximum representation,
exact value `Δ_max(1) = √(10√5 - 22)`, and small-`Γ` / large-`Γ` asymptotics (Eqs. (16)–(18)). -/
theorem theorem2_deltaMax_properties :
    (∀ Γ : ℝ, 0 ≤ Γ → 0 < pStar Γ ∧ pStar Γ ≤ 1 / 3 ∧ 0 ≤ deltaMax Γ ∧ deltaMax Γ < 1) ∧
    (pStar 0 = 1 / 3 ∧ deltaMax 0 = 0) ∧
    (deltaMax 1 = Real.sqrt (10 * Real.sqrt 5 - 22)) ∧
    (∀ Γ : ℝ, 0 < Γ →
      IsGreatest { r : ℝ | ∃ b : ℝ, 0 ≤ b ∧ r = sech b ^ 2 - sech (b + arsinh Γ) ^ 2 }
        (deltaMax Γ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ Γ : ℝ, 0 ≤ Γ → Γ ≤ 1 / 2 →
      |deltaMax Γ - (4 / (3 * Real.sqrt 3) * Γ - 4 / (9 * Real.sqrt 3) * Γ ^ 3)| ≤ C * Γ ^ 5) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ Γ : ℝ, 2 ≤ Γ →
      |deltaMax Γ - (1 - 1 / Γ ^ 2)| ≤ C / Γ ^ 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ hΓ
    exact pStar_and_deltaMax_bounds hΓ
  · constructor
    · rw [pStar]
      have h9 : Real.sqrt ((0 ^ 2 + 1) * (0 ^ 2 + 9)) = 3 := by
        rw [show ((0 : ℝ) ^ 2 + 1) * (0 ^ 2 + 9) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h9]
      norm_num
    · rw [deltaMax]
      simp
  · have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hs20 : Real.sqrt ((1 ^ 2 + 1) * (1 ^ 2 + 9)) = 2 * Real.sqrt 5 := by
      have hsq : Real.sqrt ((1 ^ 2 + 1) * (1 ^ 2 + 9)) ^ 2 = (2 * Real.sqrt 5) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num), mul_pow, h5]
        norm_num
      nlinarith [Real.sqrt_nonneg ((1 ^ 2 + 1) * (1 ^ 2 + 9))]
    have hp1 : pStar 1 = Real.sqrt 5 - 2 := by
      rw [pStar, hs20]
      have hden : 2 * Real.sqrt 5 + 1 ^ 2 + 3 ≠ 0 := by linarith
      rw [div_eq_iff hden]
      nlinarith [h5]
    have hdm_sq : deltaMax 1 ^ 2 = 10 * Real.sqrt 5 - 22 := by
      rw [deltaMax_sq, hp1]
      nlinarith [h5]
    have hdm0 : 0 ≤ deltaMax 1 := (pStar_and_deltaMax_bounds (by norm_num)).2.2.1
    rw [← Real.sqrt_sq hdm0, hdm_sq]
  · intro Γ hΓ
    constructor
    · obtain ⟨hy0, hyx, hx1, hxy_ell, hxy_p, hxy_dm, hsub⟩ := extremizer_xy hΓ
      set p := pStar Γ
      set x := (Real.sqrt (1 + p) + Real.sqrt (1 - 3 * p)) / 2
      set y := (Real.sqrt (1 + p) - Real.sqrt (1 - 3 * p)) / 2
      have hα0 : 0 < 1 - y ^ 2 := by nlinarith
      have hα1 : 1 - y ^ 2 ≤ 1 := by nlinarith
      have he0 : 0 < 1 - x ^ 2 := by nlinarith
      have he1 : 1 - x ^ 2 ≤ 1 := by nlinarith
      have hsα1 : Real.sqrt (1 - y ^ 2) ≤ 1 := by
        have h := Real.sqrt_le_sqrt hα1
        rwa [Real.sqrt_one] at h
      have hse1 : Real.sqrt (1 - x ^ 2) ≤ 1 := by
        have h := Real.sqrt_le_sqrt he1
        rwa [Real.sqrt_one] at h
      set b := arsech (Real.sqrt (1 - y ^ 2))
      have hb0 : 0 ≤ b := arsech_nonneg (Real.sqrt_pos.mpr hα0) hsα1
      have hb_add : b + arsinh Γ = arsech (Real.sqrt (1 - x ^ 2)) := by
        have hEq : arsech (Real.sqrt (1 - x ^ 2)) - b = arsinh Γ := by
          apply eq_of_sinh_eq
          rw [sinh_arsinh, sinh_arsech_sub he0 he1 hα0 hα1]
          have hsx : Real.sqrt (1 - (1 - x ^ 2)) = x := by
            rw [sub_sub_cancel, Real.sqrt_sq (by linarith)]
          have hsy : Real.sqrt (1 - (1 - y ^ 2)) = y := by
            rw [sub_sub_cancel, Real.sqrt_sq hy0.le]
          rw [hsx, hsy, hsub]
          have hden : Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2)) ≠ 0 :=
            (Real.sqrt_pos.mpr (mul_pos he0 hα0)).ne'
          field_simp [hden]
        linarith
      refine ⟨b, hb0, ?_⟩
      rw [hb_add, sech_arsech (Real.sqrt_pos.mpr hα0) hsα1,
          sech_arsech (Real.sqrt_pos.mpr he0) hse1,
          Real.sq_sqrt hα0.le, Real.sq_sqrt he0.le]
      linarith
    · rintro r ⟨b, hb, rfl⟩
      set a := b + arsinh Γ
      have ha : 0 ≤ a := by linarith [arsinh_pos hΓ]
      set α := sech b ^ 2
      set e := sech a ^ 2
      have hcb : 1 ≤ Real.cosh b := one_le_cosh b
      have hca : 1 ≤ Real.cosh a := one_le_cosh a
      have hcb_pos : 0 < Real.cosh b := by linarith
      have hca_pos : 0 < Real.cosh a := by linarith
      have hsb_pos : 0 < sech b := inv_pos.mpr hcb_pos
      have hsa_pos : 0 < sech a := inv_pos.mpr hca_pos
      have hsb_le1 : sech b ≤ 1 := by
        rw [sech, inv_le_one_iff₀]
        exact Or.inr hcb
      have hsa_le1 : sech a ≤ 1 := by
        rw [sech, inv_le_one_iff₀]
        exact Or.inr hca
      have hα0 : 0 ≤ α := sq_nonneg _
      have hα1 : α ≤ 1 := by dsimp only [α]; nlinarith
      have he0 : 0 ≤ e := sq_nonneg _
      have he1 : e ≤ 1 := by dsimp only [e]; nlinarith
      have hsqrt_α : Real.sqrt (1 - α) = Real.sinh b / Real.cosh b := by
        have h1 : 1 - α = (Real.sinh b / Real.cosh b) ^ 2 := by
          dsimp only [α, sech]
          have hcs := Real.cosh_sq_sub_sinh_sq b
          field_simp [hcb_pos.ne']
          linarith
        rw [h1, Real.sqrt_sq (div_nonneg (sinh_nonneg_of_nonneg hb) hcb_pos.le)]
      have hsqrt_e : Real.sqrt (1 - e) = Real.sinh a / Real.cosh a := by
        have h1 : 1 - e = (Real.sinh a / Real.cosh a) ^ 2 := by
          dsimp only [e, sech]
          have hcs := Real.cosh_sq_sub_sinh_sq a
          field_simp [hca_pos.ne']
          linarith
        rw [h1, Real.sqrt_sq (div_nonneg (sinh_nonneg_of_nonneg ha) hca_pos.le)]
      have hdiff : Real.sqrt (1 - e) - Real.sqrt (1 - α) = Γ * Real.sqrt (α * e) := by
        rw [hsqrt_e, hsqrt_α]
        have hnum : Real.sinh a * Real.cosh b - Real.cosh a * Real.sinh b = Γ := by
          rw [← Real.sinh_sub]
          have hab : a - b = arsinh Γ := by dsimp only [a]; ring
          rw [hab, sinh_arsinh]
        have hprod : Real.sqrt (α * e) = sech b * sech a := by
          rw [Real.sqrt_mul hα0, Real.sqrt_sq hsb_pos.le, Real.sqrt_sq hsa_pos.le]
        rw [hprod, sech, sech]
        field_simp [hcb_pos.ne', hca_pos.ne']
        linarith
      have hhyp : |Real.sqrt (1 - α) - Real.sqrt (1 - e)| ≤ Γ * Real.sqrt (α * e) := by
        rw [abs_sub_comm, hdiff, abs_of_nonneg (mul_nonneg hΓ.le (Real.sqrt_nonneg _))]
      have hceil := scalar_kirchhoff_ceiling α e Γ hΓ.le hα0 hα1 he0 he1 hhyp
      have hle : α - e ≤ |e - α| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      exact le_trans hle hceil
  · exact deltaMax_small_asymp
  · exact deltaMax_large_asymp

/-! ### Auxiliary 2×2 Network Lemmas for Theorem 2(2) Attainment -/

private lemma attainment_Z_mul_one_sub_S (x y : ℝ) (h1 : 1 - x * y ≠ 0) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![0, y; x, 0]
    let Z : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / (1 - x * y)) • !![1 + x * y, 2 * y; 2 * x, 1 + x * y]
    Z * (1 - S) = 1 + S := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [h1] <;>
    ring

private lemma attainment_congruence (x y Γ lamP lamM : ℝ)
    (h1 : 1 - x * y ≠ 0)
    (hlamP : lamP = (1 + x) * (1 + y) / (1 - x * y))
    (hlamM : lamM = (1 - x) * (1 - y) / (1 - x * y))
    (hlamP_pos : 0 < lamP) (hlamM_pos : 0 < lamM)
    (hΓ_eq : (x - y) / (1 - x * y) = Γ * (Real.sqrt lamP * Real.sqrt lamM)) :
    let Z : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / (1 - x * y)) • !![1 + x * y, 2 * y; 2 * x, 1 + x * y]
    let D : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal ![1 / Real.sqrt lamP, 1 / Real.sqrt lamM]
    D * hybridQᵀ * Z * hybridQ * D = 1 + Γ • J2 := by
  dsimp only
  set Z : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 / (1 - x * y)) • !![1 + x * y, 2 * y; 2 * x, 1 + x * y]
  set D : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal ![1 / Real.sqrt lamP, 1 / Real.sqrt lamM]
  have hQTZQ : hybridQᵀ * Z * hybridQ =
      !![lamP, (x - y) / (1 - x * y); -(x - y) / (1 - x * y), lamM] := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hybridQ, Z, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hlamP]; field_simp [h1, h2pos.ne']; ring_nf; rw [h2]; ring
    · field_simp [h1, h2pos.ne']; ring_nf; rw [h2]
    · field_simp [h1, h2pos.ne']; ring_nf; rw [h2]
    · rw [hlamM]; field_simp [h1, h2pos.ne']; ring_nf; rw [h2]; ring
  have hassoc : D * hybridQᵀ * Z * hybridQ * D = D * (hybridQᵀ * Z * hybridQ) * D := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hQTZQ]
  have hlp_sq : Real.sqrt lamP ^ 2 = lamP := Real.sq_sqrt hlamP_pos.le
  have hlm_sq : Real.sqrt lamM ^ 2 = lamM := Real.sq_sqrt hlamM_pos.le
  have hlp_ne : Real.sqrt lamP ≠ 0 := (Real.sqrt_pos.mpr hlamP_pos).ne'
  have hlm_ne : Real.sqrt lamM ≠ 0 := (Real.sqrt_pos.mpr hlamM_pos).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D, J2, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [hlp_ne]; ring_nf; rw [hlp_sq]
  · rw [hΓ_eq]; field_simp [hlp_ne, hlm_ne]
  · have hneg : (y - x) / (1 - x * y) = -((x - y) / (1 - x * y)) := by ring
    rw [hneg, hΓ_eq]
    field_simp [hlp_ne, hlm_ne]
  · field_simp [hlm_ne]; ring_nf; rw [hlm_sq]

private lemma realSymPart_Z (x y : ℝ) :
    realSymPart ((1 / (1 - x * y)) • !![1 + x * y, 2 * y; 2 * x, 1 + x * y]) =
      (1 / (1 - x * y)) • !![1 + x * y, x + y; x + y, 1 + x * y] := by
  ext i j
  rw [realSymPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma realSkewPart_Z (x y : ℝ) :
    realSkewPart ((1 / (1 - x * y)) • !![1 + x * y, 2 * y; 2 * x, 1 + x * y]) =
      (1 / (1 - x * y)) • !![0, y - x; x - y, 0] := by
  ext i j
  rw [realSkewPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma attainment_sym_quad (x y lamP lamM : ℝ) (h1 : 1 - x * y ≠ 0)
    (hlamP : lamP = (1 + x) * (1 + y) / (1 - x * y))
    (hlamM : lamM = (1 - x) * (1 - y) / (1 - x * y))
    (u : Fin 2 → ℝ) :
    let Z : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / (1 - x * y)) • !![1 + x * y, 2 * y; 2 * x, 1 + x * y]
    dotProduct u ((realSymPart Z).mulVec u) =
      (lamP / 2) * (u 0 + u 1) ^ 2 + (lamM / 2) * (u 0 - u 1) ^ 2 := by
  dsimp only
  rw [realSymPart_Z]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  rw [hlamP, hlamM]
  field_simp [h1]; ring

private lemma attainment_skew_bilin (x y : ℝ) (h1 : 1 - x * y ≠ 0) (u v : Fin 2 → ℝ) :
    let Z : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / (1 - x * y)) • !![1 + x * y, 2 * y; 2 * x, 1 + x * y]
    dotProduct u ((realSkewPart Z).mulVec v) =
      ((x - y) / (1 - x * y)) *
        ((u 0 + u 1) * (v 0 - v 1) - (u 0 - u 1) * (v 0 + v 1)) / 2 := by
  dsimp only
  rw [realSkewPart_Z]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  field_simp [h1]; ring

private lemma attainment_hasExactNetGamma (x y Γ lamP lamM : ℝ)
    (hΓ : 0 < Γ) (h1 : 1 - x * y ≠ 0)
    (hlamP : lamP = (1 + x) * (1 + y) / (1 - x * y))
    (hlamM : lamM = (1 - x) * (1 - y) / (1 - x * y))
    (hlamP_pos : 0 < lamP) (hlamM_pos : 0 < lamM)
    (hΓ_eq : (x - y) / (1 - x * y) = Γ * (Real.sqrt lamP * Real.sqrt lamM)) :
    let Z : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / (1 - x * y)) • !![1 + x * y, 2 * y; 2 * x, 1 + x * y]
    HasExactNetGamma Z Γ := by
  dsimp only
  set Z : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 / (1 - x * y)) • !![1 + x * y, 2 * y; 2 * x, 1 + x * y]
  have hΓ_sq : ((x - y) / (1 - x * y)) ^ 2 = Γ ^ 2 * (lamP * lamM) := by
    rw [hΓ_eq, mul_pow, mul_pow, Real.sq_sqrt hlamP_pos.le, Real.sq_sqrt hlamM_pos.le]
  refine ⟨⟨hΓ.le, ?_, ?_⟩, ?_⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [show realSymPart Z = (1 / (1 - x * y)) • !![1 + x * y, x + y; x + y, 1 + x * y] from
        realSymPart_Z x y]
      ext i j
      rw [Matrix.conjTranspose_apply]
      fin_cases i <;> fin_cases j <;> simp
    · intro u hu
      have hsu : star u = u := funext fun i => star_trivial (u i)
      rw [hsu, attainment_sym_quad x y lamP lamM h1 hlamP hlamM u]
      have hne : u 0 + u 1 ≠ 0 ∨ u 0 - u 1 ≠ 0 := by
        by_contra h
        push Not at h
        rcases h with ⟨hadd, hsub⟩
        apply hu
        ext i
        fin_cases i
        · change u 0 = 0; linarith
        · change u 1 = 0; linarith
      rcases hne with h | h
      · have hpos : 0 < (u 0 + u 1) ^ 2 := sq_pos_of_ne_zero h
        have hp1 : 0 < (lamP / 2) * (u 0 + u 1) ^ 2 := mul_pos (half_pos hlamP_pos) hpos
        have hp2 : 0 ≤ (lamM / 2) * (u 0 - u 1) ^ 2 := by positivity
        linarith
      · have hpos : 0 < (u 0 - u 1) ^ 2 := sq_pos_of_ne_zero h
        have hp1 : 0 ≤ (lamP / 2) * (u 0 + u 1) ^ 2 := by positivity
        have hp2 : 0 < (lamM / 2) * (u 0 - u 1) ^ 2 := mul_pos (half_pos hlamM_pos) hpos
        linarith
  · intro u v
    set A := dotProduct u ((realSymPart Z).mulVec u)
    set B := dotProduct v ((realSymPart Z).mulVec v)
    set C := dotProduct u ((realSkewPart Z).mulVec v)
    have hA : A = (lamP / 2) * (u 0 + u 1) ^ 2 + (lamM / 2) * (u 0 - u 1) ^ 2 :=
      attainment_sym_quad x y lamP lamM h1 hlamP hlamM u
    have hB : B = (lamP / 2) * (v 0 + v 1) ^ 2 + (lamM / 2) * (v 0 - v 1) ^ 2 :=
      attainment_sym_quad x y lamP lamM h1 hlamP hlamM v
    have hC : C = ((x - y) / (1 - x * y)) *
        ((u 0 + u 1) * (v 0 - v 1) - (u 0 - u 1) * (v 0 + v 1)) / 2 :=
      attainment_skew_bilin x y h1 u v
    have hA0 : 0 ≤ A := by rw [hA]; positivity
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    have hsq_diff :
        Γ ^ 2 * A * B - C ^ 2 =
          (Γ ^ 2 / 4) *
            (lamP * (u 0 + u 1) * (v 0 + v 1) + lamM * (u 0 - u 1) * (v 0 - v 1)) ^ 2 := by
      rw [hA, hB, hC]
      have hC2 : (((x - y) / (1 - x * y)) *
          ((u 0 + u 1) * (v 0 - v 1) - (u 0 - u 1) * (v 0 + v 1)) / 2) ^ 2 =
          ((x - y) / (1 - x * y)) ^ 2 *
          ((u 0 + u 1) * (v 0 - v 1) - (u 0 - u 1) * (v 0 + v 1)) ^ 2 / 4 := by ring
      rw [hC2, hΓ_sq]
      ring
    have hsq_le : C ^ 2 ≤ (Γ * Real.sqrt A * Real.sqrt B) ^ 2 := by
      have h1 : (Γ * Real.sqrt A * Real.sqrt B) ^ 2 = Γ ^ 2 * A * B := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hB0]
      rw [h1]
      have hnn : 0 ≤ Γ ^ 2 * A * B - C ^ 2 := by rw [hsq_diff]; positivity
      linarith
    have hrhs0 : 0 ≤ Γ * Real.sqrt A * Real.sqrt B := by positivity
    exact abs_le_of_sq_le_sq hsq_le hrhs0
  · refine ⟨![1, 1], ![1, -1], ?_, ?_, ?_⟩
    · rw [attainment_sym_quad x y lamP lamM h1 hlamP hlamM]
      have hu0 : (![1, 1] : Fin 2 → ℝ) 0 = 1 := by simp
      have hu1 : (![1, 1] : Fin 2 → ℝ) 1 = 1 := by simp
      rw [hu0, hu1]
      ring_nf
      linarith
    · rw [attainment_sym_quad x y lamP lamM h1 hlamP hlamM]
      have hv0 : (![1, -1] : Fin 2 → ℝ) 0 = 1 := by simp
      have hv1 : (![1, -1] : Fin 2 → ℝ) 1 = -1 := by simp
      rw [hv0, hv1]
      ring_nf
      linarith
    · rw [attainment_sym_quad x y lamP lamM h1 hlamP hlamM,
        attainment_sym_quad x y lamP lamM h1 hlamP hlamM,
        attainment_skew_bilin x y h1]
      have hu0 : (![1, 1] : Fin 2 → ℝ) 0 = 1 := by simp
      have hu1 : (![1, 1] : Fin 2 → ℝ) 1 = 1 := by simp
      have hv0 : (![1, -1] : Fin 2 → ℝ) 0 = 1 := by simp
      have hv1 : (![1, -1] : Fin 2 → ℝ) 1 = -1 := by simp
      rw [hu0, hu1, hv0, hv1]
      have hA : lamP / 2 * (1 + 1) ^ 2 + lamM / 2 * (1 - 1) ^ 2 = 2 * lamP := by ring
      have hB : lamP / 2 * (1 + -1) ^ 2 + lamM / 2 * (1 - -1) ^ 2 = 2 * lamM := by ring
      have hC : ((x - y) / (1 - x * y)) *
          ((1 + 1) * (1 - -1) - (1 - 1) * (1 + -1)) / 2 =
          2 * ((x - y) / (1 - x * y)) := by ring
      rw [hA, hB, hC, hΓ_eq]
      have hpos : 0 ≤ 2 * (Γ * (Real.sqrt lamP * Real.sqrt lamM)) := by positivity
      rw [abs_of_nonneg hpos, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc 2 * (Γ * (Real.sqrt lamP * Real.sqrt lamM))
          = Real.sqrt 2 ^ 2 * (Γ * (Real.sqrt lamP * Real.sqrt lamM)) := by rw [h2]
        _ = Γ * (Real.sqrt 2 * Real.sqrt lamP) * (Real.sqrt 2 * Real.sqrt lamM) := by ring

/-- Theorem 2(2) Attainment: Exact passive 2-port network realization on the extremizer
ellipse `x_*² + x_* y_* + y_*² = 1`, `x_* y_* = p_*(Γ)`, attaining `e₁ - α₁ = Δ_max(Γ)`
with `D Qᵀ Z Q D = I₂ + Γ J₂` and `Γ_net(Z) = Γ`. -/
theorem theorem2_kirchhoff_attainment (Γ : ℝ) (hΓ : 0 < Γ) :
    ∃ x y : ℝ,
      0 < y ∧ y < x ∧ x < 1 ∧
      x ^ 2 + x * y + y ^ 2 = 1 ∧
      x * y = pStar Γ ∧
      x ^ 2 - y ^ 2 = deltaMax Γ ∧
      let S : Matrix (Fin 2) (Fin 2) ℝ := !![0, y; x, 0]
      let Z : Matrix (Fin 2) (Fin 2) ℝ :=
        (1 / (1 - x * y)) • !![1 + x * y, 2 * y; 2 * x, 1 + x * y]
      let lamP := (1 + x) * (1 + y) / (1 - x * y)
      let lamM := (1 - x) * (1 - y) / (1 - x * y)
      let D : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.diagonal ![1 / Real.sqrt lamP, 1 / Real.sqrt lamM]
      0 < lamP ∧ 0 < lamM ∧
      Z * (1 - S) = 1 + S ∧
      D * hybridQᵀ * Z * hybridQ * D = 1 + Γ • J2 ∧
      HasExactNetGamma Z Γ := by
  obtain ⟨hy0, hyx, hx1, hxy_ell, hxy_p, hxy_dm, hsub⟩ := extremizer_xy hΓ
  set p := pStar Γ
  set x := (Real.sqrt (1 + p) + Real.sqrt (1 - 3 * p)) / 2
  set y := (Real.sqrt (1 + p) - Real.sqrt (1 - 3 * p)) / 2
  refine ⟨x, y, hy0, hyx, hx1, hxy_ell, hxy_p, hxy_dm, ?_⟩
  dsimp only
  set lamP := (1 + x) * (1 + y) / (1 - x * y)
  set lamM := (1 - x) * (1 - y) / (1 - x * y)
  have h1pos : 0 < 1 - x * y := by nlinarith
  have hlamP_pos : 0 < lamP := div_pos (by nlinarith) h1pos
  have hlamM_pos : 0 < lamM := div_pos (by nlinarith) h1pos
  have hΓ_eq : (x - y) / (1 - x * y) = Γ * (Real.sqrt lamP * Real.sqrt lamM) := by
    have hprod : lamP * lamM = (1 - x ^ 2) * (1 - y ^ 2) / (1 - x * y) ^ 2 := by
      dsimp only [lamP, lamM]
      field_simp [h1pos.ne']; ring
    rw [← Real.sqrt_mul hlamP_pos.le, hprod,
      Real.sqrt_div (mul_nonneg (by nlinarith) (by nlinarith)), Real.sqrt_sq h1pos.le, hsub]
    ring
  exact ⟨hlamP_pos, hlamM_pos,
    attainment_Z_mul_one_sub_S x y h1pos.ne',
    attainment_congruence x y Γ lamP lamM h1pos.ne' rfl rfl hlamP_pos hlamM_pos hΓ_eq,
    attainment_hasExactNetGamma x y Γ lamP lamM hΓ h1pos.ne' rfl rfl hlamP_pos hlamM_pos hΓ_eq⟩

/-! ## Theorem 2(3): Universal 0/0-Free Relative-Contrast Law -/

/-- Scalar relative-contrast law (Eqs. (19)–(20)): `|e - α| ≤ (Γ / √(1 + Γ²)) (e + α)`
with no `0/0` degeneracy, and ratio bounds `(√(1 + Γ²) ∓ Γ)²`. -/
theorem scalar_relative_contrast (α e Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hhyp : |Real.sqrt (1 - α) - Real.sqrt (1 - e)| ≤ Γ * Real.sqrt (α * e)) :
    |e - α| ≤ relCeiling Γ * (e + α) ∧
    (0 < e + α → |e - α| / (e + α) ≤ relCeiling Γ ∧ relCeiling Γ < 1) ∧
    (0 < α →
      (Real.sqrt (1 + Γ ^ 2) - Γ) ^ 2 ≤ e / α ∧
      e / α ≤ (Real.sqrt (1 + Γ ^ 2) + Γ) ^ 2) := by
  set R := Real.sqrt (1 + Γ ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 1 + Γ ^ 2 := Real.sq_sqrt (by positivity)
  have hsum_le2 : Real.sqrt (1 - α) + Real.sqrt (1 - e) ≤ 2 := by
    have h1 : Real.sqrt (1 - α) ≤ 1 := by
      have h := Real.sqrt_le_sqrt (show 1 - α ≤ 1 by linarith)
      rwa [Real.sqrt_one] at h
    have h2 : Real.sqrt (1 - e) ≤ 1 := by
      have h := Real.sqrt_le_sqrt (show 1 - e ≤ 1 by linarith)
      rwa [Real.sqrt_one] at h
    linarith
  have hsum_nn : 0 ≤ Real.sqrt (1 - α) + Real.sqrt (1 - e) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hea_eq : e - α =
      (Real.sqrt (1 - α) - Real.sqrt (1 - e)) * (Real.sqrt (1 - α) + Real.sqrt (1 - e)) := by
    have h1 : Real.sqrt (1 - α) ^ 2 = 1 - α := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt (1 - e) ^ 2 = 1 - e := Real.sq_sqrt (by linarith)
    calc e - α = (1 - α) - (1 - e) := by ring
      _ = Real.sqrt (1 - α) ^ 2 - Real.sqrt (1 - e) ^ 2 := by rw [h1, h2]
      _ = (Real.sqrt (1 - α) - Real.sqrt (1 - e)) * (Real.sqrt (1 - α) + Real.sqrt (1 - e)) := by
          ring
  have hstep1 : |e - α| ≤ 2 * Γ * Real.sqrt (α * e) := by
    rw [hea_eq, abs_mul, abs_of_nonneg hsum_nn]
    calc |Real.sqrt (1 - α) - Real.sqrt (1 - e)| * (Real.sqrt (1 - α) + Real.sqrt (1 - e))
        ≤ (Γ * Real.sqrt (α * e)) * 2 :=
          mul_le_mul hhyp hsum_le2 hsum_nn (mul_nonneg hΓ (Real.sqrt_nonneg _))
      _ = 2 * Γ * Real.sqrt (α * e) := by ring
  have hstep2 : (1 + Γ ^ 2) * (e - α) ^ 2 ≤ Γ ^ 2 * (e + α) ^ 2 := by
    have hsq : |e - α| ^ 2 ≤ (2 * Γ * Real.sqrt (α * e)) ^ 2 :=
      sq_le_sq_of_nonneg (abs_nonneg _) hstep1
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hα0 he0)] at hsq
    have hid : (1 + Γ ^ 2) * (e - α) ^ 2 - Γ ^ 2 * (e + α) ^ 2 =
        (e - α) ^ 2 - 2 ^ 2 * Γ ^ 2 * (α * e) := by ring
    linarith
  have hmain : |e - α| ≤ relCeiling Γ * (e + α) := by
    have hrc_nn : 0 ≤ relCeiling Γ * (e + α) := by
      rw [relCeiling]
      exact mul_nonneg (div_nonneg hΓ hR_pos.le) (by linarith)
    have hsq : (e - α) ^ 2 ≤ (relCeiling Γ * (e + α)) ^ 2 := by
      rw [relCeiling, mul_pow, div_pow, hR_sq, div_mul_eq_mul_div,
        le_div_iff₀ (by positivity : (0 : ℝ) < 1 + Γ ^ 2)]
      linarith [hstep2, show (e - α) ^ 2 * (1 + Γ ^ 2) = (1 + Γ ^ 2) * (e - α) ^ 2 by ring]
    exact abs_le_of_sq_le_sq hsq hrc_nn
  refine ⟨hmain, ?_, ?_⟩
  · intro hsum_pos
    refine ⟨(div_le_iff₀ hsum_pos).mpr hmain, ?_⟩
    rw [relCeiling, div_lt_one hR_pos]
    nlinarith [hR_sq, hR_pos, hΓ]
  · intro hαp
    have hR_gt_Γ : Γ < R := by nlinarith [hR_sq, hR_pos, hΓ]
    have hprod : (R - Γ) * (R + Γ) = 1 := by
      calc (R - Γ) * (R + Γ) = R ^ 2 - Γ ^ 2 := by ring
        _ = 1 := by linarith [hR_sq]
    have hmain' : |e - α| ≤ (Γ / R) * (e + α) := hmain
    obtain ⟨hl, hu⟩ := abs_le.mp hmain'
    have hmul_l : -Γ * (e + α) ≤ R * (e - α) := by
      have h1 := mul_le_mul_of_nonneg_left hl hR_pos.le
      have h2 : R * -((Γ / R) * (e + α)) = -Γ * (e + α) := by
        field_simp [hR_pos.ne']
      linarith
    have hmul_u : R * (e - α) ≤ Γ * (e + α) := by
      have h1 := mul_le_mul_of_nonneg_left hu hR_pos.le
      have h2 : R * ((Γ / R) * (e + α)) = Γ * (e + α) := by
        field_simp [hR_pos.ne']
      linarith
    have hlo_pre : (R - Γ) * α ≤ (R + Γ) * e := by linarith
    have hhi_pre : (R - Γ) * e ≤ (R + Γ) * α := by linarith
    constructor
    · rw [le_div_iff₀ hαp]
      have h1 := mul_le_mul_of_nonneg_left hlo_pre (by linarith : 0 ≤ R - Γ)
      have hlhs : (R - Γ) * ((R - Γ) * α) = (R - Γ) ^ 2 * α := by ring
      have hrhs : (R - Γ) * ((R + Γ) * e) = e := by
        calc (R - Γ) * ((R + Γ) * e) = ((R - Γ) * (R + Γ)) * e := by ring
          _ = 1 * e := by rw [hprod]
          _ = e := one_mul e
      linarith
    · rw [div_le_iff₀ hαp]
      have h1 := mul_le_mul_of_nonneg_left hhi_pre (by linarith : 0 ≤ R + Γ)
      have hlhs : (R + Γ) * ((R - Γ) * e) = e := by
        calc (R + Γ) * ((R - Γ) * e) = ((R - Γ) * (R + Γ)) * e := by ring
          _ = 1 * e := by rw [hprod]
          _ = e := one_mul e
      have hrhs : (R + Γ) * ((R + Γ) * α) = (R + Γ) ^ 2 * α := by ring
      linarith

/-- Theorem 2(3) (Eqs. (19)–(20)) on any complex Hilbert space `H`. -/
theorem theorem2_relative_contrast
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : RealStructure H) (S : H →L[ℂ] H) (Γ : ℝ)
    (hA : HasBilinearNRBound J S Γ)
    (hE : HasBilinearNRBound J (opTranspose J S) Γ)
    (ξ : H) (hξ : ‖ξ‖ = 1) :
    let α := absorptivity S ξ
    let e := emissivity J S ξ
    |e - α| ≤ relCeiling Γ * (e + α) ∧
    (0 < e + α → |e - α| / (e + α) ≤ relCeiling Γ ∧ relCeiling Γ < 1) ∧
    (0 < α →
      (Real.sqrt (1 + Γ ^ 2) - Γ) ^ 2 ≤ e / α ∧
      e / α ≤ (Real.sqrt (1 + Γ ^ 2) + Γ) ^ 2) := by
  dsimp only
  have hlaw := theorem2_hyperbolic_law J S Γ hA hE ξ hξ
  exact scalar_relative_contrast _ _ Γ hA.1 hlaw.1 hlaw.2.1 hlaw.2.2.1 hlaw.2.2.2.1
    hlaw.2.2.2.2.1

/-! ## Theorem 2(4): Subwavelength Linear-vs-Circular Polarization Dichotomy -/

private lemma imH_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    imH Mᵀ = (imH M)ᵀ := by
  ext i j
  simp [imH, Matrix.transpose_apply, Matrix.conjTranspose_apply]

private lemma reH_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    reH Mᵀ = (reH M)ᵀ := by
  ext i j
  simp [reH, Matrix.transpose_apply, Matrix.conjTranspose_apply]
  ring

private lemma dotProduct_real_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℝ) :
    dotProduct (star (fun i => (v i : ℂ))) (Mᵀ.mulVec (fun i => (v i : ℂ))) =
      dotProduct (star (fun i => (v i : ℂ))) (M.mulVec (fun i => (v i : ℂ))) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply,
    Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma imH_transpose_sub_imH {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (imH Mᵀ - imH M) i j = Complex.I * (((M - Mᵀ) i j).re : ℂ) := by
  have hI : (1 : ℂ) / (2 * Complex.I) = -(((2⁻¹ : ℝ) : ℂ) * Complex.I) := by
    rw [div_eq_iff (by simp [Complex.I_ne_zero])]
    apply Complex.ext <;> simp
  simp only [Matrix.sub_apply, imH, Matrix.smul_apply, smul_eq_mul,
    Matrix.transpose_apply, Matrix.conjTranspose_apply, hI]
  apply Complex.ext <;> simp <;> ring

private lemma circular_imH_contrast {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℝ) :
    let w : Fin n → ℂ :=
      fun i => ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((u i : ℂ) + Complex.I * (v i : ℂ))
    Complex.re (dotProduct (star w) ((imH Mᵀ).mulVec w)) -
      Complex.re (dotProduct (star w) ((imH M).mulVec w)) =
      -(dotProduct (fun i => (u i : ℂ)) ((M - Mᵀ).mulVec (fun i => (v i : ℂ)))).re := by
  dsimp only
  set s : ℝ := 1 / Real.sqrt 2
  set w : Fin n → ℂ :=
    fun i => (s : ℂ) * ((u i : ℂ) + Complex.I * (v i : ℂ))
  have hs2 : s * s = 1 / 2 := by
    dsimp only [s]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [h2pos.ne']; nlinarith [h2]
  have hcomb :
      Complex.re (dotProduct (star w) ((imH Mᵀ).mulVec w)) -
        Complex.re (dotProduct (star w) ((imH M).mulVec w)) =
        Complex.re (dotProduct (star w) ((imH Mᵀ - imH M).mulVec w)) := by
    rw [← Complex.sub_re, ← dotProduct_sub, ← Matrix.sub_mulVec]
  rw [hcomb]
  have hlhs :
      Complex.re (dotProduct (star w) ((imH Mᵀ - imH M).mulVec w)) =
        ∑ i : Fin n, ∑ j : Fin n,
          (((M - Mᵀ) i j).re * (v i * u j - u i * v j)) / 2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.star_apply, imH_transpose_sub_imH]
    have hterm :
        (star (w i) * (Complex.I * (((M - Mᵀ) i j).re : ℂ) * w j)).re =
          (s * s) * (((M - Mᵀ) i j).re * (v i * u j - u i * v j)) := by
      dsimp only [w]
      simp; ring
    rw [hterm, hs2]
    ring
  have hrhs :
      (dotProduct (fun i => (u i : ℂ)) ((M - Mᵀ).mulVec (fun i => (v i : ℂ)))).re =
        ∑ i : Fin n, ∑ j : Fin n, ((M - Mᵀ) i j).re * (u i * v j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp; ring
  rw [hlhs, hrhs]
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin n, (((M - Mᵀ) i j).re * (v i * u j - u i * v j)) / 2) =
        (∑ i : Fin n, ∑ j : Fin n, (((M - Mᵀ) i j).re * (v i * u j)) / 2) -
        (∑ i : Fin n, ∑ j : Fin n, (((M - Mᵀ) i j).re * (u i * v j)) / 2) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, (((M - Mᵀ) i j).re * (v i * u j)) / 2) =
        -(∑ i : Fin n, ∑ j : Fin n, (((M - Mᵀ) i j).re * (u i * v j)) / 2) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hskew : ((M - Mᵀ) j i).re = -((M - Mᵀ) i j).re := by
      simp [Matrix.sub_apply, Matrix.transpose_apply]
    rw [hskew]
    ring
  rw [hsplit, hswap]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Theorem 2(4): For any complex 3×3 electric polarizability `αe` and its transpose `αeᵀ`:
(i) for any real linear polarization `e_hat ∈ ℝ³`, both the leading `O(k₀ V)` dipole
absorption term and the symmetric quadratic `Re_H(αe²)` term vanish identically in the
emission-minus-absorption contrast;
(ii) for circular polarization `e_± = (u ± i v)/√2` (`u, v ∈ ℝ³` orthonormal), the leading
`O(k₀ V)` contrast equals `∓ (ω / (c ε₀)) Re((αe - αeᵀ)_{uv})`. -/
theorem theorem2_subwavelength_dichotomy
    (αe : Matrix (Fin 3) (Fin 3) ℂ) (ω c ε₀ : ℝ)
    (hω : 0 < ω) (hc : 0 < c) (hε₀ : 0 < ε₀)
    (e_hat u v : Fin 3 → ℝ) :
    let eC : Fin 3 → ℂ := fun i => (e_hat i : ℂ)
    let ePlus : Fin 3 → ℂ := fun i => ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((u i : ℂ) + Complex.I * (v i : ℂ))
    let eMinus : Fin 3 → ℂ := fun i => ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((u i : ℂ) - Complex.I * (v i : ℂ))
    let A := αe - αeᵀ
    (Complex.re (dotProduct (star eC) ((imH αeᵀ).mulVec eC)) -
      Complex.re (dotProduct (star eC) ((imH αe).mulVec eC)) = 0) ∧
    (Complex.re (dotProduct (star eC) ((reH (αeᵀ * αeᵀ)).mulVec eC)) -
      Complex.re (dotProduct (star eC) ((reH (αe * αe)).mulVec eC)) = 0) ∧
    ((ω / (c * ε₀)) *
      (Complex.re (dotProduct (star ePlus) ((imH αeᵀ).mulVec ePlus)) -
        Complex.re (dotProduct (star ePlus) ((imH αe).mulVec ePlus))) =
      -(ω / (c * ε₀)) * (dotProduct (fun i => (u i : ℂ)) (A.mulVec (fun i => (v i : ℂ)))).re) ∧
    ((ω / (c * ε₀)) *
      (Complex.re (dotProduct (star eMinus) ((imH αeᵀ).mulVec eMinus)) -
        Complex.re (dotProduct (star eMinus) ((imH αe).mulVec eMinus))) =
      (ω / (c * ε₀)) * (dotProduct (fun i => (u i : ℂ)) (A.mulVec (fun i => (v i : ℂ)))).re) := by
  have _ := And.intro hω (And.intro hc hε₀)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [imH_transpose, dotProduct_real_transpose, sub_self]
  · rw [← Matrix.transpose_mul, reH_transpose, dotProduct_real_transpose, sub_self]
  · rw [circular_imH_contrast αe u v]
    ring
  · have heM :
        (fun i => ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((u i : ℂ) - Complex.I * (v i : ℂ))) =
          (fun i => ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((u i : ℂ) + Complex.I * ((-v) i : ℂ))) := by
      funext i
      simp; ring
    rw [heM, circular_imH_contrast αe u (-v)]
    have hneg :
        dotProduct (fun i => (u i : ℂ)) ((αe - αeᵀ).mulVec (fun i => ((-v) i : ℂ))) =
          -dotProduct (fun i => (u i : ℂ)) ((αe - αeᵀ).mulVec (fun i => (v i : ℂ))) := by
      have hvec : (fun i => ((-v) i : ℂ)) = -(fun i => (v i : ℂ)) := by
        funext i
        simp
      rw [hvec, Matrix.mulVec_neg, dotProduct_neg]
    rw [hneg, Complex.neg_re, neg_neg]

end NonreciprocalMaxwell

end
