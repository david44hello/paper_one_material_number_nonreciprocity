-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NonreciprocalMaxwell.Defs

/-!
# Theorem 3 Part I (`thm:rht` (1)–(2)): Non-Normal Inverse Identity, Nonreciprocal VMR
Singular-Value Ceiling, Magnetized-Drude `ε_∞` Dichotomy, and 2-Body Collapse
-/

@[expose] public section

namespace NonreciprocalMaxwell

open scoped BigOperators Matrix ComplexOrder

/-! ## Theorem 3(1): Non-Normal Inverse Identity, Nonreciprocal VMR Ceiling & Drude Dichotomy -/

/-- Step 1 non-normal inverse identity (Eq. (27)): for any invertible strictly passive
`χ` (`Im_H(χ) ≻ 0`), `χ⁻¹ (Im_H χ) (χ†)⁻¹ = (χ†)⁻¹ (Im_H χ) χ⁻¹ = Im_H(-χ⁻¹) ≻ 0`,
with no normality or reciprocity assumption. -/
theorem theorem3_nonnormal_identity {n : ℕ} (χ : Matrix (Fin n) (Fin n) ℂ)
    (hχ : IsUnit χ.det) (hV : (imH χ).PosDef) :
    χ⁻¹ * imH χ * (χᴴ)⁻¹ = imH (-χ⁻¹) ∧
    (χᴴ)⁻¹ * imH χ * χ⁻¹ = imH (-χ⁻¹) ∧
    (imH (-χ⁻¹)).PosDef := by
  have hL : χ⁻¹ * χ = 1 := Matrix.nonsing_inv_mul χ hχ
  have hR : χ * χ⁻¹ = 1 := Matrix.mul_nonsing_inv χ hχ
  have hH1 : χᴴ * (χ⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hL, Matrix.conjTranspose_one]
  have hχH : IsUnit (χᴴ).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h1 : (χᴴ * (χ⁻¹)ᴴ).det = 1 := by rw [hH1, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hHL : (χᴴ)⁻¹ * χᴴ = 1 := Matrix.nonsing_inv_mul χᴴ hχH
  have hHR : χᴴ * (χᴴ)⁻¹ = 1 := Matrix.mul_nonsing_inv χᴴ hχH
  have hInvH : (χᴴ)⁻¹ = (χ⁻¹)ᴴ := by
    calc (χᴴ)⁻¹ = (χᴴ)⁻¹ * 1 := (mul_one _).symm
      _ = (χᴴ)⁻¹ * (χᴴ * (χ⁻¹)ᴴ) := by rw [hH1]
      _ = ((χᴴ)⁻¹ * χᴴ) * (χ⁻¹)ᴴ := (mul_assoc _ _ _).symm
      _ = 1 * (χ⁻¹)ᴴ := by rw [hHL]
      _ = (χ⁻¹)ᴴ := one_mul _
  have h1 : χ⁻¹ * imH χ * (χᴴ)⁻¹ = imH (-χ⁻¹) := by
    unfold imH
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc χ⁻¹ * (χ - χᴴ) * (χᴴ)⁻¹
        = (χ⁻¹ * χ) * (χᴴ)⁻¹ - (χ⁻¹ * χᴴ) * (χᴴ)⁻¹ := by rw [mul_sub, sub_mul]
      _ = (χᴴ)⁻¹ - χ⁻¹ * (χᴴ * (χᴴ)⁻¹) := by rw [hL, one_mul, mul_assoc]
      _ = (χᴴ)⁻¹ - χ⁻¹ := by rw [hHR, mul_one]
      _ = -χ⁻¹ - (-χ⁻¹)ᴴ := by
            rw [hInvH, Matrix.conjTranspose_neg, sub_neg_eq_add, neg_add_eq_sub]
  have h2 : (χᴴ)⁻¹ * imH χ * χ⁻¹ = imH (-χ⁻¹) := by
    unfold imH
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc (χᴴ)⁻¹ * (χ - χᴴ) * χ⁻¹
        = ((χᴴ)⁻¹ * χ) * χ⁻¹ - ((χᴴ)⁻¹ * χᴴ) * χ⁻¹ := by rw [mul_sub, sub_mul]
      _ = (χᴴ)⁻¹ * (χ * χ⁻¹) - χ⁻¹ := by rw [hHL, one_mul, mul_assoc]
      _ = (χᴴ)⁻¹ - χ⁻¹ := by rw [hR, mul_one]
      _ = -χ⁻¹ - (-χ⁻¹)ᴴ := by
            rw [hInvH, Matrix.conjTranspose_neg, sub_neg_eq_add, neg_add_eq_sub]
  have hHerm : ((χ⁻¹)ᴴ * imH χ * χ⁻¹).IsHermitian := by
    change ((χ⁻¹)ᴴ * imH χ * χ⁻¹)ᴴ = (χ⁻¹)ᴴ * imH χ * χ⁻¹
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hV.1.eq, ← mul_assoc]
  have hPos : ((χ⁻¹)ᴴ * imH χ * χ⁻¹).PosDef := by
    classical
    have hsum : ∀ (f : Fin n →₀ ℂ) (g : Fin n → ℂ → ℂ), (∀ i, g i 0 = 0) →
        f.sum g = ∑ i : Fin n, g i (f i) := by
      intro f g hg
      change ∑ i ∈ f.support, g i (f i) = ∑ i : Fin n, g i (f i)
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have hi0 : f i = 0 := by
        by_contra hne
        exact hi (Finsupp.mem_support_iff.mpr hne)
      rw [hi0, hg]
    have hquad : ∀ (f : Fin n →₀ ℂ) (M : Matrix (Fin n) (Fin n) ℂ),
        (f.sum fun i xi => f.sum fun j xj => star xi * M i j * xj) =
          star (⇑f) ⬝ᵥ (M *ᵥ ⇑f) := by
      intro f M
      have h1' : ∀ i, (f.sum fun j xj => star (f i) * M i j * xj) =
          ∑ j : Fin n, star (f i) * M i j * f j := fun i =>
        hsum f (fun j xj => star (f i) * M i j * xj) (fun _ => mul_zero _)
      have h0' : ∀ i, (f.sum fun j xj => star (0 : ℂ) * M i j * xj) = 0 := fun i => by
        rw [hsum f (fun j xj => star (0 : ℂ) * M i j * xj) (fun _ => mul_zero _)]
        simp
      calc (f.sum fun i xi => f.sum fun j xj => star xi * M i j * xj)
          = ∑ i : Fin n, (f.sum fun j xj => star (f i) * M i j * xj) :=
              hsum f (fun i xi => f.sum fun j xj => star xi * M i j * xj) h0'
        _ = ∑ i : Fin n, ∑ j : Fin n, star (f i) * M i j * f j :=
              Finset.sum_congr rfl fun i _ => h1' i
        _ = ∑ i : Fin n, star (f i) * ∑ j : Fin n, M i j * f j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [mul_assoc]
        _ = star (⇑f) ⬝ᵥ (M *ᵥ ⇑f) := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    refine ⟨hHerm, fun v hv => ?_⟩
    have hw : χ⁻¹ *ᵥ ⇑v ≠ 0 := by
      intro h0
      have hv0 : (⇑v : Fin n → ℂ) = 0 :=
        calc (⇑v : Fin n → ℂ)
            = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ ⇑v := (Matrix.one_mulVec ⇑v).symm
          _ = (χ * χ⁻¹) *ᵥ ⇑v := by rw [hR]
          _ = χ *ᵥ (χ⁻¹ *ᵥ ⇑v) := by rw [← Matrix.mulVec_mulVec]
          _ = χ *ᵥ 0 := by rw [h0]
          _ = 0 := Matrix.mulVec_zero χ
      apply hv
      ext i
      simpa using congrFun hv0 i
    let w : Fin n →₀ ℂ :=
      { support := Finset.univ.filter (fun i => (χ⁻¹ *ᵥ ⇑v) i ≠ 0)
        toFun := χ⁻¹ *ᵥ ⇑v
        mem_support_toFun := fun i => by simp }
    have hw0 : w ≠ 0 := by
      intro h0
      apply hw
      ext i
      have hi : w i = 0 := by simp [h0]
      exact hi
    have hStar : star (⇑v) ᵥ* (χ⁻¹)ᴴ = star (χ⁻¹ *ᵥ ⇑v) := by
      ext i
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
        Matrix.conjTranspose_apply, star_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul]
    have hEq : star (⇑v) ⬝ᵥ (((χ⁻¹)ᴴ * imH χ * χ⁻¹) *ᵥ ⇑v) =
        star (χ⁻¹ *ᵥ ⇑v) ⬝ᵥ (imH χ *ᵥ (χ⁻¹ *ᵥ ⇑v)) := by
      rw [mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, hStar]
    have hGoalEq :
        (v.sum fun i xi => v.sum fun j xj => star xi * ((χ⁻¹)ᴴ * imH χ * χ⁻¹) i j * xj) =
        (w.sum fun i xi => w.sum fun j xj => star xi * (imH χ) i j * xj) := by
      calc (v.sum fun i xi => v.sum fun j xj => star xi * ((χ⁻¹)ᴴ * imH χ * χ⁻¹) i j * xj)
          = star (⇑v) ⬝ᵥ (((χ⁻¹)ᴴ * imH χ * χ⁻¹) *ᵥ ⇑v) := hquad v ((χ⁻¹)ᴴ * imH χ * χ⁻¹)
        _ = star (χ⁻¹ *ᵥ ⇑v) ⬝ᵥ (imH χ *ᵥ (χ⁻¹ *ᵥ ⇑v)) := hEq
        _ = star (⇑w) ⬝ᵥ (imH χ *ᵥ ⇑w) := rfl
        _ = (w.sum fun i xi => w.sum fun j xj => star xi * (imH χ) i j * xj) :=
              (hquad w (imH χ)).symm
    exact lt_of_lt_of_eq (hV.2 hw0) hGoalEq.symm
  refine ⟨h1, h2, ?_⟩
  rw [← h2, hInvH]
  exact hPos

/-- Operator passivity bound `‖W₁^{1/2} T₁‖ ≤ √ζ₁` and dimensionless full-system passivity
`‖a‖² + ‖b‖² ≤ ‖b‖` from `Im_H(-U⁻¹) ⪰ I` (no reciprocity assumed). -/
theorem theorem3_operator_passivity
    {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [CompleteSpace V₂]
    (U₁₂ : V₂ →L[ℂ] V₁) (U₂₂ : V₂ →L[ℂ] V₂)
    (hPass : ∀ v : V₂, ‖U₁₂ v‖ ^ 2 + ‖U₂₂ v‖ ^ 2 ≤ (inner ℂ v (U₂₂ v)).im) :
    ∀ v : V₂, ‖v‖ = 1 → ‖U₁₂ v‖ ^ 2 + ‖U₂₂ v‖ ^ 2 ≤ ‖U₂₂ v‖ := by
  intro v hv
  calc ‖U₁₂ v‖ ^ 2 + ‖U₂₂ v‖ ^ 2
      ≤ (inner ℂ v (U₂₂ v)).im := hPass v
    _ ≤ ‖inner ℂ v (U₂₂ v)‖ := Complex.im_le_norm _
    _ ≤ ‖v‖ * ‖U₂₂ v‖ := norm_inner_le_norm v (U₂₂ v)
    _ = ‖U₂₂ v‖ := by rw [hv, one_mul]

/-- Self-contained nonreciprocal Venkataram–Molesky–Rodriguez singular-value ceiling (Eq. (22)):
proved directly from passivity `‖U₁₂ v‖² + ‖U₂₂ v‖² ≤ ‖U₂₂ v‖`, block factorization
`U₁₂ = M₁ ∘L G₀₁₂ ∘L M₂ ∘L U₂₂`, and codimension subspace intersection (no Lorentz reciprocity
and no external Courant–Fischer axiom required). -/
theorem theorem3_vmr_singular_value_ceiling
    {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [CompleteSpace V₂]
    (U₁₂ : V₂ →L[ℂ] V₁) (U₂₂ : V₂ →L[ℂ] V₂)
    (M₁ : V₁ →L[ℂ] V₁) (G₀₁₂ : V₂ →L[ℂ] V₁) (M₂ : V₂ →L[ℂ] V₂)
    (ζ₁ ζ₂ : ℝ) (hζ₁ : 0 ≤ ζ₁) (hζ₂ : 0 ≤ ζ₂)
    (hM₁ : ‖M₁‖ ≤ Real.sqrt ζ₁) (hM₂ : ‖M₂‖ ≤ Real.sqrt ζ₂)
    (hFac : U₁₂ = M₁ ∘L G₀₁₂ ∘L M₂ ∘L U₂₂)
    (hPass : ∀ v : V₂, ‖U₁₂ v‖ ^ 2 + ‖U₂₂ v‖ ^ 2 ≤ (inner ℂ v (U₂₂ v)).im)
    (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n) (hgAnti : Antitone g)
    (φ : ℕ → V₂)
    (hSchmidt : ∀ (n : ℕ) (w : V₂),
      (∀ k < n, inner ℂ (φ k) w = 0) → ‖G₀₁₂ w‖ ≤ g n * ‖w‖)
    (s : ℕ → ℝ) (hs0 : ∀ n, 0 ≤ s n) (hsAnti : Antitone s)
    (u : ℕ → V₂) (hu : Orthonormal ℂ u)
    (huNorm : ∀ (n : ℕ) (c : Fin (n + 1) → ℂ),
      ‖U₁₂ (∑ k : Fin (n + 1), c k • u k.val)‖ ≥
        s n * ‖∑ k : Fin (n + 1), c k • u k.val‖)
    (hSumVMR : Summable (fun n => vmrChannelBound (ζ₁ * ζ₂ * g n ^ 2))) :
    (∀ n : ℕ, 4 * s n ^ 2 ≤ vmrChannelBound (ζ₁ * ζ₂ * g n ^ 2)) ∧
    (Summable (fun n => 4 * s n ^ 2)) ∧
    (∑' n, 4 * s n ^ 2 ≤ ∑' n, vmrChannelBound (ζ₁ * ζ₂ * g n ^ 2)) := by
  have _ := hgAnti
  have _ := hsAnti
  have hBound : ∀ n : ℕ, 4 * s n ^ 2 ≤ vmrChannelBound (ζ₁ * ζ₂ * g n ^ 2) := by
    intro n
    let L : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
      { toFun := fun c k =>
          inner ℂ (φ k.val) (M₂ (U₂₂ (∑ j : Fin (n + 1), c j • u j.val)))
        map_add' := fun c₁ c₂ => by
          ext k
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add, inner_add_right]
        map_smul' := fun a c => by
          ext k
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul,
            inner_smul_right, RingHom.id_apply] }
    have hc_ex : ∃ c : Fin (n + 1) → ℂ, c ≠ 0 ∧ L c = 0 := by
      by_contra hAll
      push Not at hAll
      have hInj : Function.Injective L := by
        intro c₁ c₂ hEq
        by_contra hNe
        have hSub : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hNe
        exact hAll (c₁ - c₂) hSub (by rw [map_sub, hEq, sub_self])
      have hLe := LinearMap.finrank_le_finrank_of_injective hInj
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hLe
      omega
    rcases hc_ex with ⟨c, hc0, hLc⟩
    set x : V₂ := ∑ j : Fin (n + 1), c j • u j.val
    have hx0 : x ≠ 0 := by
      intro hx
      have ⟨j, hj⟩ : ∃ j : Fin (n + 1), c j ≠ 0 := Function.ne_iff.mp hc0
      have h0 : inner ℂ (u j.val) x = 0 := by rw [hx, inner_zero_right]
      have h1 : inner ℂ (u j.val) x = c j * inner ℂ (u j.val) (u j.val) := by
        simp only [x, inner_sum, inner_smul_right]
        rw [Finset.sum_eq_single j]
        · intro i _ hij
          have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
          rw [hu.2 hne, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ j) hmem
      rw [h1] at h0
      rcases mul_eq_zero.mp h0 with hcj | hu0
      · exact hj hcj
      · have huz : u j.val = 0 := inner_self_eq_zero.mp hu0
        have hnorm := hu.1 j.val
        rw [huz, norm_zero] at hnorm
        exact zero_ne_one hnorm
    have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set α : ℂ := ((‖x‖⁻¹ : ℝ) : ℂ)
    set v : V₂ := α • x
    have hα_norm : ‖α‖ = ‖x‖⁻¹ := by
      simp only [α, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx_pos)]
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, hα_norm, inv_mul_cancel₀ hnx_pos.ne']
    have hsn_le : s n ≤ ‖U₁₂ v‖ := by
      have hx_ge := huNorm n c
      have hU : ‖U₁₂ v‖ = ‖x‖⁻¹ * ‖U₁₂ x‖ := by
        change ‖U₁₂ (α • x)‖ = ‖x‖⁻¹ * ‖U₁₂ x‖
        rw [map_smul, norm_smul, hα_norm]
      rw [hU]
      calc s n = ‖x‖⁻¹ * (s n * ‖x‖) := by
            rw [mul_comm (s n) ‖x‖, ← mul_assoc, inv_mul_cancel₀ hnx_pos.ne', one_mul]
        _ ≤ ‖x‖⁻¹ * ‖U₁₂ x‖ := mul_le_mul_of_nonneg_left hx_ge (inv_nonneg.mpr hnx_pos.le)
    have hOrth : ∀ k < n, inner ℂ (φ k) (M₂ (U₂₂ v)) = 0 := by
      intro k hk
      change inner ℂ (φ k) (M₂ (U₂₂ (α • x))) = 0
      rw [map_smul, map_smul, inner_smul_right]
      have hLk : L c ⟨k, hk⟩ = 0 := congrFun hLc ⟨k, hk⟩
      change inner ℂ (φ k) (M₂ (U₂₂ x)) = 0 at hLk
      rw [hLk, mul_zero]
    set a : ℝ := ‖U₁₂ v‖
    set b : ℝ := ‖U₂₂ v‖
    set κ : ℝ := Real.sqrt (ζ₁ * ζ₂) * g n
    have ha0 : 0 ≤ a := norm_nonneg _
    have hb0 : 0 ≤ b := norm_nonneg _
    have hκ_sq : κ ^ 2 = ζ₁ * ζ₂ * g n ^ 2 := by
      dsimp only [κ]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hζ₁ hζ₂)]
    have ha_le : a ≤ κ * b := by
      have hU12v : U₁₂ v = M₁ (G₀₁₂ (M₂ (U₂₂ v))) := by
        rw [hFac]
        rfl
      have h1 : ‖M₁ (G₀₁₂ (M₂ (U₂₂ v)))‖ ≤ ‖M₁‖ * ‖G₀₁₂ (M₂ (U₂₂ v))‖ :=
        M₁.le_opNorm _
      have h2 : ‖G₀₁₂ (M₂ (U₂₂ v))‖ ≤ g n * ‖M₂ (U₂₂ v)‖ :=
        hSchmidt n (M₂ (U₂₂ v)) hOrth
      have h3 : ‖M₂ (U₂₂ v)‖ ≤ ‖M₂‖ * ‖U₂₂ v‖ :=
        M₂.le_opNorm _
      have h4 : ‖M₂ (U₂₂ v)‖ ≤ Real.sqrt ζ₂ * b :=
        h3.trans (mul_le_mul_of_nonneg_right hM₂ hb0)
      have h5 : ‖G₀₁₂ (M₂ (U₂₂ v))‖ ≤ g n * (Real.sqrt ζ₂ * b) :=
        h2.trans (mul_le_mul_of_nonneg_left h4 (hg0 n))
      have h6 : ‖M₁ (G₀₁₂ (M₂ (U₂₂ v)))‖ ≤ Real.sqrt ζ₁ * (g n * (Real.sqrt ζ₂ * b)) := by
        calc ‖M₁ (G₀₁₂ (M₂ (U₂₂ v)))‖
            ≤ ‖M₁‖ * ‖G₀₁₂ (M₂ (U₂₂ v))‖ := h1
          _ ≤ Real.sqrt ζ₁ * ‖G₀₁₂ (M₂ (U₂₂ v))‖ :=
              mul_le_mul_of_nonneg_right hM₁ (norm_nonneg _)
          _ ≤ Real.sqrt ζ₁ * (g n * (Real.sqrt ζ₂ * b)) :=
              mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg _)
      calc a = ‖M₁ (G₀₁₂ (M₂ (U₂₂ v)))‖ := by rw [← hU12v]
        _ ≤ Real.sqrt ζ₁ * (g n * (Real.sqrt ζ₂ * b)) := h6
        _ = (Real.sqrt ζ₁ * Real.sqrt ζ₂) * g n * b := by ring
        _ = Real.sqrt (ζ₁ * ζ₂) * g n * b := by rw [← Real.sqrt_mul hζ₁]
        _ = κ * b := rfl
    have hab : a ^ 2 + b ^ 2 ≤ b := theorem3_operator_passivity U₁₂ U₂₂ hPass v hv_norm
    have h4a : 4 * a ^ 2 ≤ vmrChannelBound (κ ^ 2) := by
      unfold vmrChannelBound
      split_ifs with hκ1
      · nlinarith [sq_nonneg (2 * b - 1)]
      · push Not at hκ1
        rcases eq_or_lt_of_le hb0 with hb_eq | hb_pos
        · rw [← hb_eq, mul_zero] at ha_le
          have ha_eq : a = 0 := le_antisymm ha_le ha0
          have h0 : 4 * a ^ 2 = 0 := by rw [ha_eq]; ring
          rw [h0]
          positivity
        · set r := a / b
          have hr0 : 0 ≤ r := div_nonneg ha0 hb0
          have hr_le : r ≤ κ := (div_le_iff₀ hb_pos).mpr ha_le
          have hr_sq_le : r ^ 2 ≤ κ ^ 2 := by nlinarith
          have h1r_pos : 0 < 1 + r ^ 2 := by positivity
          have h1κ_pos : 0 < 1 + κ ^ 2 := by positivity
          have hb_le : b ≤ 1 / (1 + r ^ 2) := by
            rw [le_div_iff₀ h1r_pos]
            have hrb : r * b = a := div_mul_cancel₀ a hb_pos.ne'
            have h_ineq : b * (1 + r ^ 2) * b ≤ 1 * b := by
              calc b * (1 + r ^ 2) * b
                  = (r * b) ^ 2 + b ^ 2 := by ring
                _ = a ^ 2 + b ^ 2 := by rw [hrb]
                _ ≤ b := hab
                _ = 1 * b := (one_mul b).symm
            exact le_of_mul_le_mul_right h_ineq hb_pos
          have h4a_r : 4 * a ^ 2 ≤ 4 * r ^ 2 / (1 + r ^ 2) ^ 2 := by
            have hrb : a = r * b := (div_mul_cancel₀ a hb_pos.ne').symm
            have hb1 : b * (1 + r ^ 2) ≤ 1 := (le_div_iff₀ h1r_pos).mp hb_le
            have hb1_sq : (b * (1 + r ^ 2)) ^ 2 ≤ 1 := by
              nlinarith [mul_nonneg hb0 h1r_pos.le]
            rw [le_div_iff₀ (sq_pos_of_pos h1r_pos)]
            calc 4 * a ^ 2 * (1 + r ^ 2) ^ 2
                = 4 * r ^ 2 * (b * (1 + r ^ 2)) ^ 2 := by rw [hrb]; ring
              _ ≤ 4 * r ^ 2 * 1 :=
                  mul_le_mul_of_nonneg_left hb1_sq (by positivity)
              _ = 4 * r ^ 2 := mul_one _
          have hr_mono : 4 * r ^ 2 / (1 + r ^ 2) ^ 2 ≤ 4 * κ ^ 2 / (1 + κ ^ 2) ^ 2 := by
            rw [div_le_div_iff₀ (sq_pos_of_pos h1r_pos) (sq_pos_of_pos h1κ_pos)]
            have hdiff : 4 * κ ^ 2 * (1 + r ^ 2) ^ 2 - 4 * r ^ 2 * (1 + κ ^ 2) ^ 2 =
                4 * (κ ^ 2 - r ^ 2) * (1 - κ ^ 2 * r ^ 2) := by ring
            have hprod_le : κ ^ 2 * r ^ 2 ≤ 1 := by nlinarith [sq_nonneg r, sq_nonneg κ]
            have hnonneg : 0 ≤ 4 * (κ ^ 2 - r ^ 2) * (1 - κ ^ 2 * r ^ 2) :=
              mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hr_sq_le))
                (sub_nonneg.mpr hprod_le)
            linarith
          exact h4a_r.trans hr_mono
    have hsn_sq : 4 * s n ^ 2 ≤ 4 * a ^ 2 := by nlinarith [hs0 n, hsn_le]
    rw [← hκ_sq]
    exact hsn_sq.trans h4a
  have hSumS : Summable (fun n => 4 * s n ^ 2) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hBound hSumVMR
  exact ⟨hBound, hSumS, Summable.tsum_le_tsum hBound hSumS hSumVMR⟩

/-- Theorem 3(1) Magnetized-Drude exact eigenvalues `ζ_±(ω, ω_c)` and `ε_∞` dichotomy (Eq. (23)):
exact `B₀`-invariance for `ε_∞ = 1` versus lattice-cyclotron unscreening for `ε_∞ > 1`. -/
theorem theorem3_drude_zeta_dichotomy (εinf ωp γ ω ωc : ℝ)
    (hεinf : 1 ≤ εinf) (hωp : 0 < ωp) (hγ : 0 < γ) (hω : 0 < ω) :
    (∀ s : ℝ,
      let χs := drudeEps 1 εinf ωp γ ω ωc s - 1
      0 < χs.im ∧ ‖χs‖ ^ 2 / χs.im = drudeZeta εinf ωp γ ω ωc s) ∧
    (drudeZeta εinf ωp γ ω ωc 0 ≤
      max (drudeZeta εinf ωp γ ω ωc 1) (drudeZeta εinf ωp γ ω ωc (-1))) ∧
    (∀ s : ℝ, drudeZeta 1 ωp γ ω ωc s = ωp ^ 2 / (ω * γ)) ∧
    (1 < εinf → ωc ≠ 0 →
      let ω₀ := ωp / Real.sqrt (εinf - 1)
      drudeZeta εinf ωp γ ω₀ 0 0 <
        max (drudeZeta εinf ωp γ ω₀ ωc 1) (drudeZeta εinf ωp γ ω₀ ωc (-1))) := by
  have _ := hεinf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    dsimp only
    set u : ℝ := ω + s * ωc
    set den : ℝ := u ^ 2 + γ ^ 2
    have hden : 0 < den := by positivity
    have hωden : ω * den ≠ 0 := mul_ne_zero hω.ne' hden.ne'
    set D : ℂ := (u : ℂ) + Complex.I * (γ : ℂ)
    have hD_ne : D ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [D, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul,
        zero_add, Complex.zero_im] at him
      linarith
    have hωD_ne : (ω : ℂ) * D ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hω.ne') hD_ne
    set a : ℝ := (εinf - 1) - ωp ^ 2 * u / (ω * den)
    set b : ℝ := ωp ^ 2 * γ / (ω * den)
    have hχs : drudeEps 1 εinf ωp γ ω ωc s - 1 = (a : ℂ) + Complex.I * (b : ℂ) := by
      apply mul_right_cancel₀ hωD_ne
      have hL : (drudeEps 1 εinf ωp γ ω ωc s - 1) * ((ω : ℂ) * D) =
          ((εinf : ℂ) - 1) * ((ω : ℂ) * D) - ((ωp ^ 2 : ℝ) : ℂ) := by
        unfold drudeEps
        rw [Complex.ofReal_one, one_mul, sub_mul, sub_mul, div_mul_cancel₀ _ hωD_ne]
        ring
      rw [hL]
      apply Complex.ext
      · simp only [D, Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
          Complex.add_im, Complex.mul_im, Complex.sub_im, zero_mul, mul_zero, one_mul,
          sub_zero, zero_add, add_zero]
        dsimp only [a, b]
        have hden_eq : u ^ 2 + γ ^ 2 = den := rfl
        calc (εinf - 1) * (ω * u) - ωp ^ 2
            = (εinf - 1) * (ω * u) - ωp ^ 2 * ((ω * den) / (ω * den)) := by
                rw [div_self hωden, mul_one]
          _ = (εinf - 1) * (ω * u) - ωp ^ 2 * ((ω * (u ^ 2 + γ ^ 2)) / (ω * den)) := by
                rw [hden_eq]
          _ = ((εinf - 1) - ωp ^ 2 * u / (ω * den)) * (ω * u) -
              (ωp ^ 2 * γ / (ω * den)) * (ω * γ) := by ring
      · simp only [D, Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
          Complex.add_re, Complex.mul_re, Complex.sub_re, zero_mul, mul_zero, one_mul,
          sub_zero, zero_add, add_zero]
        dsimp only [a, b]
        ring
    have hre : (drudeEps 1 εinf ωp γ ω ωc s - 1).re = a := by
      rw [hχs]
      simp
    have him : (drudeEps 1 εinf ωp γ ω ωc s - 1).im = b := by
      rw [hχs]
      simp
    have hb_pos : 0 < b := by
      dsimp only [b]
      positivity
    refine ⟨by rw [him]; exact hb_pos, ?_⟩
    have hNormSq : ‖drudeEps 1 εinf ωp γ ω ωc s - 1‖ ^ 2 = a * a + b * b := by
      rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _),
        Complex.normSq_apply, hre, him]
    rw [hNormSq, him, div_eq_iff hb_pos.ne']
    have ha_mul : a * (ω * den) = (εinf - 1) * ω * den - ωp ^ 2 * u := by
      dsimp only [a]
      rw [sub_mul, div_mul_cancel₀ _ hωden]
      ring
    have hb_mul : b * (ω * den) = ωp ^ 2 * γ := by
      dsimp only [b]
      exact div_mul_cancel₀ _ hωden
    have hZ_mul : drudeZeta εinf ωp γ ω ωc s * (ω * γ) * ωp ^ 2 =
        (ωp ^ 2 - (εinf - 1) * ω * u) ^ 2 + ((εinf - 1) * ω * γ) ^ 2 := by
      unfold drudeZeta
      have h1 : ω * γ ≠ 0 := mul_ne_zero hω.ne' hγ.ne'
      have h2 : ωp ^ 2 ≠ 0 := pow_ne_zero 2 hωp.ne'
      calc (ωp ^ 2 / (ω * γ)) *
            ((1 - (εinf - 1) * ω * u / ωp ^ 2) ^ 2 + ((εinf - 1) * ω * γ / ωp ^ 2) ^ 2) *
            (ω * γ) * ωp ^ 2
          = (ωp ^ 2 / (ω * γ) * (ω * γ)) * ωp ^ 2 *
            ((1 - (εinf - 1) * ω * u / ωp ^ 2) ^ 2 + ((εinf - 1) * ω * γ / ωp ^ 2) ^ 2) := by
              ring
        _ = ((1 - (εinf - 1) * ω * u / ωp ^ 2) * ωp ^ 2) ^ 2 +
            (((εinf - 1) * ω * γ / ωp ^ 2) * ωp ^ 2) ^ 2 := by
              rw [div_mul_cancel₀ _ h1]
              ring
        _ = (ωp ^ 2 - (εinf - 1) * ω * u) ^ 2 + ((εinf - 1) * ω * γ) ^ 2 := by
            rw [sub_mul, one_mul, div_mul_cancel₀ _ h2, div_mul_cancel₀ _ h2]
    apply mul_right_cancel₀ (pow_ne_zero 2 hωden)
    calc (a * a + b * b) * (ω * den) ^ 2
        = (a * (ω * den)) ^ 2 + (b * (ω * den)) ^ 2 := by ring
      _ = ((εinf - 1) * ω * den - ωp ^ 2 * u) ^ 2 + (ωp ^ 2 * γ) ^ 2 := by
          rw [ha_mul, hb_mul]
      _ = den * ((ωp ^ 2 - (εinf - 1) * ω * u) ^ 2 + ((εinf - 1) * ω * γ) ^ 2) := by
          dsimp only [den]
          ring
      _ = den * (drudeZeta εinf ωp γ ω ωc s * (ω * γ) * ωp ^ 2) := by
          rw [← hZ_mul]
      _ = drudeZeta εinf ωp γ ω ωc s * (ωp ^ 2 * γ) * (ω * den) := by ring
      _ = drudeZeta εinf ωp γ ω ωc s * (b * (ω * den)) * (ω * den) := by
          rw [← hb_mul]
      _ = drudeZeta εinf ωp γ ω ωc s * b * (ω * den) ^ 2 := by ring
  · have hAvg : drudeZeta εinf ωp γ ω ωc 1 + drudeZeta εinf ωp γ ω ωc (-1) -
        2 * drudeZeta εinf ωp γ ω ωc 0 =
        2 * (ωp ^ 2 / (ω * γ)) * ((εinf - 1) * ω * ωc / ωp ^ 2) ^ 2 := by
      unfold drudeZeta
      ring
    have hNonneg : 0 ≤ 2 * (ωp ^ 2 / (ω * γ)) * ((εinf - 1) * ω * ωc / ωp ^ 2) ^ 2 := by
      positivity
    linarith [le_max_left (drudeZeta εinf ωp γ ω ωc 1) (drudeZeta εinf ωp γ ω ωc (-1)),
      le_max_right (drudeZeta εinf ωp γ ω ωc 1) (drudeZeta εinf ωp γ ω ωc (-1))]
  · intro s
    unfold drudeZeta
    ring
  · intro hε hωc
    dsimp only
    set ω₀ : ℝ := ωp / Real.sqrt (εinf - 1)
    have hε' : 0 < εinf - 1 := sub_pos.mpr hε
    have hω₀ : 0 < ω₀ := div_pos hωp (Real.sqrt_pos.mpr hε')
    have hAvg : drudeZeta εinf ωp γ ω₀ ωc 1 + drudeZeta εinf ωp γ ω₀ ωc (-1) -
        2 * drudeZeta εinf ωp γ ω₀ 0 0 =
        2 * (ωp ^ 2 / (ω₀ * γ)) * ((εinf - 1) * ω₀ * ωc / ωp ^ 2) ^ 2 := by
      unfold drudeZeta
      ring
    have hB_ne : (εinf - 1) * ω₀ * ωc / ωp ^ 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero hε'.ne' hω₀.ne') hωc) (pow_ne_zero 2 hωp.ne')
    have hPos : 0 < 2 * (ωp ^ 2 / (ω₀ * γ)) * ((εinf - 1) * ω₀ * ωc / ωp ^ 2) ^ 2 :=
      mul_pos (mul_pos (by norm_num) (div_pos (sq_pos_of_pos hωp) (mul_pos hω₀ hγ)))
        (sq_pos_of_ne_zero hB_ne)
    linarith [le_max_left (drudeZeta εinf ωp γ ω₀ ωc 1) (drudeZeta εinf ωp γ ω₀ ωc (-1)),
      le_max_right (drudeZeta εinf ωp γ ω₀ ωc 1) (drudeZeta εinf ωp γ ω₀ ωc (-1))]

/-! ## Theorem 3(2): Exact 2-Body Open-Vacuum Enclosure & `O(k₀² d²)` Collapse -/

/-- Theorem 3(2) (Eq. (24)): Exact two-body open-vacuum enclosure from nonreciprocal
many-body nodal conservation (Zhu–Guo–Fan 2018; Guo–Fan 2020), closed-cavity symmetry,
and `O(k₀² d²)` near-field asymmetry collapse. -/
theorem theorem3_two_body_enclosure
    (τ12 τ21 τ10 τ01 τ20 τ02 : ℝ)
    (h0 : 0 ≤ τ12 ∧ 0 ≤ τ21 ∧ 0 ≤ τ10 ∧ 0 ≤ τ01 ∧ 0 ≤ τ20 ∧ 0 ≤ τ02)
    (hNode1 : τ12 + τ10 = τ21 + τ01)
    (hNode2 : τ21 + τ20 = τ12 + τ02) :
    (-min τ10 τ02 ≤ τ12 - τ21 ∧ τ12 - τ21 ≤ min τ01 τ20) ∧
    (τ10 = 0 → τ01 = 0 → τ12 = τ21) ∧
    (∀ (c₁ C A d k₀ : ℝ), 0 < c₁ → 0 ≤ C → 0 < A → 0 < d → 0 ≤ k₀ →
      c₁ * A / d ^ 2 ≤ τ12 → max τ01 τ10 ≤ C * k₀ ^ 2 * A →
      |τ12 - τ21| / τ12 ≤ (C / c₁) * k₀ ^ 2 * d ^ 2) := by
  rcases h0 with ⟨_, _, h10, h01, h20, h02⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact neg_le.mpr (le_min (by linarith) (by linarith))
  · exact le_min (by linarith) (by linarith)
  · intro h1 h2
    linarith
  · intro c₁ C A d k₀ hc₁ hC hA hd hk₀ hτ12 hMax
    have hAbs : |τ12 - τ21| ≤ C * k₀ ^ 2 * A := by
      rw [abs_le]
      have h01_le : τ01 ≤ C * k₀ ^ 2 * A := (le_max_left τ01 τ10).trans hMax
      have h10_le : τ10 ≤ C * k₀ ^ 2 * A := (le_max_right τ01 τ10).trans hMax
      constructor <;> linarith
    have hτ12_pos : 0 < τ12 := lt_of_lt_of_le (by positivity) hτ12
    rw [div_le_iff₀ hτ12_pos]
    have h_rhs : C * k₀ ^ 2 * A = (C / c₁) * k₀ ^ 2 * d ^ 2 * (c₁ * A / d ^ 2) := by
      have hc1 : c₁ ≠ 0 := hc₁.ne'
      have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd.ne'
      calc C * k₀ ^ 2 * A
          = (C * k₀ ^ 2 * A) * (c₁ / c₁) * (d ^ 2 / d ^ 2) := by
              rw [div_self hc1, div_self hd2, mul_one, mul_one]
        _ = (C / c₁) * k₀ ^ 2 * d ^ 2 * (c₁ * A / d ^ 2) := by ring
    calc |τ12 - τ21|
        ≤ C * k₀ ^ 2 * A := hAbs
      _ = (C / c₁) * k₀ ^ 2 * d ^ 2 * (c₁ * A / d ^ 2) := h_rhs
      _ ≤ (C / c₁) * k₀ ^ 2 * d ^ 2 * τ12 :=
          mul_le_mul_of_nonneg_left hτ12 (by positivity)

end NonreciprocalMaxwell

end
