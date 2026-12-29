-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NonreciprocalMaxwell.Defs

/-!
# Theorem 1 Core (`thm:master` Part I): Pointwise Constitutive Properties,
Dual Singular-Safe Bilinear Bounds, Douglas Factorization, and Paired-Bloch Slabs
-/

@[expose] public section

namespace NonreciprocalMaxwell

open scoped BigOperators Matrix ComplexOrder ENNReal
open MeasureTheory

/-! ## Private Algebraic & Matrix Helpers -/

private lemma J6_transpose : J6ᵀ = J6 := by
  simp [J6]

private lemma J6_conjTranspose : J6ᴴ = J6 := by
  rw [J6, Matrix.diagonal_conjTranspose]
  congr 1
  ext i
  fin_cases i <;> simp

private lemma J6_mul_J6 : J6 * J6 = 1 := by
  ext i j
  rw [J6, Matrix.diagonal_mul_diagonal]
  by_cases h : i = j
  · subst h
    fin_cases i <;> simp [Matrix.diagonal]
  · simp [Matrix.diagonal, h]

private lemma transposedMedium_transposedMedium (M : Matrix (Fin 6) (Fin 6) ℂ) :
    transposedMedium (transposedMedium M) = M := by
  simp only [transposedMedium, Matrix.transpose_mul, J6_transpose, Matrix.transpose_transpose]
  calc J6 * (J6 * (M * J6)) * J6
      = (J6 * J6) * M * (J6 * J6) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [J6_mul_J6, Matrix.one_mul, Matrix.mul_one]

private lemma one_div_two_I : (1 : ℂ) / (2 * Complex.I) = -(Complex.I / 2) := by
  rw [div_eq_iff (by norm_num [Complex.I_ne_zero])]
  apply Complex.ext <;> simp

private lemma imH_isHermitian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (imH M).IsHermitian := by
  rw [Matrix.IsHermitian, imH, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose]
  have hI : star ((1 : ℂ) / (2 * Complex.I)) = -((1 : ℂ) / (2 * Complex.I)) := by
    rw [one_div_two_I]
    apply Complex.ext <;> simp
    norm_num
  rw [hI, neg_smul, ← smul_neg, neg_sub]

private lemma imH_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    imH Mᵀ = (imH M)ᵀ := by
  ext i j
  simp [imH, Matrix.conjTranspose_apply, Matrix.transpose_apply]

private lemma imH_transposedMedium (M : Matrix (Fin 6) (Fin 6) ℂ) :
    imH (transposedMedium M) = J6 * (imH M)ᵀ * J6 := by
  rw [← imH_transpose]
  simp only [transposedMedium, imH, Matrix.conjTranspose_mul, J6_conjTranspose,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

private lemma hermitian_quad_conj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (x y : Fin n → ℂ) :
    star (star x ⬝ᵥ A *ᵥ y) = star y ⬝ᵥ A *ᵥ x := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij : star (A i j) = A j i := by
    have := congrFun (congrFun hA.eq j) i
    simpa [Matrix.conjTranspose_apply] using this
  rw [hij]
  ring

private lemma hermitian_quad_im_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (x : Fin n → ℂ) :
    (star x ⬝ᵥ A *ᵥ x).im = 0 := by
  have hstar := hermitian_quad_conj hA x x
  have him := congrArg Complex.im hstar
  simp at him
  linarith

private lemma dotProduct_star_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    star x ⬝ᵥ Aᵀ *ᵥ x = star (star x) ⬝ᵥ A *ᵥ (star x) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma dotProduct_star_J6_mul_J6 (A : Matrix (Fin 6) (Fin 6) ℂ) (x : Fin 6 → ℂ) :
    star x ⬝ᵥ (J6 * A * J6) *ᵥ x = star (J6 *ᵥ x) ⬝ᵥ A *ᵥ (J6 *ᵥ x) := by
  have h1 : ∀ y : Fin 6 → ℂ, star x ⬝ᵥ J6 *ᵥ y = star (J6 *ᵥ x) ⬝ᵥ y := by
    intro y
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hJ : star (J6 j i) = J6 i j := by
      have := congrFun (congrFun J6_conjTranspose i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hJ]
    ring
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]

private lemma dissipQuad_transposedMedium (M : Matrix (Fin 6) (Fin 6) ℂ) (ψ : Fin 6 → ℂ) :
    dissipQuad (transposedMedium M) ψ = dissipQuad M (star (J6 *ᵥ ψ)) := by
  simp only [dissipQuad, imH_transposedMedium, dotProduct_star_J6_mul_J6, dotProduct_star_transpose]

private lemma dissipQuad_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsPassiveMatrix M) (ψ : Fin n → ℂ) : 0 ≤ dissipQuad M ψ := by
  have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 ψ
  exact (Complex.le_def.mp h0).1

/-! ## Section 2 & Theorem 1: Pointwise Constitutive Properties and Transpose Invariance -/

/-- Transposition `ℳ̃ = J₆ ℳᵀ J₆` preserves passivity `Im_H(ℳ) ⪰ 0`. -/
theorem transposedMedium_isPassive (M : Matrix (Fin 6) (Fin 6) ℂ)
    (hM : IsPassiveMatrix M) : IsPassiveMatrix (transposedMedium M) := by
  rw [IsPassiveMatrix, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨imH_isHermitian (transposedMedium M), fun x => ?_⟩
  rw [imH_transposedMedium, dotProduct_star_J6_mul_J6, dotProduct_star_transpose]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (star (J6 *ᵥ x))

/-- Transposition reverses the nonreciprocity tensor: `𝒩(ℳ̃) = -𝒩(ℳ)`. -/
theorem nonrecTensor_transposedMedium (M : Matrix (Fin 6) (Fin 6) ℂ) :
    nonrecTensor (transposedMedium M) = -nonrecTensor M := by
  simp only [nonrecTensor, transposedMedium, Matrix.transpose_mul, J6_transpose,
    Matrix.transpose_transpose]
  have h1 : J6 * (J6 * Mᵀ * J6) = Mᵀ * J6 := by
    calc J6 * (J6 * Mᵀ * J6)
        = (J6 * J6) * (Mᵀ * J6) := by simp only [Matrix.mul_assoc]
      _ = Mᵀ * J6 := by rw [J6_mul_J6, Matrix.one_mul]
  have h2 : J6 * (M * J6) * J6 = J6 * M := by
    calc J6 * (M * J6) * J6
        = (J6 * M) * (J6 * J6) := by simp only [Matrix.mul_assoc]
      _ = J6 * M := by rw [J6_mul_J6, Matrix.mul_one]
  rw [h1, h2, neg_sub]

/-! ## Private Helpers for Transpose Invariance of `Γ_NR` -/

private lemma tendsto_div_add_two (δ : ℝ) :
    Filter.Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (|δ| / ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have h1 : |δ| / ε < (n : ℝ) + 2 := by linarith
  have h2 := (div_lt_iff₀ hε).mp h1
  linarith

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_finset_prod' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_det_of_continuous_entries (F : ℝ → Matrix (Fin 6) (Fin 6) ℂ)
    (hF : ∀ i j, Continuous (fun r => F r i j)) :
    Continuous (fun r => (F r).det) := by
  simp_rw [Matrix.det_apply]
  refine continuous_finset_sum' _ _ fun σ _ => Continuous.const_smul ?_ _
  exact continuous_finset_prod' _ _ fun i _ => hF (σ i) i

private lemma continuous_entries_mul (F G : ℝ → Matrix (Fin 6) (Fin 6) ℂ)
    (hF : ∀ i j, Continuous (fun r => F r i j))
    (hG : ∀ i j, Continuous (fun r => G r i j)) :
    ∀ i j, Continuous (fun r => (F r * G r) i j) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact continuous_finset_sum' _ _ fun k _ => (hF i k).mul (hG k j)

private lemma exists_pos_det_add_smul_ne_zero (A : Matrix (Fin 6) (Fin 6) ℂ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℝ, 0 < r → r < δ → (A + (r : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)).det ≠ 0 := by
  let f : Equiv.Perm (Fin 6) → Fin 6 → Polynomial ℂ := fun σ i =>
    if σ i = i then Polynomial.X + Polynomial.C (A (σ i) i)
    else Polynomial.C (A (σ i) i)
  let p : Polynomial ℂ :=
    ∑ σ : Equiv.Perm (Fin 6),
      Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 6, f σ i
  have hp_eval : ∀ z : ℂ, p.eval z = (A + z • (1 : Matrix (Fin 6) (Fin 6) ℂ)).det := by
    intro z
    rw [Matrix.det_apply]
    change Polynomial.evalRingHom z p = _
    simp only [p, map_sum, map_mul, map_prod, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [f, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with h
    · simp [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, add_comm]
    · simp [Polynomial.eval_C]
  have hdeg_prod_le : ∀ (s : Finset (Fin 6)) (g : Fin 6 → Polynomial ℂ),
      (∏ i ∈ s, g i).natDegree ≤ ∑ i ∈ s, (g i).natDegree := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left ih _)
  have hp_coeff : p.coeff 6 = 1 := by
    change Polynomial.lcoeff ℂ 6 p = 1
    simp only [p, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 6))]
    · have h1 : ∀ i : Fin 6, f 1 i = Polynomial.X + Polynomial.C (A i i) := fun i => by
        simp [f]
      have hmon : (∏ i : Fin 6, f 1 i).Monic := by
        simp_rw [h1, Fin.prod_univ_six]
        exact (((((Polynomial.monic_X_add_C _).mul (Polynomial.monic_X_add_C _)).mul
          (Polynomial.monic_X_add_C _)).mul (Polynomial.monic_X_add_C _)).mul
          (Polynomial.monic_X_add_C _)).mul (Polynomial.monic_X_add_C _)
      have hdeg : (∏ i : Fin 6, f 1 i).natDegree = 6 := by
        have hstep : ∀ (q : Polynomial ℂ) (c : ℂ), q.Monic →
            (q * (Polynomial.X + Polynomial.C c)).natDegree = q.natDegree + 1 := by
          intro q c hq
          rw [Polynomial.natDegree_mul hq.ne_zero (Polynomial.monic_X_add_C c).ne_zero,
            Polynomial.natDegree_X_add_C]
        simp_rw [h1, Fin.prod_univ_six]
        have m0 := Polynomial.monic_X_add_C (A 0 0)
        have m1 := m0.mul (Polynomial.monic_X_add_C (A 1 1))
        have m2 := m1.mul (Polynomial.monic_X_add_C (A 2 2))
        have m3 := m2.mul (Polynomial.monic_X_add_C (A 3 3))
        have m4 := m3.mul (Polynomial.monic_X_add_C (A 4 4))
        rw [hstep _ _ m4, hstep _ _ m3, hstep _ _ m2, hstep _ _ m1, hstep _ _ m0,
          Polynomial.natDegree_X_add_C]
      have hc : (∏ i : Fin 6, f 1 i).coeff 6 = 1 :=
        Eq.trans (congrArg (∏ i : Fin 6, f 1 i).coeff hdeg.symm) hmon.leadingCoeff
      simp [hc]
    · intro σ _ hσ
      have hex : ∃ j : Fin 6, σ j ≠ j := by
        by_contra hall
        push Not at hall
        exact hσ (Equiv.ext hall)
      obtain ⟨j, hj⟩ := hex
      have hdeg_lt : (∏ i : Fin 6, f σ i).natDegree < 6 := by
        calc (∏ i : Fin 6, f σ i).natDegree
            ≤ ∑ i : Fin 6, (f σ i).natDegree := hdeg_prod_le Finset.univ (f σ)
          _ < ∑ _i : Fin 6, (1 : ℕ) := by
              refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
              · simp only [f]
                split_ifs
                · simp
                · simp
              · simp only [f, hj, ite_false, Polynomial.natDegree_C]
                omega
          _ = 6 := by simp
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hp_ne : p ≠ 0 := by
    intro h
    rw [h, Polynomial.coeff_zero] at hp_coeff
    exact zero_ne_one hp_coeff
  let S : Finset ℝ :=
    (p.roots.toFinset.filter (fun z : ℂ => z ≠ 0)).image (fun z : ℂ => ‖z‖)
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS, ?_, fun r hr0 hrδ hdet => ?_⟩
    · obtain ⟨z, hz, hzr⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
      rw [← hzr]
      exact norm_pos_iff.mpr (Finset.mem_filter.mp hz).2
    · have hroot : (r : ℂ) ∈ p.roots := (Polynomial.mem_roots hp_ne).mpr (by
        rw [Polynomial.IsRoot, hp_eval]; exact hdet)
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)
      have hmem : r ∈ S := by
        refine Finset.mem_image.mpr ⟨(r : ℂ), ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hroot, hr_ne⟩
        · simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      exact not_lt_of_ge (Finset.min'_le S r hmem) hrδ
  · refine ⟨1, zero_lt_one, fun r hr0 _ hdet => ?_⟩
    have hroot : (r : ℂ) ∈ p.roots := (Polynomial.mem_roots hp_ne).mpr (by
      rw [Polynomial.IsRoot, hp_eval]; exact hdet)
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)
    have hmem : r ∈ S := by
      refine Finset.mem_image.mpr ⟨(r : ℂ), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hroot, hr_ne⟩
      · simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact hS ⟨r, hmem⟩

private lemma det_sub_mul_comm (μ : ℂ) (U V : Matrix (Fin 6) (Fin 6) ℂ) :
    (μ • (1 : Matrix (Fin 6) (Fin 6) ℂ) - U * V).det =
      (μ • (1 : Matrix (Fin 6) (Fin 6) ℂ) - V * U).det := by
  obtain ⟨δ, hδ, hne⟩ := exists_pos_det_add_smul_ne_zero U
  let r : ℕ → ℝ := fun n => δ / ((n : ℝ) + 2)
  have hr_tend : Filter.Tendsto r Filter.atTop (nhds 0) := tendsto_div_add_two δ
  let Uf : ℝ → Matrix (Fin 6) (Fin 6) ℂ := fun t => U + (t : ℂ) • 1
  have hUf_cont : ∀ i j, Continuous (fun t : ℝ => Uf t i j) := fun i j => by
    simp only [Uf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hL_cont : Continuous (fun t : ℝ => (μ • 1 - Uf t * V).det) := by
    refine continuous_det_of_continuous_entries _ fun i j => ?_
    simp only [Matrix.sub_apply]
    exact continuous_const.sub
      (continuous_entries_mul Uf (fun _ => V) hUf_cont (fun _ _ => continuous_const) i j)
  have hR_cont : Continuous (fun t : ℝ => (μ • 1 - V * Uf t).det) := by
    refine continuous_det_of_continuous_entries _ fun i j => ?_
    simp only [Matrix.sub_apply]
    exact continuous_const.sub
      (continuous_entries_mul (fun _ => V) Uf (fun _ _ => continuous_const) hUf_cont i j)
  have heq : ∀ n : ℕ, (μ • 1 - Uf (r n) * V).det = (μ • 1 - V * Uf (r n)).det := by
    intro n
    have hr0 : 0 < r n := div_pos hδ (by positivity)
    have hrlt : r n < δ := by
      dsimp [r]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      nlinarith
    have hdet : (Uf (r n)).det ≠ 0 := hne (r n) hr0 hrlt
    have hunit : IsUnit (Uf (r n)).det := isUnit_iff_ne_zero.mpr hdet
    have hinvL : (Uf (r n))⁻¹ * Uf (r n) = 1 := Matrix.nonsing_inv_mul _ hunit
    have hconj : (Uf (r n))⁻¹ * (μ • 1 - Uf (r n) * V) * Uf (r n) = μ • 1 - V * Uf (r n) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hinvL]
      congr 1
      calc (Uf (r n))⁻¹ * (Uf (r n) * V) * Uf (r n)
          = ((Uf (r n))⁻¹ * Uf (r n)) * (V * Uf (r n)) := by simp only [Matrix.mul_assoc]
        _ = V * Uf (r n) := by rw [hinvL, Matrix.one_mul]
    calc (μ • 1 - Uf (r n) * V).det
        = 1 * (μ • 1 - Uf (r n) * V).det := (one_mul _).symm
      _ = ((Uf (r n))⁻¹ * Uf (r n)).det * (μ • 1 - Uf (r n) * V).det := by
          rw [hinvL, Matrix.det_one]
      _ = ((Uf (r n))⁻¹.det * (μ • 1 - Uf (r n) * V).det) * (Uf (r n)).det := by
          rw [Matrix.det_mul]; ring
      _ = ((Uf (r n))⁻¹ * (μ • 1 - Uf (r n) * V) * Uf (r n)).det := by
          rw [Matrix.det_mul, Matrix.det_mul]
      _ = (μ • 1 - V * Uf (r n)).det := by rw [hconj]
  have h1 : Filter.Tendsto (fun n => (μ • 1 - Uf (r n) * V).det) Filter.atTop
      (nhds (μ • 1 - U * V).det) := by
    have h0 : (μ • 1 - Uf 0 * V).det = (μ • 1 - U * V).det := by simp [Uf]
    rw [← h0]
    exact (hL_cont.tendsto 0).comp hr_tend
  have h2 : Filter.Tendsto (fun n => (μ • 1 - V * Uf (r n)).det) Filter.atTop
      (nhds (μ • 1 - V * U).det) := by
    have h0 : (μ • 1 - V * Uf 0).det = (μ • 1 - V * U).det := by simp [Uf]
    rw [← h0]
    exact (hR_cont.tendsto 0).comp hr_tend
  have h1' : Filter.Tendsto (fun n => (μ • 1 - V * Uf (r n)).det) Filter.atTop
      (nhds (μ • 1 - U * V).det) := by
    simpa only [heq] using h1
  exact tendsto_nhds_unique h1' h2

private lemma det_sub_P1_eq_det_sub_P2 (μ : ℂ) (X Y₁ Y₂ : Matrix (Fin 6) (Fin 6) ℂ) :
    (μ • (1 : Matrix (Fin 6) (Fin 6) ℂ) -
        (Y₂ * X - (2 * Complex.I) • 1) * (Y₁ * X - (2 * Complex.I) • 1)).det =
      (μ • (1 : Matrix (Fin 6) (Fin 6) ℂ) -
        (X * Y₁ - (2 * Complex.I) • 1) * (X * Y₂ - (2 * Complex.I) • 1)).det := by
  obtain ⟨δ, hδ, hne⟩ := exists_pos_det_add_smul_ne_zero X
  let r : ℕ → ℝ := fun n => δ / ((n : ℝ) + 2)
  have hr_tend : Filter.Tendsto r Filter.atTop (nhds 0) := tendsto_div_add_two δ
  let Xf : ℝ → Matrix (Fin 6) (Fin 6) ℂ := fun t => X + (t : ℂ) • 1
  let c : ℂ := 2 * Complex.I
  have hXf_cont : ∀ i j, Continuous (fun t : ℝ => Xf t i j) := fun i j => by
    simp only [Xf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  let P1f : ℝ → Matrix (Fin 6) (Fin 6) ℂ := fun t => (Y₂ * Xf t - c • 1) * (Y₁ * Xf t - c • 1)
  let P2f : ℝ → Matrix (Fin 6) (Fin 6) ℂ := fun t => (Xf t * Y₁ - c • 1) * (Xf t * Y₂ - c • 1)
  have hP1_cont : Continuous (fun t : ℝ => (μ • 1 - P1f t).det) := by
    refine continuous_det_of_continuous_entries _ fun i j => ?_
    simp only [Matrix.sub_apply]
    refine continuous_const.sub (continuous_entries_mul _ _ ?_ ?_ i j)
    · intro a b
      simp only [Matrix.sub_apply]
      exact (continuous_entries_mul (fun _ => Y₂) Xf (fun _ _ => continuous_const) hXf_cont a b).sub
        continuous_const
    · intro a b
      simp only [Matrix.sub_apply]
      exact (continuous_entries_mul (fun _ => Y₁) Xf (fun _ _ => continuous_const) hXf_cont a b).sub
        continuous_const
  have hP2_cont : Continuous (fun t : ℝ => (μ • 1 - P2f t).det) := by
    refine continuous_det_of_continuous_entries _ fun i j => ?_
    simp only [Matrix.sub_apply]
    refine continuous_const.sub (continuous_entries_mul _ _ ?_ ?_ i j)
    · intro a b
      simp only [Matrix.sub_apply]
      exact (continuous_entries_mul Xf (fun _ => Y₁) hXf_cont (fun _ _ => continuous_const) a b).sub
        continuous_const
    · intro a b
      simp only [Matrix.sub_apply]
      exact (continuous_entries_mul Xf (fun _ => Y₂) hXf_cont (fun _ _ => continuous_const) a b).sub
        continuous_const
  have heq : ∀ n : ℕ, (μ • 1 - P1f (r n)).det = (μ • 1 - P2f (r n)).det := by
    intro n
    have hr0 : 0 < r n := div_pos hδ (by positivity)
    have hrlt : r n < δ := by
      dsimp [r]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      nlinarith
    have hdet : (Xf (r n)).det ≠ 0 := hne (r n) hr0 hrlt
    have hunit : IsUnit (Xf (r n)).det := isUnit_iff_ne_zero.mpr hdet
    have hinvR : Xf (r n) * (Xf (r n))⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
    have hswap : ∀ Y : Matrix (Fin 6) (Fin 6) ℂ,
        Xf (r n) * (Y * Xf (r n) - c • 1) = (Xf (r n) * Y - c • 1) * Xf (r n) := by
      intro Y
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    have hconj : Xf (r n) * (μ • 1 - P1f (r n)) * (Xf (r n))⁻¹ =
        μ • 1 - (Xf (r n) * Y₂ - c • 1) * (Xf (r n) * Y₁ - c • 1) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hinvR]
      congr 1
      dsimp [P1f]
      calc Xf (r n) * ((Y₂ * Xf (r n) - c • 1) * (Y₁ * Xf (r n) - c • 1)) * (Xf (r n))⁻¹
          = (Xf (r n) * (Y₂ * Xf (r n) - c • 1)) *
              ((Y₁ * Xf (r n) - c • 1) * (Xf (r n))⁻¹) := by simp only [Matrix.mul_assoc]
        _ = ((Xf (r n) * Y₂ - c • 1) * Xf (r n)) *
              ((Y₁ * Xf (r n) - c • 1) * (Xf (r n))⁻¹) := by rw [hswap Y₂]
        _ = (Xf (r n) * Y₂ - c • 1) *
              ((Xf (r n) * (Y₁ * Xf (r n) - c • 1)) * (Xf (r n))⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = (Xf (r n) * Y₂ - c • 1) *
              (((Xf (r n) * Y₁ - c • 1) * Xf (r n)) * (Xf (r n))⁻¹) := by rw [hswap Y₁]
        _ = (Xf (r n) * Y₂ - c • 1) *
              ((Xf (r n) * Y₁ - c • 1) * (Xf (r n) * (Xf (r n))⁻¹)) := by
            simp only [Matrix.mul_assoc]
        _ = (Xf (r n) * Y₂ - c • 1) * (Xf (r n) * Y₁ - c • 1) := by rw [hinvR, Matrix.mul_one]
    calc (μ • 1 - P1f (r n)).det
        = 1 * (μ • 1 - P1f (r n)).det := (one_mul _).symm
      _ = (Xf (r n) * (Xf (r n))⁻¹).det * (μ • 1 - P1f (r n)).det := by
          rw [hinvR, Matrix.det_one]
      _ = ((Xf (r n)).det * (μ • 1 - P1f (r n)).det) * (Xf (r n))⁻¹.det := by
          rw [Matrix.det_mul]; ring
      _ = (Xf (r n) * (μ • 1 - P1f (r n)) * (Xf (r n))⁻¹).det := by
          rw [Matrix.det_mul, Matrix.det_mul]
      _ = (μ • 1 - (Xf (r n) * Y₂ - c • 1) * (Xf (r n) * Y₁ - c • 1)).det := by rw [hconj]
      _ = (μ • 1 - (Xf (r n) * Y₁ - c • 1) * (Xf (r n) * Y₂ - c • 1)).det :=
          det_sub_mul_comm μ _ _
  have h1 : Filter.Tendsto (fun n => (μ • 1 - P1f (r n)).det) Filter.atTop
      (nhds (μ • 1 - (Y₂ * X - c • 1) * (Y₁ * X - c • 1)).det) := by
    have h0 : (μ • 1 - P1f 0).det = (μ • 1 - (Y₂ * X - c • 1) * (Y₁ * X - c • 1)).det := by
      simp [P1f, Xf]
    rw [← h0]
    exact (hP1_cont.tendsto 0).comp hr_tend
  have h2 : Filter.Tendsto (fun n => (μ • 1 - P2f (r n)).det) Filter.atTop
      (nhds (μ • 1 - (X * Y₁ - c • 1) * (X * Y₂ - c • 1)).det) := by
    have h0 : (μ • 1 - P2f 0).det = (μ • 1 - (X * Y₁ - c • 1) * (X * Y₂ - c • 1)).det := by
      simp [P2f, Xf]
    rw [← h0]
    exact (hP2_cont.tendsto 0).comp hr_tend
  have h1' : Filter.Tendsto (fun n => (μ • 1 - P2f (r n)).det) Filter.atTop
      (nhds (μ • 1 - (Y₂ * X - c • 1) * (Y₁ * X - c • 1)).det) := by
    simpa only [heq] using h1
  exact tendsto_nhds_unique h1' h2

private def IsStrictPosHerm (A : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  A.IsHermitian ∧ ∀ x : Fin 6 → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ A *ᵥ x).re

private lemma isStrictPosHerm_nonneg {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : IsStrictPosHerm A)
    (x : Fin 6 → ℂ) : 0 ≤ (star x ⬝ᵥ A *ᵥ x).re := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact le_of_lt (hA.2 x hx)

private lemma isStrictPosHerm_det_ne_zero {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : IsStrictPosHerm A) :
    A.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := hA.2 v hv_ne
  rw [hv_zero] at hpos
  simp at hpos

private lemma isStrictPosHerm_inv_isHermitian {A : Matrix (Fin 6) (Fin 6) ℂ}
    (hA : IsStrictPosHerm A) : A⁻¹.IsHermitian := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (isStrictPosHerm_det_ne_zero hA)
  have hR : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  rw [Matrix.IsHermitian]
  calc A⁻¹ᴴ = A⁻¹ᴴ * 1 := (Matrix.mul_one _).symm
    _ = A⁻¹ᴴ * (A * A⁻¹) := by rw [hR]
    _ = (A⁻¹ᴴ * Aᴴ) * A⁻¹ := by rw [hA.1.eq, Matrix.mul_assoc]
    _ = (A * A⁻¹)ᴴ * A⁻¹ := by rw [← Matrix.conjTranspose_mul]
    _ = 1ᴴ * A⁻¹ := by rw [hR]
    _ = A⁻¹ := by simp

private lemma dotProduct_star_conjTranspose_mul (A : Matrix (Fin 6) (Fin 6) ℂ)
    (x y : Fin 6 → ℂ) :
    star x ⬝ᵥ A *ᵥ y = star (Aᴴ *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.conjTranspose_apply, star_star]
  ring

private lemma isStrictPosHerm_cauchy_schwarz {A : Matrix (Fin 6) (Fin 6) ℂ}
    (hA : IsStrictPosHerm A) (x y : Fin 6 → ℂ) :
    ‖star x ⬝ᵥ A *ᵥ y‖ ^ 2 ≤ (star x ⬝ᵥ A *ᵥ x).re * (star y ⬝ᵥ A *ᵥ y).re := by
  set α : ℝ := (star x ⬝ᵥ A *ᵥ x).re
  set β : ℝ := (star y ⬝ᵥ A *ᵥ y).re
  set z : ℂ := star x ⬝ᵥ A *ᵥ y
  have hα : 0 ≤ α := isStrictPosHerm_nonneg hA x
  have hβ : 0 ≤ β := isStrictPosHerm_nonneg hA y
  by_cases hz : z = 0
  · rw [hz, norm_zero, sq, zero_mul]
    exact mul_nonneg hα hβ
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hznC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hzn)
    set c : ℂ := star z / (‖z‖ : ℂ)
    have hcz : c * z = (‖z‖ : ℂ) := by
      dsimp [c]
      rw [div_mul_eq_mul_div]
      have h : (starRingEnd ℂ) z * z = (‖z‖ : ℂ) * (‖z‖ : ℂ) := by
        rw [Complex.conj_mul', sq]
      rw [h, mul_div_cancel_right₀ _ hznC]
    have hcc : star c * c = 1 := by
      dsimp [c]
      simp only [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
      rw [div_mul_div_comm, Complex.mul_conj', sq, div_self (mul_ne_zero hznC hznC)]
    have hquad : ∀ r : ℝ, 0 ≤ α + 2 * r * ‖z‖ + r ^ 2 * β := by
      intro r
      let w : Fin 6 → ℂ := x + ((r : ℂ) * c) • y
      have h0 : 0 ≤ (star w ⬝ᵥ A *ᵥ w).re := isStrictPosHerm_nonneg hA w
      have hexp : star w ⬝ᵥ A *ᵥ w =
          (star x ⬝ᵥ A *ᵥ x) +
          ((r : ℂ) * c) * z +
          star ((r : ℂ) * c) * star z +
          (star ((r : ℂ) * c) * ((r : ℂ) * c)) * (star y ⬝ᵥ A *ᵥ y) := by
        have hsy : star y ⬝ᵥ A *ᵥ x = star z := (hermitian_quad_conj hA.1 x y).symm
        dsimp [w]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul,
          add_dotProduct, dotProduct_add, dotProduct_add,
          dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul]
        simp only [smul_eq_mul, hsy]
        dsimp [z]
        ring
      have hre : (star w ⬝ᵥ A *ᵥ w).re = α + 2 * r * ‖z‖ + r ^ 2 * β := by
        rw [hexp]
        have h1 : (((r : ℂ) * c) * z).re = r * ‖z‖ := by
          rw [mul_assoc, hcz]
          simp [Complex.mul_re]
        have h2 : (star ((r : ℂ) * c) * star z).re = r * ‖z‖ := by
          have : star ((r : ℂ) * c) * star z = star (((r : ℂ) * c) * z) :=
            (mul_comm _ _).trans (star_mul ((r : ℂ) * c) z).symm
          rw [this, Complex.star_def, Complex.conj_re, h1]
        have h3 : (star ((r : ℂ) * c) * ((r : ℂ) * c) * (star y ⬝ᵥ A *ᵥ y)).re = r ^ 2 * β := by
          have : star ((r : ℂ) * c) * ((r : ℂ) * c) = ((r ^ 2 : ℝ) : ℂ) := by
            rw [star_mul', Complex.star_def, Complex.conj_ofReal]
            calc (r : ℂ) * star c * ((r : ℂ) * c)
                = ((r : ℂ) * (r : ℂ)) * (star c * c) := by ring
              _ = ((r ^ 2 : ℝ) : ℂ) := by rw [hcc, mul_one]; push_cast; ring
          rw [this, Complex.re_ofReal_mul]
        simp only [Complex.add_re, h1, h2, h3]
        dsimp [α]
        ring
      linarith
    by_cases hβ0 : β = 0
    · have hbad := hquad (-(α + 1) / (2 * ‖z‖))
      rw [hβ0, mul_zero, add_zero] at hbad
      have hcalc : 2 * (-(α + 1) / (2 * ‖z‖)) * ‖z‖ = -(α + 1) := by
        field_simp [ne_of_gt hzn]
      linarith
    · have hβpos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
      have hmin := hquad (-(‖z‖ / β))
      have hcalc : α + 2 * (-(‖z‖ / β)) * ‖z‖ + (-(‖z‖ / β)) ^ 2 * β = α - ‖z‖ ^ 2 / β := by
        field_simp [ne_of_gt hβpos]
        ring
      rw [hcalc] at hmin
      have hle : ‖z‖ ^ 2 / β ≤ α := by linarith
      exact (div_le_iff₀ hβpos).mp hle

private lemma continuous_quad_re (A : Matrix (Fin 6) (Fin 6) ℂ) :
    Continuous (fun x : Fin 6 → ℂ => (star x ⬝ᵥ A *ᵥ x).re) := by
  refine Complex.continuous_re.comp ?_
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine continuous_finset_sum' _ _ fun i _ => Continuous.mul ?_ ?_
  · exact continuous_star.comp (continuous_apply i)
  · exact continuous_finset_sum' _ _ fun j _ => continuous_const.mul (continuous_apply j)

private lemma quad_re_smul_real (A : Matrix (Fin 6) (Fin 6) ℂ) (r : ℝ) (x : Fin 6 → ℂ) :
    (star ((r : ℂ) • x) ⬝ᵥ A *ᵥ ((r : ℂ) • x)).re = r ^ 2 * (star x ⬝ᵥ A *ᵥ x).re := by
  have h1 : star ((r : ℂ) • x) ⬝ᵥ A *ᵥ ((r : ℂ) • x) =
      ((r ^ 2 : ℝ) : ℂ) * (star x ⬝ᵥ A *ᵥ x) := by
    rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
      Complex.star_def, Complex.conj_ofReal]
    simp only [smul_eq_mul, Complex.ofReal_pow]
    ring
  rw [h1, Complex.re_ofReal_mul]

private lemma quad_re_add_smul (H A : Matrix (Fin 6) (Fin 6) ℂ) (t : ℝ) (x : Fin 6 → ℂ) :
    (star x ⬝ᵥ (H + (t : ℂ) • A) *ᵥ x).re =
      (star x ⬝ᵥ H *ᵥ x).re + t * (star x ⬝ᵥ A *ᵥ x).re := by
  have h1 : star x ⬝ᵥ (H + (t : ℂ) • A) *ᵥ x =
      (star x ⬝ᵥ H *ᵥ x) + (t : ℂ) * (star x ⬝ᵥ A *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, Complex.add_re]
  simp [Complex.mul_re]

private lemma dotProduct_star_self_re {n : ℕ} (x : Fin n → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i : Fin n, ‖x i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

private lemma posSemidef_of_det_add_smul_ne_zero
    {H A : Matrix (Fin 6) (Fin 6) ℂ}
    (hH : H.IsHermitian) (hA : IsStrictPosHerm A)
    (hdet : ∀ t : ℝ, 0 < t → (H + (t : ℂ) • A).det ≠ 0) :
    ∀ x : Fin 6 → ℂ, 0 ≤ (star x ⬝ᵥ H *ᵥ x).re := by
  by_contra hnot
  push Not at hnot
  obtain ⟨x₀, hx₀⟩ := hnot
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0; subst h0; simp at hx₀
  let fH : (Fin 6 → ℂ) → ℝ := fun x => (star x ⬝ᵥ H *ᵥ x).re
  let fA : (Fin 6 → ℂ) → ℝ := fun x => (star x ⬝ᵥ A *ᵥ x).re
  let S : Set ℝ := { t : ℝ | 0 ≤ t ∧ ∃ x : Fin 6 → ℂ, fH x + t * fA x < 0 }
  have hS_ne : S.Nonempty := ⟨0, le_rfl, x₀, by simpa [fH, fA] using hx₀⟩
  have hpos_mem : ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ ∈ S := by
    have hb : 0 < fA x₀ := hA.2 x₀ hx₀_ne
    refine ⟨(-fH x₀) / (2 * fA x₀), div_pos (by linarith) (by positivity),
      le_of_lt (div_pos (by linarith) (by positivity)), x₀, ?_⟩
    have : fH x₀ + (-fH x₀) / (2 * fA x₀) * fA x₀ = fH x₀ / 2 := by
      field_simp [ne_of_gt hb]
      ring
    linarith
  let U : Set (Fin 6 → ℂ) := Metric.sphere (0 : Fin 6 → ℂ) 1
  have hU_compact : IsCompact U := isCompact_sphere (0 : Fin 6 → ℂ) 1
  have hU_ne : U.Nonempty := by
    refine ⟨Pi.single (0 : Fin 6) (1 : ℂ), ?_⟩
    simp [U, Pi.norm_single]
  obtain ⟨xA, hxA_mem, hxA_min⟩ :=
    hU_compact.exists_isMinOn hU_ne (continuous_quad_re A).continuousOn
  obtain ⟨xH, hxH_mem, hxH_min⟩ :=
    hU_compact.exists_isMinOn hU_ne (continuous_quad_re H).continuousOn
  have hxA_ne : xA ≠ 0 := by
    intro h0
    simp [U, h0] at hxA_mem
  have hm_pos : 0 < fA xA := hA.2 xA hxA_ne
  have hS_bdd : BddAbove S := by
    refine ⟨max 0 ((-fH xH) / fA xA), fun t ht => ?_⟩
    rcases ht with ⟨ht0, x, hx⟩
    have hx_ne : x ≠ 0 := by
      intro h0; subst h0; simp [fH, fA] at hx
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    let y : Fin 6 → ℂ := ((‖x‖⁻¹ : ℝ) : ℂ) • x
    have hy_mem : y ∈ U := by
      simp only [U, Metric.mem_sphere, dist_zero_right, y, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxn), inv_mul_cancel₀ (ne_of_gt hxn)]
    have hy_lt : fH y + t * fA y < 0 := by
      have h1 : fH y = (‖x‖⁻¹) ^ 2 * fH x := quad_re_smul_real H ‖x‖⁻¹ x
      have h2 : fA y = (‖x‖⁻¹) ^ 2 * fA x := quad_re_smul_real A ‖x‖⁻¹ x
      rw [h1, h2]
      have : (‖x‖⁻¹) ^ 2 * fH x + t * ((‖x‖⁻¹) ^ 2 * fA x) =
          (‖x‖⁻¹) ^ 2 * (fH x + t * fA x) := by ring
      rw [this]
      exact mul_neg_of_pos_of_neg (by positivity) hx
    have h1 : fH xH ≤ fH y := hxH_min hy_mem
    have h2 : fA xA ≤ fA y := hxA_min hy_mem
    have h3 : fH xH + t * fA xA < 0 := by nlinarith
    have h4 : t ≤ (-fH xH) / fA xA := by
      rw [le_div_iff₀ hm_pos]
      linarith
    exact le_trans h4 (le_max_right _ _)
  set t₀ : ℝ := sSup S
  have ht₀_pos : 0 < t₀ := by
    obtain ⟨t₁, ht₁_pos, ht₁_mem⟩ := hpos_mem
    exact lt_of_lt_of_le ht₁_pos (le_csSup hS_bdd ht₁_mem)
  have hQ_nonneg : ∀ x : Fin 6 → ℂ, 0 ≤ fH x + t₀ * fA x := by
    intro x
    by_contra hlt
    push Not at hlt
    have hAx : 0 ≤ fA x := isStrictPosHerm_nonneg hA x
    let ε : ℝ := -(fH x + t₀ * fA x) / (2 * (fA x + 1))
    have hε : 0 < ε := div_pos (by linarith) (by linarith)
    have hmem : t₀ + ε ∈ S := by
      refine ⟨by linarith, x, ?_⟩
      have hle : ε * fA x < -(fH x + t₀ * fA x) / 2 := by
        dsimp [ε]
        have hden : 0 < 2 * (fA x + 1) := by linarith
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden two_pos]
        nlinarith
      linarith
    have := le_csSup hS_bdd hmem
    linarith
  have hseq : ∀ n : ℕ, ∃ t ∈ S, t₀ - 1 / ((n : ℝ) + 1) < t := fun n =>
    exists_lt_of_lt_csSup hS_ne (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  choose tn htn_mem htn_gt using hseq
  have hy_exists : ∀ n : ℕ, ∃ y ∈ U, fH y + tn n * fA y < 0 := by
    intro n
    obtain ⟨_, x, hx⟩ := htn_mem n
    have hx_ne : x ≠ 0 := by intro h0; subst h0; simp [fH, fA] at hx
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_, ?_⟩
    · simp only [U, Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxn), inv_mul_cancel₀ (ne_of_gt hxn)]
    · have hsm : (‖x‖⁻¹ : ℝ) • x = ((‖x‖⁻¹ : ℝ) : ℂ) • x := by
        ext i; simp [Complex.real_smul]
      dsimp [fH, fA]
      rw [hsm, quad_re_smul_real H ‖x‖⁻¹ x, quad_re_smul_real A ‖x‖⁻¹ x]
      have : (‖x‖⁻¹) ^ 2 * fH x + tn n * ((‖x‖⁻¹) ^ 2 * fA x) =
          (‖x‖⁻¹) ^ 2 * (fH x + tn n * fA x) := by ring
      rw [this]
      exact mul_neg_of_pos_of_neg (by positivity) hx
  choose yn hyn_mem hyn_lt using hy_exists
  obtain ⟨y_star, hy_star_mem, φ, hφ_mono, hφ_tend⟩ := hU_compact.tendsto_subseq hyn_mem
  have htn_tend : Filter.Tendsto (tn ∘ φ) Filter.atTop (nhds t₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    have hle : tn (φ n) ≤ t₀ := le_csSup hS_bdd (htn_mem (φ n))
    have hgt : t₀ - 1 / ((φ n : ℝ) + 1) < tn (φ n) := htn_gt (φ n)
    have hφn : (N : ℝ) ≤ (φ n : ℝ) := Nat.cast_le.mpr (le_trans hn (hφ_mono.id_le n))
    have hsmall : 1 / ((φ n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (φ n : ℝ) + 1)]
      have h1 : 1 / ε < (φ n : ℝ) + 1 := by linarith
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    dsimp [Function.comp_def]
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith
  have hval_tend : Filter.Tendsto (fun n => fH (yn (φ n)) + tn (φ n) * fA (yn (φ n)))
      Filter.atTop (nhds (fH y_star + t₀ * fA y_star)) :=
    ((continuous_quad_re H).tendsto y_star |>.comp hφ_tend).add
      (htn_tend.mul ((continuous_quad_re A).tendsto y_star |>.comp hφ_tend))
  have hy_star_le : fH y_star + t₀ * fA y_star ≤ 0 :=
    le_of_tendsto hval_tend (Filter.Eventually.of_forall fun n => le_of_lt (hyn_lt (φ n)))
  have hy_star_eq : fH y_star + t₀ * fA y_star = 0 :=
    le_antisymm hy_star_le (hQ_nonneg y_star)
  let Q : Matrix (Fin 6) (Fin 6) ℂ := H + (t₀ : ℂ) • A
  have hQ_herm : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      hH.eq, hA.1.eq, Complex.star_def, Complex.conj_ofReal]
  have hQ_nn : ∀ x : Fin 6 → ℂ, 0 ≤ (star x ⬝ᵥ Q *ᵥ x).re := fun x => by
    rw [quad_re_add_smul]; exact hQ_nonneg x
  have hQ_y : (star y_star ⬝ᵥ Q *ᵥ y_star).re = 0 := by
    rw [quad_re_add_smul]; exact hy_star_eq
  let w : Fin 6 → ℂ := Q *ᵥ y_star
  have hw_zero : w = 0 := by
    have hnorm_zero : (star w ⬝ᵥ w).re = 0 := by
      have ha : 0 ≤ (star w ⬝ᵥ w).re := by
        rw [dotProduct_star_self_re]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
      have hb : 0 ≤ (star w ⬝ᵥ Q *ᵥ w).re := hQ_nn w
      have hpoly : ∀ r : ℝ, 0 ≤ 2 * r * (star w ⬝ᵥ w).re + r ^ 2 * (star w ⬝ᵥ Q *ᵥ w).re := by
        intro r
        have h0 := hQ_nn (y_star + (r : ℂ) • w)
        have hexp : star (y_star + (r : ℂ) • w) ⬝ᵥ Q *ᵥ (y_star + (r : ℂ) • w) =
            (star y_star ⬝ᵥ Q *ᵥ y_star) +
            (r : ℂ) * (star y_star ⬝ᵥ Q *ᵥ w) +
            (r : ℂ) * (star w ⬝ᵥ Q *ᵥ y_star) +
            ((r ^ 2 : ℝ) : ℂ) * (star w ⬝ᵥ Q *ᵥ w) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul,
            Complex.star_def, Complex.conj_ofReal,
            add_dotProduct, dotProduct_add, dotProduct_add,
            dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul]
          simp only [smul_eq_mul, Complex.ofReal_pow]
          ring
        have hre : (star (y_star + (r : ℂ) • w) ⬝ᵥ Q *ᵥ (y_star + (r : ℂ) • w)).re =
            2 * r * (star w ⬝ᵥ w).re + r ^ 2 * (star w ⬝ᵥ Q *ᵥ w).re := by
          have hwy : star w ⬝ᵥ Q *ᵥ y_star = star w ⬝ᵥ w := rfl
          have hyw : (star y_star ⬝ᵥ Q *ᵥ w).re = (star w ⬝ᵥ w).re := by
            have := congrArg Complex.re (hermitian_quad_conj hQ_herm y_star w)
            simpa [Complex.star_def, hwy] using this
          rw [hexp]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, hQ_y, hwy, hyw]
          ring
        linarith
      by_contra hne
      have hapos : 0 < (star w ⬝ᵥ w).re := lt_of_le_of_ne ha (Ne.symm hne)
      set a := (star w ⬝ᵥ w).re
      set b := (star w ⬝ᵥ Q *ᵥ w).re
      have hbad := hpoly (-a / (b + 1))
      have hcalc : 2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b =
          -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by
        field_simp [show b + 1 ≠ 0 by linarith]
        ring
      rw [hcalc] at hbad
      have hneg : -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (by nlinarith) (by positivity)
      linarith
    rw [dotProduct_star_self_re] at hnorm_zero
    ext i
    have hi : ‖w i‖ ^ 2 = 0 := by
      have hle := Finset.single_le_sum (f := fun j : Fin 6 => ‖w j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      linarith [sq_nonneg ‖w i‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  have hy_star_ne : y_star ≠ 0 := by
    intro h0
    simp [U, h0] at hy_star_mem
  have hQ_det : Q.det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨y_star, hy_star_ne, hw_zero⟩
  exact hdet t₀ ht₀_pos hQ_det

private lemma hermitian_conj_mul {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℂ}
    (hY : Y.IsHermitian) (K : Matrix (Fin n) (Fin n) ℂ) :
    (Kᴴ * Y * K).IsHermitian := by
  change (Kᴴ * Y * K)ᴴ = Kᴴ * Y * K
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hY.eq, Matrix.mul_assoc]

private lemma hermitian_mul_conj {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℂ}
    (hY : Y.IsHermitian) (K : Matrix (Fin n) (Fin n) ℂ) :
    (K * Y * Kᴴ).IsHermitian := by
  change (K * Y * Kᴴ)ᴴ = K * Y * Kᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hY.eq, Matrix.mul_assoc]

private lemma satisfiesPointwiseGamma_transposedMedium_of_strictPos
    (M : Matrix (Fin 6) (Fin 6) ℂ) (hD : IsStrictPosHerm (imH M))
    {γ : ℝ} (hγ : SatisfiesPointwiseGamma M γ) :
    SatisfiesPointwiseGamma (transposedMedium M) γ := by
  refine ⟨hγ.1, fun ψ₁ ψ₂ => ?_⟩
  let D := imH M
  let A₁ := Dᵀ
  let A₂ := J6 * D * J6
  let B := nonrecTensor M * J6
  let X := J6 * M * J6 - Mᴴᵀ
  have hA₁ : IsStrictPosHerm A₁ := by
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Matrix.IsHermitian]
      ext i j
      have := congrFun (congrFun hD.1.eq j) i
      simpa [A₁, D, Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
    · rw [dotProduct_star_transpose]
      have hx' : star x ≠ 0 := fun h => hx (by simpa using congrArg star h)
      exact hD.2 (star x) hx'
  have hA₂ : IsStrictPosHerm A₂ := by
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Matrix.IsHermitian]
      simp only [A₂, D, Matrix.conjTranspose_mul, J6_conjTranspose, hD.1.eq, Matrix.mul_assoc]
    · rw [dotProduct_star_J6_mul_J6]
      have hx' : J6 *ᵥ x ≠ 0 := fun h => hx (by
        calc x = (1 : Matrix (Fin 6) (Fin 6) ℂ) *ᵥ x := (Matrix.one_mulVec x).symm
          _ = (J6 * J6) *ᵥ x := by rw [J6_mul_J6]
          _ = J6 *ᵥ (J6 *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h, Matrix.mulVec_zero])
      exact hD.2 (J6 *ᵥ x) hx'
  have hA₁_unit : IsUnit A₁.det := isUnit_iff_ne_zero.mpr (isStrictPosHerm_det_ne_zero hA₁)
  have hA₂_unit : IsUnit A₂.det := isUnit_iff_ne_zero.mpr (isStrictPosHerm_det_ne_zero hA₂)
  let Y₁ := A₁⁻¹
  let Y₂ := A₂⁻¹
  have hY₁_herm : Y₁.IsHermitian := isStrictPosHerm_inv_isHermitian hA₁
  have hA₁Y₁ : A₁ * Y₁ = 1 := Matrix.mul_nonsing_inv A₁ hA₁_unit
  have hY₁A₁ : Y₁ * A₁ = 1 := Matrix.nonsing_inv_mul A₁ hA₁_unit
  have hA₂Y₂ : A₂ * Y₂ = 1 := Matrix.mul_nonsing_inv A₂ hA₂_unit
  have hY₂A₂ : Y₂ * A₂ = 1 := Matrix.nonsing_inv_mul A₂ hA₂_unit
  have h2ID : (2 * Complex.I) • D = M - Mᴴ := by
    dsimp [D, imH]
    rw [smul_smul, mul_one_div_cancel (by norm_num [Complex.I_ne_zero] : (2 : ℂ) * Complex.I ≠ 0),
      one_smul]
  have hB_eq : B = X - (2 * Complex.I) • A₁ := by
    have h1 : (2 * Complex.I) • A₁ = Mᵀ - Mᴴᵀ := by
      dsimp [A₁]
      rw [← Matrix.transpose_smul, h2ID, Matrix.transpose_sub]
    dsimp [B, X, nonrecTensor]
    rw [h1, Matrix.sub_mul, Matrix.mul_assoc Mᵀ J6 J6, J6_mul_J6, Matrix.mul_one]
    ext i j
    simp only [Matrix.sub_apply]
    ring
  have hBH_eq : Bᴴ = X - (2 * Complex.I) • A₂ := by
    have h1 : (2 * Complex.I) • A₂ = J6 * M * J6 - J6 * Mᴴ * J6 := by
      dsimp [A₂]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, h2ID, Matrix.mul_sub, Matrix.sub_mul]
    have h2 : Bᴴ = J6 * Mᴴ * J6 - Mᴴᵀ := by
      dsimp [B, nonrecTensor]
      rw [Matrix.sub_mul, Matrix.mul_assoc Mᵀ J6 J6, J6_mul_J6, Matrix.mul_one,
        Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        J6_conjTranspose]
      ext i j
      simp only [Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
        Matrix.mul_assoc]
    rw [h1, h2]
    dsimp [X]
    ext i j
    simp only [Matrix.sub_apply]
    ring
  have hM_bound : ∀ u v : Fin 6 → ℂ,
      ‖star u ⬝ᵥ B *ᵥ v‖ ≤
        2 * γ * Real.sqrt (star u ⬝ᵥ A₁ *ᵥ u).re * Real.sqrt (star v ⬝ᵥ A₂ *ᵥ v).re := by
    intro u v
    have h := hγ.2 (star u) (J6 *ᵥ v)
    have hlhs : star u ⬝ᵥ nonrecTensor M *ᵥ (J6 *ᵥ v) = star u ⬝ᵥ B *ᵥ v := by
      rw [Matrix.mulVec_mulVec]
    have hd1 : dissipQuad M (star u) = (star u ⬝ᵥ A₁ *ᵥ u).re := by
      dsimp [dissipQuad, A₁, D]
      rw [dotProduct_star_transpose]
    have hd2 : dissipQuad M (J6 *ᵥ v) = (star v ⬝ᵥ A₂ *ᵥ v).re := by
      dsimp [dissipQuad, A₂, D]
      rw [dotProduct_star_J6_mul_J6]
    simpa only [hlhs, hd1, hd2] using h
  let cR : ℝ := 4 * γ ^ 2
  let c : ℂ := (cR : ℂ)
  let H₁ : Matrix (Fin 6) (Fin 6) ℂ := c • A₂ - Bᴴ * Y₁ * B
  let H₂ : Matrix (Fin 6) (Fin 6) ℂ := c • A₂ - B * Y₁ * Bᴴ
  have hH₁_nn : ∀ v : Fin 6 → ℂ, 0 ≤ (star v ⬝ᵥ H₁ *ᵥ v).re := by
    intro v
    let u : Fin 6 → ℂ := Y₁ *ᵥ (B *ᵥ v)
    have h1 : star u ⬝ᵥ B *ᵥ v = star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v := by
      have hsub : star u ⬝ᵥ B *ᵥ v = star (B *ᵥ v) ⬝ᵥ Y₁ *ᵥ (B *ᵥ v) := by
        dsimp [u]
        have hY : Y₁ᴴ = Y₁ := hY₁_herm.eq
        calc star (Y₁ *ᵥ (B *ᵥ v)) ⬝ᵥ B *ᵥ v
            = star (Y₁ᴴ *ᵥ (B *ᵥ v)) ⬝ᵥ B *ᵥ v := by rw [hY]
          _ = star (B *ᵥ v) ⬝ᵥ Y₁ *ᵥ (B *ᵥ v) := (dotProduct_star_conjTranspose_mul Y₁ (B *ᵥ v) (B *ᵥ v)).symm
      rw [hsub]
      calc star (B *ᵥ v) ⬝ᵥ Y₁ *ᵥ (B *ᵥ v)
          = star (Bᴴᴴ *ᵥ v) ⬝ᵥ Y₁ *ᵥ (B *ᵥ v) := by rw [Matrix.conjTranspose_conjTranspose]
        _ = star v ⬝ᵥ Bᴴ *ᵥ (Y₁ *ᵥ (B *ᵥ v)) :=
            (dotProduct_star_conjTranspose_mul Bᴴ v _).symm
        _ = star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h2 : star u ⬝ᵥ A₁ *ᵥ u = star u ⬝ᵥ B *ᵥ v := by
      dsimp [u]
      rw [Matrix.mulVec_mulVec (B *ᵥ v) A₁ Y₁, hA₁Y₁, Matrix.one_mulVec]
    have h3 : (star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v).im = 0 :=
      hermitian_quad_im_zero (hermitian_conj_mul hY₁_herm B) v
    have hq_nn : 0 ≤ (star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v).re := by
      rw [← h1, ← h2]
      exact isStrictPosHerm_nonneg hA₁ u
    have hbd := hM_bound u v
    rw [h2, h1] at hbd
    have hnorm_eq : ‖star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v‖ = (star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v).re := by
      have hre : star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v = ((star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v).re : ℂ) := by
        apply Complex.ext
        · exact (Complex.ofReal_re _).symm
        · rw [h3, Complex.ofReal_im]
      conv_lhs => rw [hre]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq_nn]
    rw [hnorm_eq] at hbd
    have hsq : ((star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v).re) ^ 2 ≤
        cR * (star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v).re * (star v ⬝ᵥ A₂ *ᵥ v).re := by
      have hA₂_nn : 0 ≤ (star v ⬝ᵥ A₂ *ᵥ v).re := isStrictPosHerm_nonneg hA₂ v
      have hsq1 : ((star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v).re) ^ 2 ≤
          (2 * γ * Real.sqrt (star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v).re *
            Real.sqrt (star v ⬝ᵥ A₂ *ᵥ v).re) ^ 2 := by
        nlinarith [hγ.1, Real.sqrt_nonneg (star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v).re,
          Real.sqrt_nonneg (star v ⬝ᵥ A₂ *ᵥ v).re]
      have hsq2 : (2 * γ * Real.sqrt (star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v).re *
          Real.sqrt (star v ⬝ᵥ A₂ *ᵥ v).re) ^ 2 =
          cR * (star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v).re * (star v ⬝ᵥ A₂ *ᵥ v).re := by
        dsimp [cR]
        calc (2 * γ * Real.sqrt (star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v).re *
              Real.sqrt (star v ⬝ᵥ A₂ *ᵥ v).re) ^ 2
            = 4 * γ ^ 2 * (Real.sqrt (star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v).re) ^ 2 *
                (Real.sqrt (star v ⬝ᵥ A₂ *ᵥ v).re) ^ 2 := by ring
          _ = 4 * γ ^ 2 * (star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v).re *
                (star v ⬝ᵥ A₂ *ᵥ v).re := by
              rw [Real.sq_sqrt hq_nn, Real.sq_sqrt hA₂_nn]
      linarith
    have hle : (star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v).re ≤ cR * (star v ⬝ᵥ A₂ *ᵥ v).re := by
      by_cases hq0 : (star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v).re = 0
      · rw [hq0]
        exact mul_nonneg (by dsimp [cR]; positivity) (isStrictPosHerm_nonneg hA₂ v)
      · have hqpos : 0 < (star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v).re :=
          lt_of_le_of_ne hq_nn (Ne.symm hq0)
        nlinarith
    have hre : (star v ⬝ᵥ H₁ *ᵥ v).re =
        cR * (star v ⬝ᵥ A₂ *ᵥ v).re - (star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v).re := by
      have hexp : star v ⬝ᵥ H₁ *ᵥ v =
          c * (star v ⬝ᵥ A₂ *ᵥ v) - star v ⬝ᵥ (Bᴴ * Y₁ * B) *ᵥ v := by
        dsimp [H₁]
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hexp, Complex.sub_re]
      dsimp [c]
      rw [Complex.re_ofReal_mul]
    linarith
  have hH₂_herm : H₂.IsHermitian := by
    have hBYB : (B * Y₁ * Bᴴ).IsHermitian := hermitian_mul_conj hY₁_herm B
    change (c • A₂ - B * Y₁ * Bᴴ)ᴴ = c • A₂ - B * Y₁ * Bᴴ
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hA₂.1.eq, hBYB.eq]
    simp only [c, Complex.star_def, Complex.conj_ofReal]
  have hH₂_det : ∀ t : ℝ, 0 < t → (H₂ + (t : ℂ) • A₂).det ≠ 0 := by
    intro t ht
    have hH₁_det : (H₁ + (t : ℂ) • A₂).det ≠ 0 := by
      intro h0
      obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have h1 : (star v ⬝ᵥ (H₁ + (t : ℂ) • A₂) *ᵥ v).re = 0 := by rw [hv_zero]; simp
      rw [quad_re_add_smul] at h1
      have h2 := hH₁_nn v
      have h3 := hA₂.2 v hv_ne
      nlinarith
    let P₁ := (Y₂ * X - (2 * Complex.I) • 1) * (Y₁ * X - (2 * Complex.I) • 1)
    let P₂ := (X * Y₁ - (2 * Complex.I) • 1) * (X * Y₂ - (2 * Complex.I) • 1)
    have hP₁_eq : P₁ = Y₂ * Bᴴ * Y₁ * B := by
      dsimp [P₁]
      rw [hBH_eq, hB_eq]
      have hL : Y₂ * (X - (2 * Complex.I) • A₂) = Y₂ * X - (2 * Complex.I) • 1 := by
        rw [Matrix.mul_sub, Matrix.mul_smul, hY₂A₂]
      have hR : Y₁ * (X - (2 * Complex.I) • A₁) = Y₁ * X - (2 * Complex.I) • 1 := by
        rw [Matrix.mul_sub, Matrix.mul_smul, hY₁A₁]
      calc (Y₂ * X - (2 * Complex.I) • 1) * (Y₁ * X - (2 * Complex.I) • 1)
          = (Y₂ * (X - (2 * Complex.I) • A₂)) * (Y₁ * (X - (2 * Complex.I) • A₁)) := by
            rw [hL, hR]
        _ = Y₂ * (X - (2 * Complex.I) • A₂) * Y₁ * (X - (2 * Complex.I) • A₁) := by
            simp only [Matrix.mul_assoc]
    have hP₂_eq : P₂ = B * Y₁ * Bᴴ * Y₂ := by
      dsimp [P₂]
      rw [hBH_eq, hB_eq]
      have hL : (X - (2 * Complex.I) • A₁) * Y₁ = X * Y₁ - (2 * Complex.I) • 1 := by
        rw [Matrix.sub_mul, Matrix.smul_mul, hA₁Y₁]
      have hR : (X - (2 * Complex.I) • A₂) * Y₂ = X * Y₂ - (2 * Complex.I) • 1 := by
        rw [Matrix.sub_mul, Matrix.smul_mul, hA₂Y₂]
      calc (X * Y₁ - (2 * Complex.I) • 1) * (X * Y₂ - (2 * Complex.I) • 1)
          = ((X - (2 * Complex.I) • A₁) * Y₁) * ((X - (2 * Complex.I) • A₂) * Y₂) := by
            rw [hL, hR]
        _ = (X - (2 * Complex.I) • A₁) * Y₁ * (X - (2 * Complex.I) • A₂) * Y₂ := by
            simp only [Matrix.mul_assoc]
    have hfac₁ : H₁ + (t : ℂ) • A₂ = A₂ * ((c + (t : ℂ)) • 1 - P₁) := by
      rw [hP₁_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, add_smul]
      have hmul : A₂ * (Y₂ * Bᴴ * Y₁ * B) = Bᴴ * Y₁ * B := by
        calc A₂ * (Y₂ * Bᴴ * Y₁ * B)
            = (A₂ * Y₂) * (Bᴴ * Y₁ * B) := by simp only [Matrix.mul_assoc]
          _ = Bᴴ * Y₁ * B := by rw [hA₂Y₂, Matrix.one_mul]
      rw [hmul]
      dsimp [H₁]
      abel
    have hfac₂ : H₂ + (t : ℂ) • A₂ = ((c + (t : ℂ)) • 1 - P₂) * A₂ := by
      rw [hP₂_eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, add_smul]
      have hmul : B * Y₁ * Bᴴ * Y₂ * A₂ = B * Y₁ * Bᴴ := by
        calc B * Y₁ * Bᴴ * Y₂ * A₂
            = (B * Y₁ * Bᴴ) * (Y₂ * A₂) := by simp only [Matrix.mul_assoc]
          _ = B * Y₁ * Bᴴ := by rw [hY₂A₂, Matrix.mul_one]
      rw [hmul]
      dsimp [H₂]
      abel
    rw [hfac₁, Matrix.det_mul] at hH₁_det
    rw [hfac₂, Matrix.det_mul, ← det_sub_P1_eq_det_sub_P2 (c + (t : ℂ)) X Y₁ Y₂]
    exact mul_ne_zero (right_ne_zero_of_mul hH₁_det) (left_ne_zero_of_mul hH₁_det)
  have hH₂_nn : ∀ u : Fin 6 → ℂ, 0 ≤ (star u ⬝ᵥ H₂ *ᵥ u).re :=
    posSemidef_of_det_add_smul_ne_zero hH₂_herm hA₂ hH₂_det
  -- Now conclude the transposed inequality for `ψ₁, ψ₂`
  let u : Fin 6 → ℂ := star ψ₁
  let v : Fin 6 → ℂ := J6 *ᵥ ψ₂
  have hlhs : ‖dotProduct ψ₁ ((nonrecTensor (transposedMedium M)).mulVec ψ₂)‖ =
      ‖star u ⬝ᵥ B *ᵥ v‖ := by
    rw [nonrecTensor_transposedMedium, Matrix.neg_mulVec, dotProduct_neg, norm_neg]
    congr 1
    dsimp [u, v, B]
    rw [star_star, Matrix.mulVec_mulVec ψ₂ (nonrecTensor M * J6) J6, Matrix.mul_assoc, J6_mul_J6,
      Matrix.mul_one]
  have hd1 : dissipQuad (transposedMedium M) ψ₁ = (star u ⬝ᵥ A₂ *ᵥ u).re := by
    rw [dissipQuad_transposedMedium]
    dsimp [dissipQuad, u, A₂, D]
    rw [dotProduct_star_J6_mul_J6]
    have hJstar : J6 *ᵥ star ψ₁ = star (J6 *ᵥ ψ₁) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
      refine Finset.sum_congr rfl fun j _ => ?_
      have hJreal : star (J6 i j) = J6 i j := by
        have h1 := congrFun (congrFun J6_conjTranspose j) i
        have h2 := congrFun (congrFun J6_transpose j) i
        simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply] at h1 h2
        rw [h1, ← h2]
      rw [hJreal]
    rw [hJstar]
  have hd2 : dissipQuad (transposedMedium M) ψ₂ = (star v ⬝ᵥ A₁ *ᵥ v).re := by
    dsimp [dissipQuad, v, A₁, D]
    rw [imH_transposedMedium, dotProduct_star_J6_mul_J6]
  rw [hlhs, hd1, hd2]
  -- Apply Cauchy-Schwarz for A₁ to `w := Y₁ *ᵥ (Bᴴ *ᵥ u)` and `v`
  let w : Fin 6 → ℂ := Y₁ *ᵥ (Bᴴ *ᵥ u)
  have hinner : star w ⬝ᵥ A₁ *ᵥ v = star u ⬝ᵥ B *ᵥ v := by
    have h1 : star w ⬝ᵥ A₁ *ᵥ v = star (Bᴴ *ᵥ u) ⬝ᵥ (Y₁ * A₁) *ᵥ v := by
      dsimp [w]
      have hY : Y₁ᴴ = Y₁ := hY₁_herm.eq
      calc star (Y₁ *ᵥ (Bᴴ *ᵥ u)) ⬝ᵥ A₁ *ᵥ v
          = star (Y₁ᴴ *ᵥ (Bᴴ *ᵥ u)) ⬝ᵥ A₁ *ᵥ v := by rw [hY]
        _ = star (Bᴴ *ᵥ u) ⬝ᵥ Y₁ *ᵥ (A₁ *ᵥ v) :=
            (dotProduct_star_conjTranspose_mul Y₁ (Bᴴ *ᵥ u) (A₁ *ᵥ v)).symm
        _ = star (Bᴴ *ᵥ u) ⬝ᵥ (Y₁ * A₁) *ᵥ v := by rw [Matrix.mulVec_mulVec]
    rw [h1, hY₁A₁, Matrix.one_mulVec]
    exact (dotProduct_star_conjTranspose_mul B u v).symm
  have hcs := isStrictPosHerm_cauchy_schwarz hA₁ w v
  rw [hinner] at hcs
  have hw_eq : (star w ⬝ᵥ A₁ *ᵥ w).re = (star u ⬝ᵥ (B * Y₁ * Bᴴ) *ᵥ u).re := by
    congr 1
    dsimp [w]
    rw [Matrix.mulVec_mulVec (Bᴴ *ᵥ u) A₁ Y₁, hA₁Y₁, Matrix.one_mulVec]
    have h1 : star (Y₁ *ᵥ (Bᴴ *ᵥ u)) ⬝ᵥ Bᴴ *ᵥ u = star (Bᴴ *ᵥ u) ⬝ᵥ Y₁ *ᵥ (Bᴴ *ᵥ u) := by
      have hY : Y₁ᴴ = Y₁ := hY₁_herm.eq
      calc star (Y₁ *ᵥ (Bᴴ *ᵥ u)) ⬝ᵥ Bᴴ *ᵥ u
          = star (Y₁ᴴ *ᵥ (Bᴴ *ᵥ u)) ⬝ᵥ Bᴴ *ᵥ u := by rw [hY]
        _ = star (Bᴴ *ᵥ u) ⬝ᵥ Y₁ *ᵥ (Bᴴ *ᵥ u) :=
            (dotProduct_star_conjTranspose_mul Y₁ (Bᴴ *ᵥ u) (Bᴴ *ᵥ u)).symm
    rw [h1]
    calc star (Bᴴ *ᵥ u) ⬝ᵥ Y₁ *ᵥ (Bᴴ *ᵥ u)
        = star u ⬝ᵥ B *ᵥ (Y₁ *ᵥ (Bᴴ *ᵥ u)) :=
          (dotProduct_star_conjTranspose_mul B u _).symm
      _ = star u ⬝ᵥ (B * Y₁ * Bᴴ) *ᵥ u := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hw_eq] at hcs
  have hH₂_u : (star u ⬝ᵥ (B * Y₁ * Bᴴ) *ᵥ u).re ≤ cR * (star u ⬝ᵥ A₂ *ᵥ u).re := by
    have hre : (star u ⬝ᵥ H₂ *ᵥ u).re =
        cR * (star u ⬝ᵥ A₂ *ᵥ u).re - (star u ⬝ᵥ (B * Y₁ * Bᴴ) *ᵥ u).re := by
      have hexp : star u ⬝ᵥ H₂ *ᵥ u =
          c * (star u ⬝ᵥ A₂ *ᵥ u) - star u ⬝ᵥ (B * Y₁ * Bᴴ) *ᵥ u := by
        dsimp [H₂]
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hexp, Complex.sub_re]
      dsimp [c]
      rw [Complex.re_ofReal_mul]
    linarith [hH₂_nn u]
  have hA₁_nn : 0 ≤ (star v ⬝ᵥ A₁ *ᵥ v).re := isStrictPosHerm_nonneg hA₁ v
  have hA₂_nn : 0 ≤ (star u ⬝ᵥ A₂ *ᵥ u).re := isStrictPosHerm_nonneg hA₂ u
  have hsq : ‖star u ⬝ᵥ B *ᵥ v‖ ^ 2 ≤
      (2 * γ * Real.sqrt (star u ⬝ᵥ A₂ *ᵥ u).re * Real.sqrt (star v ⬝ᵥ A₁ *ᵥ v).re) ^ 2 := by
    have h1 : ‖star u ⬝ᵥ B *ᵥ v‖ ^ 2 ≤
        cR * (star u ⬝ᵥ A₂ *ᵥ u).re * (star v ⬝ᵥ A₁ *ᵥ v).re :=
      le_trans hcs (mul_le_mul_of_nonneg_right hH₂_u hA₁_nn)
    have h2 : (2 * γ * Real.sqrt (star u ⬝ᵥ A₂ *ᵥ u).re * Real.sqrt (star v ⬝ᵥ A₁ *ᵥ v).re) ^ 2 =
        cR * (star u ⬝ᵥ A₂ *ᵥ u).re * (star v ⬝ᵥ A₁ *ᵥ v).re := by
      dsimp [cR]
      calc (2 * γ * Real.sqrt (star u ⬝ᵥ A₂ *ᵥ u).re * Real.sqrt (star v ⬝ᵥ A₁ *ᵥ v).re) ^ 2
          = 4 * γ ^ 2 * (Real.sqrt (star u ⬝ᵥ A₂ *ᵥ u).re) ^ 2 *
              (Real.sqrt (star v ⬝ᵥ A₁ *ᵥ v).re) ^ 2 := by ring
        _ = 4 * γ ^ 2 * (star u ⬝ᵥ A₂ *ᵥ u).re * (star v ⬝ᵥ A₁ *ᵥ v).re := by
            rw [Real.sq_sqrt hA₂_nn, Real.sq_sqrt hA₁_nn]
    linarith
  have hrhs_nn : 0 ≤ 2 * γ * Real.sqrt (star u ⬝ᵥ A₂ *ᵥ u).re *
      Real.sqrt (star v ⬝ᵥ A₁ *ᵥ v).re := by
    have := hγ.1
    positivity
  nlinarith [norm_nonneg (star u ⬝ᵥ B *ᵥ v)]

private lemma imH_add_I_smul_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ) :
    imH (M + ((ε : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      imH M + (ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  simp only [imH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, smul_eq_mul, one_div_two_I]
  by_cases h : i = j
  · subst h
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    ring
  · have h' : j ≠ i := Ne.symm h
    simp only [h, h', ↓reduceIte, mul_zero, add_zero]

private lemma nonrecTensor_add_I_smul_one (M : Matrix (Fin 6) (Fin 6) ℂ) (ε : ℝ) :
    nonrecTensor (M + ((ε : ℂ) * Complex.I) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) =
      nonrecTensor M := by
  simp only [nonrecTensor, Matrix.mul_add, Matrix.transpose_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.transpose_one,
    Matrix.mul_one, Matrix.one_mul]
  abel

private lemma transposedMedium_add_I_smul_one (M : Matrix (Fin 6) (Fin 6) ℂ) (ε : ℝ) :
    transposedMedium (M + ((ε : ℂ) * Complex.I) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) =
      transposedMedium M + ((ε : ℂ) * Complex.I) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  simp only [transposedMedium, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    J6_mul_J6]

private lemma dissipQuad_add_I_smul_one (M : Matrix (Fin 6) (Fin 6) ℂ) (ε : ℝ) (ψ : Fin 6 → ℂ) :
    dissipQuad (M + ((ε : ℂ) * Complex.I) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) ψ =
      dissipQuad M ψ + ε * ∑ i : Fin 6, ‖ψ i‖ ^ 2 := by
  dsimp [dissipQuad]
  rw [imH_add_I_smul_one, quad_re_add_smul, Matrix.one_mulVec, dotProduct_star_self_re]

private lemma satisfiesPointwiseGamma_transposedMedium (M : Matrix (Fin 6) (Fin 6) ℂ)
    (hM : IsPassiveMatrix M) {γ : ℝ} (hγ : SatisfiesPointwiseGamma M γ) :
    SatisfiesPointwiseGamma (transposedMedium M) γ := by
  refine ⟨hγ.1, fun ψ₁ ψ₂ => ?_⟩
  have hpert : ∀ ε : ℝ, 0 < ε →
      ‖dotProduct ψ₁ ((nonrecTensor (transposedMedium M)).mulVec ψ₂)‖ ≤
        2 * γ * Real.sqrt (dissipQuad (transposedMedium M) ψ₁ + ε * ∑ i : Fin 6, ‖ψ₁ i‖ ^ 2) *
          Real.sqrt (dissipQuad (transposedMedium M) ψ₂ + ε * ∑ i : Fin 6, ‖ψ₂ i‖ ^ 2) := by
    intro ε hε
    let Mε := M + ((ε : ℂ) * Complex.I) • (1 : Matrix (Fin 6) (Fin 6) ℂ)
    have hDε : IsStrictPosHerm (imH Mε) := by
      refine ⟨imH_isHermitian Mε, fun x hx => ?_⟩
      change 0 < dissipQuad Mε x
      rw [dissipQuad_add_I_smul_one]
      have h1 : 0 ≤ dissipQuad M x := dissipQuad_nonneg hM x
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      have h2 : 0 < ∑ j : Fin 6, ‖x j‖ ^ 2 :=
        lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
          (Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i))
      nlinarith
    have hγ_ε : SatisfiesPointwiseGamma Mε γ := by
      refine ⟨hγ.1, fun φ₁ φ₂ => ?_⟩
      rw [nonrecTensor_add_I_smul_one]
      calc ‖dotProduct φ₁ ((nonrecTensor M).mulVec φ₂)‖
          ≤ 2 * γ * Real.sqrt (dissipQuad M φ₁) * Real.sqrt (dissipQuad M φ₂) := hγ.2 φ₁ φ₂
        _ ≤ 2 * γ * Real.sqrt (dissipQuad Mε φ₁) * Real.sqrt (dissipQuad Mε φ₂) := by
            have h1 : dissipQuad M φ₁ ≤ dissipQuad Mε φ₁ := by
              rw [dissipQuad_add_I_smul_one]
              have : 0 ≤ ε * ∑ i : Fin 6, ‖φ₁ i‖ ^ 2 :=
                mul_nonneg (le_of_lt hε) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              linarith
            have h2 : dissipQuad M φ₂ ≤ dissipQuad Mε φ₂ := by
              rw [dissipQuad_add_I_smul_one]
              have : 0 ≤ ε * ∑ i : Fin 6, ‖φ₂ i‖ ^ 2 :=
                mul_nonneg (le_of_lt hε) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              linarith
            have hs1 : Real.sqrt (dissipQuad M φ₁) ≤ Real.sqrt (dissipQuad Mε φ₁) :=
              Real.sqrt_le_sqrt h1
            have hs2 : Real.sqrt (dissipQuad M φ₂) ≤ Real.sqrt (dissipQuad Mε φ₂) :=
              Real.sqrt_le_sqrt h2
            have hγ0 := hγ.1
            have hsn1 : 0 ≤ Real.sqrt (dissipQuad M φ₁) := Real.sqrt_nonneg _
            have hsn2 : 0 ≤ Real.sqrt (dissipQuad M φ₂) := Real.sqrt_nonneg _
            have hsn1' : 0 ≤ Real.sqrt (dissipQuad Mε φ₁) := Real.sqrt_nonneg _
            have hstep1 : 2 * γ * Real.sqrt (dissipQuad M φ₁) ≤
                2 * γ * Real.sqrt (dissipQuad Mε φ₁) :=
              mul_le_mul_of_nonneg_left hs1 (by linarith)
            exact mul_le_mul hstep1 hs2 hsn2 (by positivity)
    have htr := (satisfiesPointwiseGamma_transposedMedium_of_strictPos Mε hDε hγ_ε).2 ψ₁ ψ₂
    rw [transposedMedium_add_I_smul_one, nonrecTensor_add_I_smul_one,
      dissipQuad_add_I_smul_one, dissipQuad_add_I_smul_one] at htr
    exact htr
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hr_tend : Filter.Tendsto r Filter.atTop (nhds 0) := tendsto_div_add_two 1
  let F : ℝ → ℝ := fun ε =>
    2 * γ * Real.sqrt (dissipQuad (transposedMedium M) ψ₁ + ε * ∑ i : Fin 6, ‖ψ₁ i‖ ^ 2) *
      Real.sqrt (dissipQuad (transposedMedium M) ψ₂ + ε * ∑ i : Fin 6, ‖ψ₂ i‖ ^ 2)
  have hF_cont : Continuous F := by
    refine Continuous.mul (Continuous.mul continuous_const ?_) ?_
    · exact Real.continuous_sqrt.comp (continuous_const.add (continuous_id.mul continuous_const))
    · exact Real.continuous_sqrt.comp (continuous_const.add (continuous_id.mul continuous_const))
  have hF_tend : Filter.Tendsto (F ∘ r) Filter.atTop (nhds (F 0)) :=
    (hF_cont.tendsto 0).comp hr_tend
  have hle : ‖dotProduct ψ₁ ((nonrecTensor (transposedMedium M)).mulVec ψ₂)‖ ≤ F 0 :=
    ge_of_tendsto hF_tend (Filter.Eventually.of_forall fun n => hpert (r n) (by dsimp [r]; positivity))
  simpa [F] using hle

/-- Exact transpose invariance `Γ_NR(ℳ̃) = Γ_NR(ℳ)` of the singular-safe pointwise
invariant (Section 2), valid even when `Im_H(ℳ)` is singular. -/
theorem gammaNR_transposedMedium (M : Matrix (Fin 6) (Fin 6) ℂ)
    (hM : IsPassiveMatrix M) :
    gammaNR (transposedMedium M) = gammaNR M := by
  simp only [gammaNR]
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨γ, rfl, hγ⟩
    refine ⟨γ, rfl, ?_⟩
    have hback := satisfiesPointwiseGamma_transposedMedium (transposedMedium M)
      (transposedMedium_isPassive M hM) hγ
    rwa [transposedMedium_transposedMedium] at hback
  · rintro ⟨γ, rfl, hγ⟩
    exact ⟨γ, rfl, satisfiesPointwiseGamma_transposedMedium M hM hγ⟩

/-! ## Private Helpers for Uniaxial Gyrotropic Reduction & Paired-Bloch Slabs -/

private lemma two_term_cs {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    Real.sqrt x₁ * Real.sqrt y₂ + Real.sqrt x₂ * Real.sqrt y₁ ≤
      Real.sqrt (x₁ + x₂) * Real.sqrt (y₁ + y₂) := by
  have h1 : (Real.sqrt x₁ * Real.sqrt y₂ + Real.sqrt x₂ * Real.sqrt y₁) ^ 2 ≤
      (Real.sqrt (x₁ + x₂) * Real.sqrt (y₁ + y₂)) ^ 2 := by
    have hsq1 : (Real.sqrt x₁) ^ 2 = x₁ := Real.sq_sqrt hx₁
    have hsq2 : (Real.sqrt x₂) ^ 2 = x₂ := Real.sq_sqrt hx₂
    have hsq3 : (Real.sqrt y₁) ^ 2 = y₁ := Real.sq_sqrt hy₁
    have hsq4 : (Real.sqrt y₂) ^ 2 = y₂ := Real.sq_sqrt hy₂
    have hsqL : (Real.sqrt (x₁ + x₂) * Real.sqrt (y₁ + y₂)) ^ 2 = (x₁ + x₂) * (y₁ + y₂) := by
      rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    have hdiff : (x₁ + x₂) * (y₁ + y₂) -
        (Real.sqrt x₁ * Real.sqrt y₂ + Real.sqrt x₂ * Real.sqrt y₁) ^ 2 =
        (Real.sqrt x₁ * Real.sqrt y₁ - Real.sqrt x₂ * Real.sqrt y₂) ^ 2 := by
      nlinarith [hsq1, hsq2, hsq3, hsq4]
    linarith [sq_nonneg (Real.sqrt x₁ * Real.sqrt y₁ - Real.sqrt x₂ * Real.sqrt y₂)]
  have hL_nn : 0 ≤ Real.sqrt x₁ * Real.sqrt y₂ + Real.sqrt x₂ * Real.sqrt y₁ := by positivity
  have hR_nn : 0 ≤ Real.sqrt (x₁ + x₂) * Real.sqrt (y₁ + y₂) := by positivity
  nlinarith [h1, hL_nn, hR_nn]

private lemma J6_diag_val (i : Fin 6) :
    (![1, 1, 1, -1, -1, -1] : Fin 6 → ℂ) i = if i.val < 3 then 1 else -1 := by
  fin_cases i <;> simp

private lemma nonrecTensor_electricMedium_apply (ε μ : Matrix (Fin 3) (Fin 3) ℂ)
    (hμT : μᵀ = μ) (i j : Fin 6) :
    nonrecTensor (electricMedium ε μ) i j =
      if hi : i.val < 3 then
        if hj : j.val < 3 then ε ⟨i.val, hi⟩ ⟨j.val, hj⟩ - ε ⟨j.val, hj⟩ ⟨i.val, hi⟩
        else 0
      else 0 := by
  simp only [nonrecTensor, J6, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.transpose_apply, J6_diag_val, electricMedium, Matrix.of_apply]
  split_ifs with hi hj
  · ring
  · ring
  · ring
  · have hμ : μ ⟨j.val - 3, by omega⟩ ⟨i.val - 3, by omega⟩ =
        μ ⟨i.val - 3, by omega⟩ ⟨j.val - 3, by omega⟩ := by
      have := congrFun (congrFun hμT ⟨i.val - 3, by omega⟩) ⟨j.val - 3, by omega⟩
      simpa [Matrix.transpose_apply] using this
    rw [hμ]
    ring

private lemma dotProduct_nonrecTensor_uniaxial (εp εm εpar : ℂ) (μ : Matrix (Fin 3) (Fin 3) ℂ)
    (hμT : μᵀ = μ) (ψ₁ ψ₂ : Fin 6 → ℂ) :
    dotProduct ψ₁ ((nonrecTensor (electricMedium (uniaxialGyroEps εp εm εpar) μ)).mulVec ψ₂) =
      Complex.I * (εp - εm) * (ψ₁ 0 * ψ₂ 1 - ψ₁ 1 * ψ₂ 0) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_six,
    nonrecTensor_electricMedium_apply _ _ hμT, uniaxialGyroEps]
  norm_num
  ring

private lemma imH_electricMedium_apply (ε μ : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 6) :
    imH (electricMedium ε μ) i j =
      if hi : i.val < 3 then
        if hj : j.val < 3 then imH ε ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < 3 then 0 else imH μ ⟨i.val - 3, by omega⟩ ⟨j.val - 3, by omega⟩ := by
  simp only [imH, electricMedium, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma dissipQuad_electricMedium (ε μ : Matrix (Fin 3) (Fin 3) ℂ) (ψ : Fin 6 → ℂ) :
    dissipQuad (electricMedium ε μ) ψ =
      dissipQuad ε (fun i : Fin 3 => ψ ⟨i.val, by omega⟩) +
      dissipQuad μ (fun i : Fin 3 => ψ ⟨i.val + 3, by omega⟩) := by
  dsimp [dissipQuad]
  rw [← Complex.add_re]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_six, Fin.sum_univ_three,
    imH_electricMedium_apply]
  norm_num
  ring

private lemma dissipQuad_uniaxialGyroEps (εp εm εpar : ℂ) (φ : Fin 3 → ℂ) :
    dissipQuad (uniaxialGyroEps εp εm εpar) φ =
      (εp.im / 2) * ‖φ 0 + Complex.I * φ 1‖ ^ 2 +
      (εm.im / 2) * ‖φ 0 - Complex.I * φ 1‖ ^ 2 +
      εpar.im * ‖φ 2‖ ^ 2 := by
  simp only [dissipQuad, dotProduct, Matrix.mulVec, Fin.sum_univ_three, imH, uniaxialGyroEps,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul, one_div_two_I,
    Complex.sq_norm, Complex.normSq_apply, Pi.star_apply, Complex.star_def]
  simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
    map_ofNat]
  ring

/-- Uniaxial gyrotropic reduction of `Γ_NR` (Eq. (5)), in both circular and Cartesian forms. -/
theorem gammaNR_uniaxial_gyrotropic (εp εm εpar : ℂ) (μ : Matrix (Fin 3) (Fin 3) ℂ)
    (hμT : μᵀ = μ) (hμP : IsPassiveMatrix μ)
    (hp : 0 < εp.im) (hm : 0 < εm.im) (hpar : 0 ≤ εpar.im) :
    let ε := uniaxialGyroEps εp εm εpar
    let εxx := (εp + εm) / 2
    let εa := (εp - εm) / 2
    gammaNR (electricMedium ε μ) = ENNReal.ofReal (‖εp - εm‖ / (2 * Real.sqrt (εp.im * εm.im))) ∧
    ‖εp - εm‖ / (2 * Real.sqrt (εp.im * εm.im)) =
      ‖εa‖ / Real.sqrt (εxx.im ^ 2 - εa.im ^ 2) := by
  dsimp only
  set ε := uniaxialGyroEps εp εm εpar
  set εxx := (εp + εm) / 2
  set εa := (εp - εm) / 2
  set M := electricMedium ε μ
  set γ₀ := ‖εp - εm‖ / (2 * Real.sqrt (εp.im * εm.im))
  have hsqpm : 0 < Real.sqrt (εp.im * εm.im) := Real.sqrt_pos.mpr (mul_pos hp hm)
  have hγ₀_nn : 0 ≤ γ₀ := by positivity
  constructor
  · have hSat : SatisfiesPointwiseGamma M γ₀ := by
      refine ⟨hγ₀_nn, fun ψ₁ ψ₂ => ?_⟩
      rw [dotProduct_nonrecTensor_uniaxial εp εm εpar μ hμT ψ₁ ψ₂]
      set u₁ := ψ₁ 0 + Complex.I * ψ₁ 1
      set v₁ := ψ₁ 0 - Complex.I * ψ₁ 1
      set u₂ := ψ₂ 0 + Complex.I * ψ₂ 1
      set v₂ := ψ₂ 0 - Complex.I * ψ₂ 1
      have hdet_id : 2 * (ψ₁ 0 * ψ₂ 1 - ψ₁ 1 * ψ₂ 0) = Complex.I * (u₁ * v₂ - v₁ * u₂) := by
        dsimp [u₁, v₁, u₂, v₂]
        linear_combination (ψ₁ 0 * ψ₂ 1 - ψ₁ 1 * ψ₂ 0) * (-2 * (Complex.I_mul_I.symm))
      have hnorm_lhs : ‖Complex.I * (εp - εm) * (ψ₁ 0 * ψ₂ 1 - ψ₁ 1 * ψ₂ 0)‖ ≤
          (‖εp - εm‖ / 2) * (‖u₁‖ * ‖v₂‖ + ‖v₁‖ * ‖u₂‖) := by
        have h1 : ‖Complex.I * (εp - εm) * (ψ₁ 0 * ψ₂ 1 - ψ₁ 1 * ψ₂ 0)‖ =
            ‖εp - εm‖ * ‖ψ₁ 0 * ψ₂ 1 - ψ₁ 1 * ψ₂ 0‖ := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
        have h2 : 2 * ‖ψ₁ 0 * ψ₂ 1 - ψ₁ 1 * ψ₂ 0‖ = ‖u₁ * v₂ - v₁ * u₂‖ := by
          have := congrArg norm hdet_id
          simpa [norm_mul, Complex.norm_I, Complex.norm_ofNat] using this
        have h3 : ‖u₁ * v₂ - v₁ * u₂‖ ≤ ‖u₁‖ * ‖v₂‖ + ‖v₁‖ * ‖u₂‖ := by
          calc ‖u₁ * v₂ - v₁ * u₂‖
              ≤ ‖u₁ * v₂‖ + ‖v₁ * u₂‖ := norm_sub_le _ _
            _ = ‖u₁‖ * ‖v₂‖ + ‖v₁‖ * ‖u₂‖ := by rw [norm_mul, norm_mul]
        nlinarith [norm_nonneg (εp - εm)]
      have hd_ge : ∀ ψ : Fin 6 → ℂ,
          (εp.im / 2) * ‖ψ 0 + Complex.I * ψ 1‖ ^ 2 +
            (εm.im / 2) * ‖ψ 0 - Complex.I * ψ 1‖ ^ 2 ≤ dissipQuad M ψ := by
        intro ψ
        rw [dissipQuad_electricMedium, dissipQuad_uniaxialGyroEps]
        have hμ0 : 0 ≤ dissipQuad μ (fun i : Fin 3 => ψ ⟨i.val + 3, by omega⟩) :=
          dissipQuad_nonneg hμP _
        have hpar0 : 0 ≤ εpar.im * ‖ψ 2‖ ^ 2 := mul_nonneg hpar (sq_nonneg _)
        change (εp.im / 2) * ‖ψ 0 + Complex.I * ψ 1‖ ^ 2 +
          (εm.im / 2) * ‖ψ 0 - Complex.I * ψ 1‖ ^ 2 ≤
          ((εp.im / 2) * ‖ψ 0 + Complex.I * ψ 1‖ ^ 2 +
            (εm.im / 2) * ‖ψ 0 - Complex.I * ψ 1‖ ^ 2 + εpar.im * ‖ψ 2‖ ^ 2) +
            dissipQuad μ (fun i : Fin 3 => ψ ⟨i.val + 3, by omega⟩)
        linarith
      have hcs : Real.sqrt (εp.im * εm.im) * (‖u₁‖ * ‖v₂‖ + ‖v₁‖ * ‖u₂‖) ≤
          2 * Real.sqrt (dissipQuad M ψ₁) * Real.sqrt (dissipQuad M ψ₂) := by
        have hx₁ : 0 ≤ (εp.im / 2) * ‖u₁‖ ^ 2 := by positivity
        have hx₂ : 0 ≤ (εm.im / 2) * ‖v₁‖ ^ 2 := by positivity
        have hy₁ : 0 ≤ (εp.im / 2) * ‖u₂‖ ^ 2 := by positivity
        have hy₂ : 0 ≤ (εm.im / 2) * ‖v₂‖ ^ 2 := by positivity
        have h2t := two_term_cs hx₁ hx₂ hy₁ hy₂
        have hlhs_eq : Real.sqrt ((εp.im / 2) * ‖u₁‖ ^ 2) * Real.sqrt ((εm.im / 2) * ‖v₂‖ ^ 2) +
            Real.sqrt ((εm.im / 2) * ‖v₁‖ ^ 2) * Real.sqrt ((εp.im / 2) * ‖u₂‖ ^ 2) =
            (Real.sqrt (εp.im * εm.im) / 2) * (‖u₁‖ * ‖v₂‖ + ‖v₁‖ * ‖u₂‖) := by
          have ha : Real.sqrt ((εp.im / 2) * ‖u₁‖ ^ 2) =
              Real.sqrt (εp.im / 2) * ‖u₁‖ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
          have hb : Real.sqrt ((εm.im / 2) * ‖v₂‖ ^ 2) =
              Real.sqrt (εm.im / 2) * ‖v₂‖ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
          have hc : Real.sqrt ((εm.im / 2) * ‖v₁‖ ^ 2) =
              Real.sqrt (εm.im / 2) * ‖v₁‖ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
          have hd : Real.sqrt ((εp.im / 2) * ‖u₂‖ ^ 2) =
              Real.sqrt (εp.im / 2) * ‖u₂‖ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
          have hprod : Real.sqrt (εp.im / 2) * Real.sqrt (εm.im / 2) =
              Real.sqrt (εp.im * εm.im) / 2 := by
            rw [← Real.sqrt_mul (by positivity)]
            have : εp.im / 2 * (εm.im / 2) = (εp.im * εm.im) / 4 := by ring
            rw [this, Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          rw [ha, hb, hc, hd]
          calc Real.sqrt (εp.im / 2) * ‖u₁‖ * (Real.sqrt (εm.im / 2) * ‖v₂‖) +
                Real.sqrt (εm.im / 2) * ‖v₁‖ * (Real.sqrt (εp.im / 2) * ‖u₂‖)
              = (Real.sqrt (εp.im / 2) * Real.sqrt (εm.im / 2)) *
                  (‖u₁‖ * ‖v₂‖ + ‖v₁‖ * ‖u₂‖) := by ring
            _ = (Real.sqrt (εp.im * εm.im) / 2) * (‖u₁‖ * ‖v₂‖ + ‖v₁‖ * ‖u₂‖) := by rw [hprod]
        rw [hlhs_eq] at h2t
        have hstep : Real.sqrt ((εp.im / 2) * ‖u₁‖ ^ 2 + (εm.im / 2) * ‖v₁‖ ^ 2) *
            Real.sqrt ((εp.im / 2) * ‖u₂‖ ^ 2 + (εm.im / 2) * ‖v₂‖ ^ 2) ≤
            Real.sqrt (dissipQuad M ψ₁) * Real.sqrt (dissipQuad M ψ₂) :=
          mul_le_mul (Real.sqrt_le_sqrt (hd_ge ψ₁)) (Real.sqrt_le_sqrt (hd_ge ψ₂))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        linarith
      calc ‖Complex.I * (εp - εm) * (ψ₁ 0 * ψ₂ 1 - ψ₁ 1 * ψ₂ 0)‖
          ≤ (‖εp - εm‖ / 2) * (‖u₁‖ * ‖v₂‖ + ‖v₁‖ * ‖u₂‖) := hnorm_lhs
        _ = (‖εp - εm‖ / (2 * Real.sqrt (εp.im * εm.im))) *
              (Real.sqrt (εp.im * εm.im) * (‖u₁‖ * ‖v₂‖ + ‖v₁‖ * ‖u₂‖)) := by
            field_simp [ne_of_gt hsqpm]
        _ ≤ (‖εp - εm‖ / (2 * Real.sqrt (εp.im * εm.im))) *
              (2 * Real.sqrt (dissipQuad M ψ₁) * Real.sqrt (dissipQuad M ψ₂)) :=
            mul_le_mul_of_nonneg_left hcs hγ₀_nn
        _ = 2 * γ₀ * Real.sqrt (dissipQuad M ψ₁) * Real.sqrt (dissipQuad M ψ₂) := by ring
    have hLower : ∀ γ : ℝ, SatisfiesPointwiseGamma M γ → γ₀ ≤ γ := by
      intro γ hγ
      let ψ₁ : Fin 6 → ℂ := ![1, -Complex.I, 0, 0, 0, 0]
      let ψ₂ : Fin 6 → ℂ := ![1, Complex.I, 0, 0, 0, 0]
      have h := hγ.2 ψ₁ ψ₂
      rw [dotProduct_nonrecTensor_uniaxial εp εm εpar μ hμT ψ₁ ψ₂] at h
      have hlhs : ‖Complex.I * (εp - εm) * (ψ₁ 0 * ψ₂ 1 - ψ₁ 1 * ψ₂ 0)‖ = 2 * ‖εp - εm‖ := by
        have h1 : ψ₁ 0 * ψ₂ 1 - ψ₁ 1 * ψ₂ 0 = 2 * Complex.I := by
          simp [ψ₁, ψ₂]; ring
        rw [h1, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_I, mul_one]
        norm_num
        ring
      have hμ_zero : dissipQuad μ (fun _ : Fin 3 => (0 : ℂ)) = 0 := by
        simp [dissipQuad, dotProduct, Matrix.mulVec]
      have hd1 : dissipQuad M ψ₁ = 2 * εp.im := by
        rw [dissipQuad_electricMedium, dissipQuad_uniaxialGyroEps]
        have hzero : (fun i : Fin 3 => ψ₁ ⟨i.val + 3, by omega⟩) = fun _ => 0 := by
          ext i; fin_cases i <;> rfl
        rw [hzero, hμ_zero, add_zero]
        change (εp.im / 2) * ‖ψ₁ 0 + Complex.I * ψ₁ 1‖ ^ 2 +
          (εm.im / 2) * ‖ψ₁ 0 - Complex.I * ψ₁ 1‖ ^ 2 +
          εpar.im * ‖ψ₁ 2‖ ^ 2 = 2 * εp.im
        have h1 : ψ₁ 0 + Complex.I * ψ₁ 1 = 2 := by
          dsimp [ψ₁]; ring_nf; rw [Complex.I_sq]; norm_num
        have h2 : ψ₁ 0 - Complex.I * ψ₁ 1 = 0 := by
          dsimp [ψ₁]; ring_nf; rw [Complex.I_sq]; norm_num
        have h3 : ψ₁ 2 = 0 := rfl
        rw [h1, h2, h3]
        norm_num
        ring
      have hd2 : dissipQuad M ψ₂ = 2 * εm.im := by
        rw [dissipQuad_electricMedium, dissipQuad_uniaxialGyroEps]
        have hzero : (fun i : Fin 3 => ψ₂ ⟨i.val + 3, by omega⟩) = fun _ => 0 := by
          ext i; fin_cases i <;> rfl
        rw [hzero, hμ_zero, add_zero]
        change (εp.im / 2) * ‖ψ₂ 0 + Complex.I * ψ₂ 1‖ ^ 2 +
          (εm.im / 2) * ‖ψ₂ 0 - Complex.I * ψ₂ 1‖ ^ 2 +
          εpar.im * ‖ψ₂ 2‖ ^ 2 = 2 * εm.im
        have h1 : ψ₂ 0 + Complex.I * ψ₂ 1 = 0 := by
          dsimp [ψ₂]; ring_nf; rw [Complex.I_sq]; norm_num
        have h2 : ψ₂ 0 - Complex.I * ψ₂ 1 = 2 := by
          dsimp [ψ₂]; ring_nf; rw [Complex.I_sq]; norm_num
        have h3 : ψ₂ 2 = 0 := rfl
        rw [h1, h2, h3]
        norm_num
        ring
      rw [hlhs, hd1, hd2] at h
      have hsqprod : Real.sqrt (2 * εp.im) * Real.sqrt (2 * εm.im) =
          2 * Real.sqrt (εp.im * εm.im) := by
        rw [← Real.sqrt_mul (by positivity)]
        have : 2 * εp.im * (2 * εm.im) = 2 ^ 2 * (εp.im * εm.im) := by ring
        rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      have hbound : 2 * ‖εp - εm‖ ≤ 4 * γ * Real.sqrt (εp.im * εm.im) := by
        calc 2 * ‖εp - εm‖
            ≤ 2 * γ * Real.sqrt (2 * εp.im) * Real.sqrt (2 * εm.im) := h
          _ = 2 * γ * (Real.sqrt (2 * εp.im) * Real.sqrt (2 * εm.im)) := by ring
          _ = 2 * γ * (2 * Real.sqrt (εp.im * εm.im)) := by rw [hsqprod]
          _ = 4 * γ * Real.sqrt (εp.im * εm.im) := by ring
      dsimp [γ₀]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (εp.im * εm.im))]
      linarith
    apply le_antisymm
    · exact sInf_le ⟨γ₀, rfl, hSat⟩
    · refine le_sInf fun g hg => ?_
      rcases hg with ⟨γ, rfl, hγ⟩
      exact ENNReal.ofReal_le_ofReal (hLower γ hγ)
  · have hnorm_a : ‖εa‖ = ‖εp - εm‖ / 2 := by
      dsimp [εa]
      rw [norm_div]
      norm_num
    have him_eq : εxx.im ^ 2 - εa.im ^ 2 = εp.im * εm.im := by
      dsimp [εxx, εa]
      simp [Complex.add_im, Complex.sub_im, Complex.div_ofNat_im]
      ring
    rw [hnorm_a, him_eq, div_div]

/-! ## Theorem 1(1): Dual Singular-Safe Bilinear Bounds & Douglas Factorization -/

/-- Theorem 1(1a) (Eq. (3.1)): Master singular-safe bilinear nonreciprocity bound derived
from the full-domain weak `H(curl)` Poynting energy conservation (Monk 2003 Thm 3.31; Kong 1972)
and bianisotropic Lorentz volume identity (Kong 1972; Asadchy et al. 2020) on `B_R`, explicitly
proving Theorem 1 Proof Step 1's restriction to the nonreciprocal support `Ω_NR`. -/
theorem theorem1_bilinear_from_poynting_lorentz
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Ω_NR : Set Ω) (hΩ_meas : MeasurableSet Ω_NR)
    (J : RealStructure H) (S : H →L[ℂ] H)
    (ω Γ : ℝ) (hω : 0 < ω) (hΓ : 0 ≤ Γ)
    (M : Ω → Matrix (Fin 6) (Fin 6) ℂ)
    (Ψ : H → Ω → (Fin 6 → ℂ))
    (hPass : ∀ᵐ r ∂μ, IsPassiveMatrix (M r))
    (hGamma : ∀ᵐ r ∂(μ.restrict Ω_NR), SatisfiesPointwiseGamma (M r) Γ)
    (hRecipOut : ∀ᵐ r ∂(μ.restrict Ω_NRᶜ), nonrecTensor (M r) = 0)
    (hPoynting : ∀ a : H,
      Integrable (fun r => dissipQuad (M r) (Ψ a r)) μ ∧
      ω * ∫ r, dissipQuad (M r) (Ψ a r) ∂μ = ‖a‖ ^ 2 - ‖S a‖ ^ 2)
    (hLorentz : ∀ a b : H,
      Integrable (fun r => dotProduct (Ψ a r) ((nonrecTensor (M r)).mulVec (Ψ b r))) μ ∧
      bilForm J a ((S - opTranspose J S) b) =
        (Complex.I * (ω : ℂ) / 2) *
          ∫ r, dotProduct (Ψ a r) ((nonrecTensor (M r)).mulVec (Ψ b r)) ∂μ) :
    HasBilinearNRBound J S Γ := by
  let μNR : Measure Ω := μ.restrict Ω_NR
  have hM : ∀ᵐ r ∂μNR, IsPassiveMatrix (M r) ∧ SatisfiesPointwiseGamma (M r) Γ :=
    (ae_restrict_of_ae hPass).and hGamma
  have hPoyntingNR : ∀ a : H,
      Integrable (fun r => dissipQuad (M r) (Ψ a r)) μNR ∧
      ω * ∫ r, dissipQuad (M r) (Ψ a r) ∂μNR ≤ ‖a‖ ^ 2 - ‖S a‖ ^ 2 := by
    intro a
    refine ⟨(hPoynting a).1.restrict, ?_⟩
    have hle : ∫ r in Ω_NR, dissipQuad (M r) (Ψ a r) ∂μ ≤
        ∫ r, dissipQuad (M r) (Ψ a r) ∂μ :=
      MeasureTheory.setIntegral_le_integral (hPoynting a).1
        (hPass.mono fun r hr => dissipQuad_nonneg hr (Ψ a r))
    calc ω * ∫ r, dissipQuad (M r) (Ψ a r) ∂μNR
        ≤ ω * ∫ r, dissipQuad (M r) (Ψ a r) ∂μ := mul_le_mul_of_nonneg_left hle hω.le
      _ = ‖a‖ ^ 2 - ‖S a‖ ^ 2 := (hPoynting a).2
  have hLorentzNR : ∀ a b : H,
      Integrable (fun r => dotProduct (Ψ a r) ((nonrecTensor (M r)).mulVec (Ψ b r))) μNR ∧
      bilForm J a ((S - opTranspose J S) b) =
        (Complex.I * (ω : ℂ) / 2) *
          ∫ r, dotProduct (Ψ a r) ((nonrecTensor (M r)).mulVec (Ψ b r)) ∂μNR := by
    intro a b
    refine ⟨(hLorentz a b).1.restrict, ?_⟩
    let hfun : Ω → ℂ := fun r => dotProduct (Ψ a r) ((nonrecTensor (M r)).mulVec (Ψ b r))
    have hcompl0 : ∫ r in Ω_NRᶜ, hfun r ∂μ = 0 := by
      apply MeasureTheory.integral_eq_zero_of_ae
      filter_upwards [hRecipOut] with r hr
      simp [hfun, hr]
    have hsplit : ∫ r, hfun r ∂μ = ∫ r in Ω_NR, hfun r ∂μ := by
      have hadd := MeasureTheory.integral_add_compl hΩ_meas (hLorentz a b).1
      rw [hcompl0, add_zero] at hadd
      exact hadd.symm
    rw [(hLorentz a b).2, hsplit]
  have hint_nn : ∀ a : H, 0 ≤ ∫ r, dissipQuad (M r) (Ψ a r) ∂μNR := fun a =>
    MeasureTheory.integral_nonneg_of_ae (hM.mono fun r hr => dissipQuad_nonneg hr.1 (Ψ a r))
  refine ⟨hΓ, fun x => ?_, fun a b => ?_⟩
  · have h1 : 0 ≤ ω * ∫ r, dissipQuad (M r) (Ψ x r) ∂μNR :=
      mul_nonneg (le_of_lt hω) (hint_nn x)
    have h2 : ω * ∫ r, dissipQuad (M r) (Ψ x r) ∂μNR ≤ ‖x‖ ^ 2 - ‖S x‖ ^ 2 := (hPoyntingNR x).2
    nlinarith [norm_nonneg (S x), norm_nonneg x]
  · set f : Ω → ℝ := fun r => dissipQuad (M r) (Ψ a r)
    set g : Ω → ℝ := fun r => dissipQuad (M r) (Ψ b r)
    set h : Ω → ℂ := fun r => dotProduct (Ψ a r) ((nonrecTensor (M r)).mulVec (Ψ b r))
    set Ia : ℝ := ∫ r, f r ∂μNR
    set Ib : ℝ := ∫ r, g r ∂μNR
    set Jint : ℝ := ∫ r, ‖h r‖ ∂μNR
    have hIa : 0 ≤ Ia := hint_nn a
    have hIb : 0 ≤ Ib := hint_nn b
    have hf_int : Integrable f μNR := (hPoyntingNR a).1
    have hg_int : Integrable g μNR := (hPoyntingNR b).1
    have hh_int : Integrable h μNR := (hLorentzNR a b).1
    have hAMGM : ∀ t : ℝ, 0 < t → Jint ≤ Γ * (t * Ia + t⁻¹ * Ib) := by
      intro t ht
      have hae : (fun r => ‖h r‖) ≤ᵐ[μNR] (fun r => Γ * (t * f r + t⁻¹ * g r)) := by
        refine hM.mono fun r hr => ?_
        have hfr : 0 ≤ f r := dissipQuad_nonneg hr.1 (Ψ a r)
        have hgr : 0 ≤ g r := dissipQuad_nonneg hr.1 (Ψ b r)
        have hpt : ‖h r‖ ≤ 2 * Γ * Real.sqrt (f r) * Real.sqrt (g r) :=
          hr.2.2 (Ψ a r) (Ψ b r)
        have hsq : 2 * Real.sqrt (f r) * Real.sqrt (g r) ≤ t * f r + t⁻¹ * g r := by
          have h0 : 0 ≤ (Real.sqrt t * Real.sqrt (f r) - Real.sqrt t⁻¹ * Real.sqrt (g r)) ^ 2 :=
            sq_nonneg _
          have hprod : Real.sqrt t * Real.sqrt t⁻¹ = 1 := by
            rw [← Real.sqrt_mul (le_of_lt ht), mul_inv_cancel₀ (ne_of_gt ht), Real.sqrt_one]
          have hsq1 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
          have hsq2 : (Real.sqrt t⁻¹) ^ 2 = t⁻¹ := Real.sq_sqrt (le_of_lt (inv_pos.mpr ht))
          have hsq3 : (Real.sqrt (f r)) ^ 2 = f r := Real.sq_sqrt hfr
          have hsq4 : (Real.sqrt (g r)) ^ 2 = g r := Real.sq_sqrt hgr
          have hexp : (Real.sqrt t * Real.sqrt (f r) - Real.sqrt t⁻¹ * Real.sqrt (g r)) ^ 2 =
              t * f r + t⁻¹ * g r - 2 * Real.sqrt (f r) * Real.sqrt (g r) := by
            calc (Real.sqrt t * Real.sqrt (f r) - Real.sqrt t⁻¹ * Real.sqrt (g r)) ^ 2
                = (Real.sqrt t) ^ 2 * (Real.sqrt (f r)) ^ 2 +
                  (Real.sqrt t⁻¹) ^ 2 * (Real.sqrt (g r)) ^ 2 -
                  2 * (Real.sqrt t * Real.sqrt t⁻¹) * Real.sqrt (f r) * Real.sqrt (g r) := by ring
              _ = t * f r + t⁻¹ * g r - 2 * Real.sqrt (f r) * Real.sqrt (g r) := by
                  rw [hsq1, hsq2, hsq3, hsq4, hprod]; ring
          linarith
        nlinarith
      have hrhs_int : Integrable (fun r => Γ * (t * f r + t⁻¹ * g r)) μNR :=
        ((hf_int.const_mul t).add (hg_int.const_mul t⁻¹)).const_mul Γ
      calc Jint
          ≤ ∫ r, Γ * (t * f r + t⁻¹ * g r) ∂μNR :=
            MeasureTheory.integral_mono_ae hh_int.norm hrhs_int hae
        _ = Γ * ∫ r, (t * f r + t⁻¹ * g r) ∂μNR := MeasureTheory.integral_const_mul Γ _
        _ = Γ * ((∫ r, t * f r ∂μNR) + ∫ r, t⁻¹ * g r ∂μNR) := by
            rw [MeasureTheory.integral_add (hf_int.const_mul t) (hg_int.const_mul t⁻¹)]
        _ = Γ * (t * Ia + t⁻¹ * Ib) := by
            rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    have hJint_le : Jint ≤ 2 * Γ * Real.sqrt (Ia * Ib) := by
      by_cases hIa0 : Ia = 0
      · rw [hIa0, zero_mul, Real.sqrt_zero, mul_zero]
        by_contra hpos
        push Not at hpos
        by_cases hGIb : Γ * Ib = 0
        · have h1 := hAMGM 1 zero_lt_one
          rw [hIa0, mul_zero, zero_add, inv_one, one_mul, hGIb] at h1
          linarith
        · have hGIb_pos : 0 < Γ * Ib :=
            lt_of_le_of_ne (mul_nonneg hΓ hIb) (Ne.symm hGIb)
          have h1 := hAMGM (2 * (Γ * Ib) / Jint) (div_pos (by linarith) hpos)
          rw [hIa0, mul_zero, zero_add] at h1
          have hΓ_ne : Γ ≠ 0 := left_ne_zero_of_mul hGIb
          have hIb_ne : Ib ≠ 0 := right_ne_zero_of_mul hGIb
          have hcalc : Γ * ((2 * (Γ * Ib) / Jint)⁻¹ * Ib) = Jint / 2 := by
            field_simp [ne_of_gt hpos, hΓ_ne, hIb_ne]
          linarith
      · by_cases hIb0 : Ib = 0
        · rw [hIb0, mul_zero, Real.sqrt_zero, mul_zero]
          by_contra hpos
          push Not at hpos
          by_cases hGIa : Γ * Ia = 0
          · have h1 := hAMGM 1 zero_lt_one
            rw [hIb0, mul_zero, add_zero, one_mul, hGIa] at h1
            linarith
          · have hGIa_pos : 0 < Γ * Ia :=
              lt_of_le_of_ne (mul_nonneg hΓ hIa) (Ne.symm hGIa)
            have h1 := hAMGM (Jint / (2 * (Γ * Ia))) (div_pos hpos (by linarith))
            rw [hIb0, mul_zero, add_zero] at h1
            have hΓ_ne : Γ ≠ 0 := left_ne_zero_of_mul hGIa
            have hIa_ne : Ia ≠ 0 := right_ne_zero_of_mul hGIa
            have hcalc : Γ * (Jint / (2 * (Γ * Ia)) * Ia) = Jint / 2 := by
              field_simp [hΓ_ne, hIa_ne]
            linarith
        · have hIap : 0 < Ia := lt_of_le_of_ne hIa (Ne.symm hIa0)
          have hIbp : 0 < Ib := lt_of_le_of_ne hIb (Ne.symm hIb0)
          let t := Real.sqrt (Ib / Ia)
          have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hIbp hIap)
          have h1 := hAMGM t ht
          have htIa : t * Ia = Real.sqrt (Ia * Ib) := by
            dsimp [t]
            rw [Real.sqrt_div (le_of_lt hIbp), div_mul_eq_mul_div,
              div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hIap)),
              Real.sqrt_mul (le_of_lt hIap)]
            calc Real.sqrt Ib * Ia
                = Real.sqrt Ib * (Real.sqrt Ia * Real.sqrt Ia) := by
                    rw [Real.mul_self_sqrt (le_of_lt hIap)]
              _ = Real.sqrt Ia * Real.sqrt Ib * Real.sqrt Ia := by ring
          have htIb : t⁻¹ * Ib = Real.sqrt (Ia * Ib) := by
            dsimp [t]
            rw [Real.sqrt_div (le_of_lt hIbp), inv_div, div_mul_eq_mul_div,
              div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hIbp)),
              Real.sqrt_mul (le_of_lt hIap)]
            calc Real.sqrt Ia * Ib
                = Real.sqrt Ia * (Real.sqrt Ib * Real.sqrt Ib) := by
                    rw [Real.mul_self_sqrt (le_of_lt hIbp)]
              _ = Real.sqrt Ia * Real.sqrt Ib * Real.sqrt Ib := by ring
          rw [htIa, htIb] at h1
          linarith
    have hcoeff : ‖Complex.I * (ω : ℂ) / 2‖ = ω / 2 := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hω]
      norm_num
    have hsqrt_ω : ω * Real.sqrt (Ia * Ib) =
        Real.sqrt (ω * Ia) * Real.sqrt (ω * Ib) := by
      rw [← Real.sqrt_mul (mul_nonneg (le_of_lt hω) hIa)]
      have : ω * Ia * (ω * Ib) = ω ^ 2 * (Ia * Ib) := by ring
      rw [this, Real.sqrt_mul (sq_nonneg ω), Real.sqrt_sq (le_of_lt hω)]
    calc ‖bilForm J a ((S - opTranspose J S) b)‖
        = ‖(Complex.I * (ω : ℂ) / 2) * ∫ r, h r ∂μNR‖ := by rw [(hLorentzNR a b).2]
      _ = (ω / 2) * ‖∫ r, h r ∂μNR‖ := by rw [norm_mul, hcoeff]
      _ ≤ (ω / 2) * Jint :=
          mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm h) (by positivity)
      _ ≤ (ω / 2) * (2 * Γ * Real.sqrt (Ia * Ib)) :=
          mul_le_mul_of_nonneg_left hJint_le (by positivity)
      _ = Γ * (ω * Real.sqrt (Ia * Ib)) := by ring
      _ = Γ * Real.sqrt (ω * Ia) * Real.sqrt (ω * Ib) := by rw [hsqrt_ω]; ring
      _ ≤ Γ * Real.sqrt (‖a‖ ^ 2 - ‖S a‖ ^ 2) * Real.sqrt (‖b‖ ^ 2 - ‖S b‖ ^ 2) := by
          have hs1 : Real.sqrt (ω * Ia) ≤ Real.sqrt (‖a‖ ^ 2 - ‖S a‖ ^ 2) :=
            Real.sqrt_le_sqrt (hPoyntingNR a).2
          have hs2 : Real.sqrt (ω * Ib) ≤ Real.sqrt (‖b‖ ^ 2 - ‖S b‖ ^ 2) :=
            Real.sqrt_le_sqrt (hPoyntingNR b).2
          exact mul_le_mul (mul_le_mul_of_nonneg_left hs1 hΓ) hs2
            (Real.sqrt_nonneg _) (mul_nonneg hΓ (Real.sqrt_nonneg _))

/-- Theorem 1(1b) (Eq. (3.2)): Dual bilinear bound obtained from the transposed medium `ℳ̃`
with `S(ℳ̃) = Sᵀ` (Kong 1972; Asadchy et al. 2020) and proved `Γ_NR(ℳ̃) = Γ_NR(ℳ)` and
proved `B_R → Ω_NR` restriction. -/
theorem theorem1_dual_bilinear_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Ω_NR : Set Ω) (hΩ_meas : MeasurableSet Ω_NR)
    (J : RealStructure H) (S : H →L[ℂ] H)
    (ω Γ : ℝ) (hω : 0 < ω) (hΓ : 0 ≤ Γ)
    (M : Ω → Matrix (Fin 6) (Fin 6) ℂ)
    (Ψ_tilde : H → Ω → (Fin 6 → ℂ))
    (hPass : ∀ᵐ r ∂μ, IsPassiveMatrix (M r))
    (hGamma : ∀ᵐ r ∂(μ.restrict Ω_NR), SatisfiesPointwiseGamma (M r) Γ)
    (hRecipOut : ∀ᵐ r ∂(μ.restrict Ω_NRᶜ), nonrecTensor (M r) = 0)
    (hPoynting_tilde : ∀ a : H,
      Integrable (fun r => dissipQuad (transposedMedium (M r)) (Ψ_tilde a r)) μ ∧
      ω * ∫ r, dissipQuad (transposedMedium (M r)) (Ψ_tilde a r) ∂μ =
        ‖a‖ ^ 2 - ‖opTranspose J S a‖ ^ 2)
    (hLorentz_tilde : ∀ a b : H,
      Integrable (fun r =>
        dotProduct (Ψ_tilde a r) ((nonrecTensor (transposedMedium (M r))).mulVec (Ψ_tilde b r))) μ ∧
      bilForm J a ((opTranspose J S - S) b) =
        (Complex.I * (ω : ℂ) / 2) *
          ∫ r, dotProduct (Ψ_tilde a r)
            ((nonrecTensor (transposedMedium (M r))).mulVec (Ψ_tilde b r)) ∂μ) :
    HasBilinearNRBound J (opTranspose J S) Γ := by
  refine theorem1_bilinear_from_poynting_lorentz μ Ω_NR hΩ_meas J (opTranspose J S) ω Γ hω hΓ
    (fun r => transposedMedium (M r)) Ψ_tilde ?_ ?_ ?_ hPoynting_tilde ?_
  · exact hPass.mono fun r hr => transposedMedium_isPassive (M r) hr
  · exact ((ae_restrict_of_ae hPass).and hGamma).mono fun r hr =>
      satisfiesPointwiseGamma_transposedMedium (M r) hr.1 hr.2
  · exact hRecipOut.mono fun r hr => by rw [nonrecTensor_transposedMedium, hr, neg_zero]
  · intro a b
    rw [opTranspose_opTranspose]
    exact hLorentz_tilde a b

/-! ## Private Helpers for Singular-Safe Douglas Factorization -/

private lemma extend_to_closure
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (S : Submodule ℂ E) (f : S →ₗ[ℂ] F) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ x : S, ‖f x‖ ≤ C * ‖(x : E)‖) :
    ∃ g : S.topologicalClosure →L[ℂ] F,
      (∀ x : S, g ⟨x, Submodule.le_topologicalClosure S x.2⟩ = f x) ∧ ‖g‖ ≤ C := by
  have hex_lim : ∀ y : S.topologicalClosure,
      ∃ L : F, ∀ (u : ℕ → E) (hu : ∀ n, u n ∈ S),
        Filter.Tendsto u Filter.atTop (nhds (y : E)) →
        Filter.Tendsto (fun n => f ⟨u n, hu n⟩) Filter.atTop (nhds L) := by
    intro y
    have hy_cl : (y : E) ∈ closure (S : Set E) := y.2
    obtain ⟨u₀, hu₀, ht₀⟩ := mem_closure_iff_seq_limit.mp hy_cl
    have h_cauchy : CauchySeq (fun n => f ⟨u₀ n, hu₀ n⟩) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hδ : 0 < ε / (C + 1) := div_pos hε (by linarith)
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht₀.cauchySeq (ε / (C + 1)) hδ
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm, ← map_sub]
      have h1 : ‖f (⟨u₀ m, hu₀ m⟩ - ⟨u₀ n, hu₀ n⟩)‖ ≤ C * ‖u₀ m - u₀ n‖ := hf _
      have h2 : ‖u₀ m - u₀ n‖ < ε / (C + 1) := by
        rw [← dist_eq_norm]; exact hN m hm n hn
      calc ‖f (⟨u₀ m, hu₀ m⟩ - ⟨u₀ n, hu₀ n⟩)‖
          ≤ C * ‖u₀ m - u₀ n‖ := h1
        _ ≤ C * (ε / (C + 1)) := by nlinarith
        _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < C + 1)]
            nlinarith
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete h_cauchy
    refine ⟨L, fun u hu ht => ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (half_pos hε)
    have hdiff_tend : Filter.Tendsto (fun n => u n - u₀ n) Filter.atTop (nhds 0) := by
      simpa using ht.sub ht₀
    have hδ : 0 < ε / (2 * (C + 1)) := div_pos hε (by linarith)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hdiff_tend (ε / (2 * (C + 1))) hδ
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
    have hd1 : dist (f ⟨u₀ n, hu₀ n⟩) L < ε / 2 := hN₁ n hn₁
    have hd2 : ‖u n - u₀ n‖ < ε / (2 * (C + 1)) := by
      simpa [dist_zero_right] using hN₂ n hn₂
    have hd3 : dist (f ⟨u n, hu n⟩) (f ⟨u₀ n, hu₀ n⟩) < ε / 2 := by
      rw [dist_eq_norm, ← map_sub]
      have h1 : ‖f (⟨u n, hu n⟩ - ⟨u₀ n, hu₀ n⟩)‖ ≤ C * ‖u n - u₀ n‖ := hf _
      calc ‖f (⟨u n, hu n⟩ - ⟨u₀ n, hu₀ n⟩)‖
          ≤ C * ‖u n - u₀ n‖ := h1
        _ ≤ C * (ε / (2 * (C + 1))) := by nlinarith
        _ < ε / 2 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (C + 1)) two_pos]
            nlinarith
    linarith [dist_triangle (f ⟨u n, hu n⟩) (f ⟨u₀ n, hu₀ n⟩) L]
  choose gfun hgfun using hex_lim
  have hg_add : ∀ y₁ y₂ : S.topologicalClosure, gfun (y₁ + y₂) = gfun y₁ + gfun y₂ := by
    intro y₁ y₂
    obtain ⟨u₁, hu₁, ht₁⟩ := mem_closure_iff_seq_limit.mp y₁.2
    obtain ⟨u₂, hu₂, ht₂⟩ := mem_closure_iff_seq_limit.mp y₂.2
    have h1 := hgfun y₁ u₁ hu₁ ht₁
    have h2 := hgfun y₂ u₂ hu₂ ht₂
    have h12 := hgfun (y₁ + y₂) (fun n => u₁ n + u₂ n)
      (fun n => S.add_mem (hu₁ n) (hu₂ n)) (ht₁.add ht₂)
    have hsum : Filter.Tendsto (fun n => f ⟨u₁ n + u₂ n, S.add_mem (hu₁ n) (hu₂ n)⟩)
        Filter.atTop (nhds (gfun y₁ + gfun y₂)) := by
      have : (fun n => f ⟨u₁ n + u₂ n, S.add_mem (hu₁ n) (hu₂ n)⟩) =
          (fun n => f ⟨u₁ n, hu₁ n⟩ + f ⟨u₂ n, hu₂ n⟩) := by
        ext n
        exact map_add f ⟨u₁ n, hu₁ n⟩ ⟨u₂ n, hu₂ n⟩
      rw [this]
      exact h1.add h2
    exact tendsto_nhds_unique h12 hsum
  have hg_smul : ∀ (c : ℂ) (y : S.topologicalClosure), gfun (c • y) = c • gfun y := by
    intro c y
    obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp y.2
    have h1 := hgfun y u hu ht
    have h2 := hgfun (c • y) (fun n => c • u n)
      (fun n => S.smul_mem c (hu n)) (ht.const_smul c)
    have hsc : Filter.Tendsto (fun n => f ⟨c • u n, S.smul_mem c (hu n)⟩)
        Filter.atTop (nhds (c • gfun y)) := by
      have : (fun n => f ⟨c • u n, S.smul_mem c (hu n)⟩) =
          (fun n => c • f ⟨u n, hu n⟩) := by
        ext n
        exact map_smul f c ⟨u n, hu n⟩
      rw [this]
      exact h1.const_smul c
    exact tendsto_nhds_unique h2 hsc
  have hg_bound : ∀ y : S.topologicalClosure, ‖gfun y‖ ≤ C * ‖y‖ := by
    intro y
    obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp y.2
    have h1 := (hgfun y u hu ht).norm
    have h2 : Filter.Tendsto (fun n => C * ‖u n‖) Filter.atTop (nhds (C * ‖(y : E)‖)) :=
      ht.norm.const_mul C
    exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun n => hf ⟨u n, hu n⟩)
  let gLin : S.topologicalClosure →ₗ[ℂ] F :=
    { toFun := gfun
      map_add' := hg_add
      map_smul' := fun c y => hg_smul c y }
  let g : S.topologicalClosure →L[ℂ] F := gLin.mkContinuous C hg_bound
  refine ⟨g, fun x => ?_, LinearMap.mkContinuous_norm_le gLin hC hg_bound⟩
  have h1 := hgfun ⟨x, Submodule.le_topologicalClosure S x.2⟩ (fun _ => (x : E))
    (fun _ => x.2) tendsto_const_nhds
  exact tendsto_nhds_unique h1 tendsto_const_nhds

private lemma douglas_factor_of_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B C T : H →L[ℂ] H)
    (hBound : ∀ u v : H, ‖inner ℂ u (T v)‖ ≤ ‖B u‖ * ‖C v‖) :
    ∃ K : H →L[ℂ] H, ‖K‖ ≤ 1 ∧ T = ContinuousLinearMap.adjoint B ∘L K ∘L C := by
  let S_B : Submodule ℂ H := LinearMap.range B.toLinearMap
  let M_B : Submodule ℂ H := S_B.topologicalClosure
  have hMB_closed : IsClosed (M_B : Set H) := by
    change IsClosed (closure (S_B : Set H))
    exact isClosed_closure
  have : CompleteSpace M_B := hMB_closed.completeSpace_coe
  have hwd_B : ∀ v u₁ u₂ : H, B u₁ = B u₂ → inner ℂ (T v) u₁ = inner ℂ (T v) u₂ := by
    intro v u₁ u₂ hu
    have h0 : B (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
    have hle : ‖inner ℂ (u₁ - u₂) (T v)‖ ≤ 0 := by
      simpa [h0] using hBound (u₁ - u₂) v
    have hin : inner ℂ (u₁ - u₂) (T v) = 0 := norm_le_zero_iff.mp hle
    have hin' : inner ℂ (T v) (u₁ - u₂) = 0 := by
      rw [← inner_conj_symm, hin, map_zero]
    rw [inner_sub_right] at hin'
    exact sub_eq_zero.mp hin'
  have huniq_MB : ∀ w : M_B, (∀ u : H, inner ℂ (w : H) (B u) = 0) → w = 0 := by
    intro w hw
    obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp w.2
    have h0 : ∀ n, inner ℂ (w : H) (u n) = 0 := by
      intro n
      obtain ⟨x, hx⟩ := hu n
      rw [← hx]
      exact hw x
    have ht_in : Filter.Tendsto (fun n => inner ℂ (w : H) (u n)) Filter.atTop
        (nhds (inner ℂ (w : H) (w : H))) :=
      (continuous_const.inner continuous_id).tendsto (w : H) |>.comp ht
    have hww : inner ℂ (w : H) (w : H) = 0 :=
      tendsto_nhds_unique ht_in (by simp [h0])
    exact Subtype.ext (inner_self_eq_zero.mp hww)
  have hex_Kraw : ∀ v : H, ∃ z : M_B,
      (∀ u : H, inner ℂ (z : H) (B u) = inner ℂ (T v) u) ∧ ‖(z : H)‖ ≤ ‖C v‖ := by
    intro v
    let fv : S_B →ₗ[ℂ] ℂ :=
      { toFun := fun x => inner ℂ (T v) (Classical.choose x.2)
        map_add' := fun x y => by
          have hx : B (Classical.choose x.2) = x.1 := Classical.choose_spec x.2
          have hy : B (Classical.choose y.2) = y.1 := Classical.choose_spec y.2
          have hxy : B (Classical.choose (x + y).2) = (x + y).1 := Classical.choose_spec (x + y).2
          have hadd : B (Classical.choose (x + y).2) =
              B (Classical.choose x.2 + Classical.choose y.2) := by
            rw [map_add, hx, hy, hxy]
            rfl
          rw [hwd_B v _ _ hadd, inner_add_right]
        map_smul' := fun c x => by
          have hx : B (Classical.choose x.2) = x.1 := Classical.choose_spec x.2
          have hcx : B (Classical.choose (c • x).2) = (c • x).1 := Classical.choose_spec (c • x).2
          have hsm : B (Classical.choose (c • x).2) = B (c • Classical.choose x.2) := by
            rw [map_smul, hx, hcx]
            rfl
          rw [hwd_B v _ _ hsm, inner_smul_right]
          rfl }
    have hfv_apply : ∀ u : H, fv ⟨B u, ⟨u, rfl⟩⟩ = inner ℂ (T v) u := fun u =>
      hwd_B v _ u (Classical.choose_spec (⟨u, rfl⟩ : B u ∈ S_B))
    have hfv_bd : ∀ x : S_B, ‖fv x‖ ≤ ‖C v‖ * ‖(x : H)‖ := by
      intro x
      set u := Classical.choose x.2
      have hu : B u = x := Classical.choose_spec x.2
      change ‖inner ℂ (T v) u‖ ≤ ‖C v‖ * ‖(x : H)‖
      rw [← inner_conj_symm, Complex.norm_conj, ← hu, mul_comm]
      exact hBound u v
    obtain ⟨gv, hgv_eq, hgv_norm⟩ := extend_to_closure S_B fv ‖C v‖ (norm_nonneg _) hfv_bd
    let z : M_B := (InnerProductSpace.toDual ℂ M_B).symm gv
    refine ⟨z, fun u => ?_, ?_⟩
    · change inner ℂ z ⟨B u, Submodule.le_topologicalClosure S_B ⟨u, rfl⟩⟩ = inner ℂ (T v) u
      rw [InnerProductSpace.toDual_symm_apply]
      exact (hgv_eq ⟨B u, ⟨u, rfl⟩⟩).trans (hfv_apply u)
    · change ‖z‖ ≤ ‖C v‖
      rw [(InnerProductSpace.toDual ℂ M_B).symm.norm_map]
      exact hgv_norm
  choose Kraw hKraw_inner hKraw_norm using hex_Kraw
  have hKraw_wd : ∀ v₁ v₂ : H, C v₁ = C v₂ → Kraw v₁ = Kraw v₂ := by
    intro v₁ v₂ hv
    rw [← sub_eq_zero]
    refine huniq_MB (Kraw v₁ - Kraw v₂) fun u => ?_
    change inner ℂ ((Kraw v₁ : H) - (Kraw v₂ : H)) (B u) = 0
    rw [inner_sub_left, hKraw_inner v₁ u, hKraw_inner v₂ u, ← inner_sub_left, ← map_sub]
    have h0 : C (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    have hle : ‖inner ℂ u (T (v₁ - v₂))‖ ≤ 0 := by simpa [h0] using hBound u (v₁ - v₂)
    have hin : inner ℂ u (T (v₁ - v₂)) = 0 := norm_le_zero_iff.mp hle
    rw [← inner_conj_symm, hin, map_zero]
  have hKraw_add : ∀ v₁ v₂ : H, Kraw (v₁ + v₂) = Kraw v₁ + Kraw v₂ := by
    intro v₁ v₂
    rw [← sub_eq_zero]
    refine huniq_MB (Kraw (v₁ + v₂) - (Kraw v₁ + Kraw v₂)) fun u => ?_
    change inner ℂ ((Kraw (v₁ + v₂) : H) - ((Kraw v₁ : H) + (Kraw v₂ : H))) (B u) = 0
    rw [inner_sub_left, inner_add_left, hKraw_inner (v₁ + v₂) u, hKraw_inner v₁ u,
      hKraw_inner v₂ u, map_add, inner_add_left, sub_self]
  have hKraw_smul : ∀ (c : ℂ) (v : H), Kraw (c • v) = c • Kraw v := by
    intro c v
    rw [← sub_eq_zero]
    refine huniq_MB (Kraw (c • v) - c • Kraw v) fun u => ?_
    change inner ℂ ((Kraw (c • v) : H) - c • (Kraw v : H)) (B u) = 0
    rw [inner_sub_left, inner_smul_left, hKraw_inner (c • v) u, hKraw_inner v u,
      map_smul, inner_smul_left, sub_self]
  let S_C : Submodule ℂ H := LinearMap.range C.toLinearMap
  let M_C : Submodule ℂ H := S_C.topologicalClosure
  have hMC_closed : IsClosed (M_C : Set H) := by
    change IsClosed (closure (S_C : Set H))
    exact isClosed_closure
  have : CompleteSpace M_C := hMC_closed.completeSpace_coe
  let K₀ : S_C →ₗ[ℂ] H :=
    { toFun := fun x => (Kraw (Classical.choose x.2) : H)
      map_add' := fun x y => by
        have hx : C (Classical.choose x.2) = x.1 := Classical.choose_spec x.2
        have hy : C (Classical.choose y.2) = y.1 := Classical.choose_spec y.2
        have hxy : C (Classical.choose (x + y).2) = (x + y).1 := Classical.choose_spec (x + y).2
        have hadd : C (Classical.choose (x + y).2) =
            C (Classical.choose x.2 + Classical.choose y.2) := by
          rw [map_add, hx, hy, hxy]
          rfl
        rw [hKraw_wd _ _ hadd, hKraw_add]
        rfl
      map_smul' := fun c x => by
        have hx : C (Classical.choose x.2) = x.1 := Classical.choose_spec x.2
        have hcx : C (Classical.choose (c • x).2) = (c • x).1 := Classical.choose_spec (c • x).2
        have hsm : C (Classical.choose (c • x).2) = C (c • Classical.choose x.2) := by
          rw [map_smul, hx, hcx]
          rfl
        rw [hKraw_wd _ _ hsm, hKraw_smul]
        rfl }
  have hK₀_apply : ∀ v : H, K₀ ⟨C v, ⟨v, rfl⟩⟩ = (Kraw v : H) := fun v =>
    congrArg Subtype.val (hKraw_wd _ v (Classical.choose_spec (⟨v, rfl⟩ : C v ∈ S_C)))
  have hK₀_bd : ∀ x : S_C, ‖K₀ x‖ ≤ 1 * ‖(x : H)‖ := by
    intro x
    rw [one_mul]
    have hx := Classical.choose_spec x.2
    rw [← hx]
    exact hKraw_norm (Classical.choose x.2)
  obtain ⟨K_MC, hKMC_eq, hKMC_norm⟩ := extend_to_closure S_C K₀ 1 zero_le_one hK₀_bd
  let P : H →L[ℂ] M_C := M_C.orthogonalProjectionOnto
  have hP_norm : ∀ x : H, ‖P x‖ ≤ ‖x‖ := fun x => M_C.norm_orthogonalProjectionOnto_apply_le x
  let K : H →L[ℂ] H := K_MC.comp P
  refine ⟨K, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound K zero_le_one fun x => ?_
    calc ‖K x‖ = ‖K_MC (P x)‖ := rfl
      _ ≤ ‖K_MC‖ * ‖P x‖ := K_MC.le_opNorm (P x)
      _ ≤ 1 * ‖P x‖ := mul_le_mul_of_nonneg_right hKMC_norm (norm_nonneg _)
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_left (hP_norm x) zero_le_one
  · ext v
    refine ext_inner_left ℂ fun u => ?_
    have hKC : K (C v) = (Kraw v : H) := by
      change K_MC (M_C.orthogonalProjectionOnto (C v)) = (Kraw v : H)
      have hmem : C v ∈ M_C := Submodule.le_topologicalClosure S_C ⟨v, rfl⟩
      have hP : M_C.orthogonalProjectionOnto (C v) = ⟨C v, hmem⟩ :=
        Subtype.ext (M_C.starProjection_eq_self_iff.mpr hmem)
      rw [hP]
      exact (hKMC_eq ⟨C v, ⟨v, rfl⟩⟩).trans (hK₀_apply v)
    calc inner ℂ u (T v)
        = starRingEnd ℂ (inner ℂ (T v) u) := (inner_conj_symm u (T v)).symm
      _ = starRingEnd ℂ (inner ℂ (Kraw v : H) (B u)) := by rw [hKraw_inner v u]
      _ = inner ℂ (B u) (Kraw v : H) := inner_conj_symm (B u) (Kraw v : H)
      _ = inner ℂ (B u) (K (C v)) := by rw [hKC]
      _ = inner ℂ u (ContinuousLinearMap.adjoint B (K (C v))) :=
          (ContinuousLinearMap.adjoint_inner_right B u (K (C v))).symm
      _ = inner ℂ u ((ContinuousLinearMap.adjoint B ∘L K ∘L C) v) := rfl

/-- Theorem 1(1c) (Eq. (9)): Singular-safe Douglas contraction factorization on any complex
Hilbert space `H` (proved directly in Lean without inverting `I - S† S` or `I - S S†`),
together with `ker(I - S† S) ⊆ ker(S - Sᵀ)`. -/
theorem theorem1_douglas_factorization
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : RealStructure H) (S : H →L[ℂ] H) (Γ : ℝ)
    (hA : HasBilinearNRBound J S Γ)
    (hE : HasBilinearNRBound J (opTranspose J S) Γ)
    (A E : H →L[ℂ] H)
    (hAsa : ContinuousLinearMap.adjoint A = A)
    (hAsq : A ∘L A = 1 - ContinuousLinearMap.adjoint S ∘L S)
    (hEsa : ContinuousLinearMap.adjoint E = E)
    (hEsq : E ∘L E = 1 - S ∘L ContinuousLinearMap.adjoint S) :
    (∃ K_A : H →L[ℂ] H, ‖K_A‖ ≤ 1 ∧
      S - opTranspose J S = (Complex.I * (Γ : ℂ)) • (opTranspose J A ∘L K_A ∘L A)) ∧
    (∃ K_E : H →L[ℂ] H, ‖K_E‖ ≤ 1 ∧
      S - opTranspose J S = (Complex.I * (Γ : ℂ)) • (E ∘L K_E ∘L opTranspose J E)) ∧
    (∀ ξ : H, ‖S ξ‖ = ‖ξ‖ → S ξ = opTranspose J S ξ) := by
  have hAv : ∀ v : H, ‖A v‖ = Real.sqrt (‖v‖ ^ 2 - ‖S v‖ ^ 2) := by
    intro v
    have hsq : ‖A v‖ ^ 2 = ‖v‖ ^ 2 - ‖S v‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
      have h1 : inner ℂ (A v) (A v) = inner ℂ v v - inner ℂ (S v) (S v) := by
        calc inner ℂ (A v) (A v)
            = inner ℂ v (ContinuousLinearMap.adjoint A (A v)) :=
              (ContinuousLinearMap.adjoint_inner_right A v (A v)).symm
          _ = inner ℂ v ((A ∘L A) v) := by rw [hAsa]; rfl
          _ = inner ℂ v (v - ContinuousLinearMap.adjoint S (S v)) := by rw [hAsq]; rfl
          _ = inner ℂ v v - inner ℂ v (ContinuousLinearMap.adjoint S (S v)) :=
              inner_sub_right _ _ _
          _ = inner ℂ v v - inner ℂ (S v) (S v) := by
              rw [ContinuousLinearMap.adjoint_inner_right]
      change (inner ℂ (A v) (A v)).re = (inner ℂ v v).re - (inner ℂ (S v) (S v)).re
      rw [h1, Complex.sub_re]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hEu : ∀ u : H, ‖E u‖ = Real.sqrt (‖J.conj u‖ ^ 2 - ‖opTranspose J S (J.conj u)‖ ^ 2) := by
    intro u
    have hsq : ‖E u‖ ^ 2 = ‖J.conj u‖ ^ 2 - ‖opTranspose J S (J.conj u)‖ ^ 2 := by
      rw [J.norm_conj, opTranspose_apply, J.conj_involutive, J.norm_conj]
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
      have h1 : inner ℂ (E u) (E u) =
          inner ℂ u u - inner ℂ (ContinuousLinearMap.adjoint S u) (ContinuousLinearMap.adjoint S u) := by
        calc inner ℂ (E u) (E u)
            = inner ℂ u (ContinuousLinearMap.adjoint E (E u)) :=
              (ContinuousLinearMap.adjoint_inner_right E u (E u)).symm
          _ = inner ℂ u ((E ∘L E) u) := by rw [hEsa]; rfl
          _ = inner ℂ u (u - S (ContinuousLinearMap.adjoint S u)) := by rw [hEsq]; rfl
          _ = inner ℂ u u - inner ℂ u (S (ContinuousLinearMap.adjoint S u)) :=
              inner_sub_right _ _ _
          _ = inner ℂ u u -
                inner ℂ (ContinuousLinearMap.adjoint S u) (ContinuousLinearMap.adjoint S u) := by
              rw [ContinuousLinearMap.adjoint_inner_left]
      change (inner ℂ (E u) (E u)).re =
        (inner ℂ u u).re -
          (inner ℂ (ContinuousLinearMap.adjoint S u) (ContinuousLinearMap.adjoint S u)).re
      rw [h1, Complex.sub_re]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hKer : ∀ ξ : H, ‖S ξ‖ = ‖ξ‖ → S ξ = opTranspose J S ξ := by
    intro ξ hξ
    have h0 : ‖ξ‖ ^ 2 - ‖S ξ‖ ^ 2 = 0 := by rw [hξ, sub_self]
    have hall : ∀ a : H, inner ℂ (J.conj a) ((S - opTranspose J S) ξ) = 0 := by
      intro a
      have hb := hA.2.2 a ξ
      rw [h0, Real.sqrt_zero, mul_zero] at hb
      exact norm_le_zero_iff.mp hb
    have hself := hall (J.conj ((S - opTranspose J S) ξ))
    rw [J.conj_involutive] at hself
    have hdiff : (S - opTranspose J S) ξ = 0 := inner_self_eq_zero.mp hself
    exact sub_eq_zero.mp hdiff
  by_cases hΓ0 : Γ = 0
  · have hzero : S - opTranspose J S = 0 := by
      ext v
      have hall : ∀ a : H, inner ℂ (J.conj a) ((S - opTranspose J S) v) = 0 := by
        intro a
        have hb := hA.2.2 a v
        rw [hΓ0, zero_mul, zero_mul] at hb
        exact norm_le_zero_iff.mp hb
      have hself := hall (J.conj ((S - opTranspose J S) v))
      rw [J.conj_involutive] at hself
      exact inner_self_eq_zero.mp hself
    refine ⟨⟨0, by simp, by simp [hzero, hΓ0]⟩, ⟨0, by simp, by simp [hzero, hΓ0]⟩, hKer⟩
  · have hΓpos : 0 < Γ := lt_of_le_of_ne hA.1 (Ne.symm hΓ0)
    have hc_ne : Complex.I * (Γ : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hΓpos))
    have hc_norm : ‖(1 : ℂ) / (Complex.I * (Γ : ℂ))‖ = 1 / Γ := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hΓpos]
    let T : H →L[ℂ] H := ((1 : ℂ) / (Complex.I * (Γ : ℂ))) • (S - opTranspose J S)
    have hT_recover : S - opTranspose J S = (Complex.I * (Γ : ℂ)) • T := by
      dsimp [T]
      rw [smul_smul, mul_one_div_cancel hc_ne, one_smul]
    refine ⟨?_, ?_, hKer⟩
    · have hBdA : ∀ u v : H, ‖inner ℂ u (T v)‖ ≤ ‖opTranspose J A u‖ * ‖A v‖ := by
        intro u v
        have hAT : ‖opTranspose J A u‖ = Real.sqrt (‖J.conj u‖ ^ 2 - ‖S (J.conj u)‖ ^ 2) := by
          rw [opTranspose_apply, hAsa, J.norm_conj, hAv (J.conj u)]
        rw [hAT, hAv v]
        have h1 : inner ℂ u (T v) =
            ((1 : ℂ) / (Complex.I * (Γ : ℂ))) * bilForm J (J.conj u) ((S - opTranspose J S) v) := by
          change inner ℂ u (((1 : ℂ) / (Complex.I * (Γ : ℂ))) • ((S - opTranspose J S) v)) =
            ((1 : ℂ) / (Complex.I * (Γ : ℂ))) * inner ℂ (J.conj (J.conj u)) ((S - opTranspose J S) v)
          rw [inner_smul_right, J.conj_involutive]
        rw [h1, norm_mul, hc_norm]
        calc (1 / Γ) * ‖bilForm J (J.conj u) ((S - opTranspose J S) v)‖
            ≤ (1 / Γ) * (Γ * Real.sqrt (‖J.conj u‖ ^ 2 - ‖S (J.conj u)‖ ^ 2) *
                Real.sqrt (‖v‖ ^ 2 - ‖S v‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (hA.2.2 (J.conj u) v) (by positivity)
          _ = Real.sqrt (‖J.conj u‖ ^ 2 - ‖S (J.conj u)‖ ^ 2) *
                Real.sqrt (‖v‖ ^ 2 - ‖S v‖ ^ 2) := by
              field_simp [ne_of_gt hΓpos]
      obtain ⟨K_A, hKA_norm, hKA_eq⟩ := douglas_factor_of_bound (opTranspose J A) A T hBdA
      refine ⟨K_A, hKA_norm, ?_⟩
      rw [hT_recover, hKA_eq, opTranspose_adjoint, hAsa]
    · have hBdE : ∀ u v : H, ‖inner ℂ u (T v)‖ ≤ ‖E u‖ * ‖opTranspose J E v‖ := by
        intro u v
        have hET : ‖opTranspose J E v‖ = Real.sqrt (‖v‖ ^ 2 - ‖opTranspose J S v‖ ^ 2) := by
          rw [opTranspose_apply, hEsa, J.norm_conj, hEu (J.conj v), J.conj_involutive]
        rw [hEu u, hET]
        have h1 : inner ℂ u (T v) =
            -((1 : ℂ) / (Complex.I * (Γ : ℂ))) *
              bilForm J (J.conj u) ((opTranspose J S - opTranspose J (opTranspose J S)) v) := by
          rw [opTranspose_opTranspose]
          change inner ℂ u (((1 : ℂ) / (Complex.I * (Γ : ℂ))) • ((S - opTranspose J S) v)) =
            -((1 : ℂ) / (Complex.I * (Γ : ℂ))) *
              inner ℂ (J.conj (J.conj u)) ((opTranspose J S - S) v)
          rw [inner_smul_right, J.conj_involutive]
          have : (opTranspose J S - S) v = -((S - opTranspose J S) v) := by
            simp [sub_eq_add_neg]
          rw [this, inner_neg_right]
          ring
        rw [h1, norm_mul, norm_neg, hc_norm]
        calc (1 / Γ) * ‖bilForm J (J.conj u) ((opTranspose J S - opTranspose J (opTranspose J S)) v)‖
            ≤ (1 / Γ) * (Γ * Real.sqrt (‖J.conj u‖ ^ 2 - ‖opTranspose J S (J.conj u)‖ ^ 2) *
                Real.sqrt (‖v‖ ^ 2 - ‖opTranspose J S v‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (hE.2.2 (J.conj u) v) (by positivity)
          _ = Real.sqrt (‖J.conj u‖ ^ 2 - ‖opTranspose J S (J.conj u)‖ ^ 2) *
                Real.sqrt (‖v‖ ^ 2 - ‖opTranspose J S v‖ ^ 2) := by
              field_simp [ne_of_gt hΓpos]
      obtain ⟨K_E, hKE_norm, hKE_eq⟩ := douglas_factor_of_bound E (opTranspose J E) T hBdE
      refine ⟨K_E, hKE_norm, ?_⟩
      rw [hT_recover, hKE_eq, hEsa]

/-- Paired-Bloch periodic 3D slab extension (Section 2): sectorwise Poynting balance on
`H₊` and `H₋` plus cross-sector Lorentz reciprocity yield the master bilinear bound on
the paired Bloch space `H₊ ⊕ H₋`. -/
theorem theorem1_paired_bloch_slab
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : RealStructure H) (Sp Sm : H →L[ℂ] H) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hSp : ∀ x : H, ‖Sp x‖ ≤ ‖x‖) (hSm : ∀ x : H, ‖Sm x‖ ≤ ‖x‖)
    (hCross : ∀ (ap bm : H),
      ‖bilForm J bm ((Sp - opTranspose J Sm) ap)‖ ≤
        Γ * Real.sqrt (‖bm‖ ^ 2 - ‖Sm bm‖ ^ 2) * Real.sqrt (‖ap‖ ^ 2 - ‖Sp ap‖ ^ 2)) :
    ∀ (a₁ a₂ b₁ b₂ : H),
      ‖bilForm J a₁ ((Sm - opTranspose J Sp) b₂) + bilForm J a₂ ((Sp - opTranspose J Sm) b₁)‖ ≤
        Γ * Real.sqrt ((‖a₁‖ ^ 2 - ‖Sp a₁‖ ^ 2) + (‖a₂‖ ^ 2 - ‖Sm a₂‖ ^ 2)) *
          Real.sqrt ((‖b₁‖ ^ 2 - ‖Sp b₁‖ ^ 2) + (‖b₂‖ ^ 2 - ‖Sm b₂‖ ^ 2)) := by
  intro a₁ a₂ b₁ b₂
  have hflip : bilForm J a₁ ((Sm - opTranspose J Sp) b₂) =
      -bilForm J b₂ ((Sp - opTranspose J Sm) a₁) := by
    change inner ℂ (J.conj a₁) (Sm b₂ - opTranspose J Sp b₂) =
      -inner ℂ (J.conj b₂) (Sp a₁ - opTranspose J Sm a₁)
    rw [inner_sub_right, inner_sub_right]
    have h1 : inner ℂ (J.conj a₁) (Sm b₂) = inner ℂ (J.conj b₂) (opTranspose J Sm a₁) :=
      (bilForm_opTranspose J Sm b₂ a₁).symm
    have h2 : inner ℂ (J.conj a₁) (opTranspose J Sp b₂) = inner ℂ (J.conj b₂) (Sp a₁) :=
      bilForm_opTranspose J Sp a₁ b₂
    rw [h1, h2]
    ring
  have hterm1 : ‖bilForm J a₁ ((Sm - opTranspose J Sp) b₂)‖ ≤
      Γ * Real.sqrt (‖a₁‖ ^ 2 - ‖Sp a₁‖ ^ 2) * Real.sqrt (‖b₂‖ ^ 2 - ‖Sm b₂‖ ^ 2) := by
    rw [hflip, norm_neg]
    have h := hCross a₁ b₂
    linarith
  have hterm2 : ‖bilForm J a₂ ((Sp - opTranspose J Sm) b₁)‖ ≤
      Γ * Real.sqrt (‖a₂‖ ^ 2 - ‖Sm a₂‖ ^ 2) * Real.sqrt (‖b₁‖ ^ 2 - ‖Sp b₁‖ ^ 2) :=
    hCross b₁ a₂
  have hx₁ : 0 ≤ ‖a₁‖ ^ 2 - ‖Sp a₁‖ ^ 2 := by
    nlinarith [hSp a₁, norm_nonneg (Sp a₁), norm_nonneg a₁]
  have hx₂ : 0 ≤ ‖a₂‖ ^ 2 - ‖Sm a₂‖ ^ 2 := by
    nlinarith [hSm a₂, norm_nonneg (Sm a₂), norm_nonneg a₂]
  have hy₁ : 0 ≤ ‖b₁‖ ^ 2 - ‖Sp b₁‖ ^ 2 := by
    nlinarith [hSp b₁, norm_nonneg (Sp b₁), norm_nonneg b₁]
  have hy₂ : 0 ≤ ‖b₂‖ ^ 2 - ‖Sm b₂‖ ^ 2 := by
    nlinarith [hSm b₂, norm_nonneg (Sm b₂), norm_nonneg b₂]
  have hcs := two_term_cs hx₁ hx₂ hy₁ hy₂
  calc ‖bilForm J a₁ ((Sm - opTranspose J Sp) b₂) + bilForm J a₂ ((Sp - opTranspose J Sm) b₁)‖
      ≤ ‖bilForm J a₁ ((Sm - opTranspose J Sp) b₂)‖ +
          ‖bilForm J a₂ ((Sp - opTranspose J Sm) b₁)‖ := norm_add_le _ _
    _ ≤ Γ * Real.sqrt (‖a₁‖ ^ 2 - ‖Sp a₁‖ ^ 2) * Real.sqrt (‖b₂‖ ^ 2 - ‖Sm b₂‖ ^ 2) +
          Γ * Real.sqrt (‖a₂‖ ^ 2 - ‖Sm a₂‖ ^ 2) * Real.sqrt (‖b₁‖ ^ 2 - ‖Sp b₁‖ ^ 2) :=
        add_le_add hterm1 hterm2
    _ = Γ * (Real.sqrt (‖a₁‖ ^ 2 - ‖Sp a₁‖ ^ 2) * Real.sqrt (‖b₂‖ ^ 2 - ‖Sm b₂‖ ^ 2) +
          Real.sqrt (‖a₂‖ ^ 2 - ‖Sm a₂‖ ^ 2) * Real.sqrt (‖b₁‖ ^ 2 - ‖Sp b₁‖ ^ 2)) := by ring
    _ ≤ Γ * (Real.sqrt ((‖a₁‖ ^ 2 - ‖Sp a₁‖ ^ 2) + (‖a₂‖ ^ 2 - ‖Sm a₂‖ ^ 2)) *
          Real.sqrt ((‖b₁‖ ^ 2 - ‖Sp b₁‖ ^ 2) + (‖b₂‖ ^ 2 - ‖Sm b₂‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hcs hΓ
    _ = Γ * Real.sqrt ((‖a₁‖ ^ 2 - ‖Sp a₁‖ ^ 2) + (‖a₂‖ ^ 2 - ‖Sm a₂‖ ^ 2)) *
          Real.sqrt ((‖b₁‖ ^ 2 - ‖Sp b₁‖ ^ 2) + (‖b₂‖ ^ 2 - ‖Sm b₂‖ ^ 2)) := by ring

end NonreciprocalMaxwell

end
