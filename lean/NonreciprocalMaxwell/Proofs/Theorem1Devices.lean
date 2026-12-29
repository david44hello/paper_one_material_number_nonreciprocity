-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NonreciprocalMaxwell.Defs
public import NonreciprocalMaxwell.Proofs.Theorem1Core

/-!
# Theorem 1 Devices (`thm:master` Part II): Material Invariants and
Sharp Isolator-vs-Circulator Scaling Dichotomy
-/

@[expose] public section

namespace NonreciprocalMaxwell

open scoped BigOperators Matrix ComplexOrder ENNReal

/-! ## Private Helper Lemmas -/

private lemma complex_norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  have h1 : ‖z * star z‖ = ‖(Complex.normSq z : ℂ)‖ := by
    congr 1
    exact Complex.mul_conj z
  rw [norm_mul, norm_star, ← sq, Complex.norm_real,
    Real.norm_of_nonneg (Complex.normSq_nonneg z), Complex.normSq_apply] at h1
  rw [h1]
  ring

private lemma star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [complex_norm_sq]
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma complex_ofReal_div_im (a : ℝ) (z : ℂ) :
    ((a : ℂ) / z).im = -(a * z.im) / (z.re ^ 2 + z.im ^ 2) := by
  by_cases hz : z = 0
  · subst hz
    simp
  · have hden_pos : 0 < z.re ^ 2 + z.im ^ 2 := by
      rw [← complex_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hz)
    have hden_ne : z.re ^ 2 + z.im ^ 2 ≠ 0 := ne_of_gt hden_pos
    have hmul : z * star z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re]
        ring
      · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_im]
        ring
    have hdiv : (a : ℂ) / z = ((a : ℂ) * star z) / ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
      rw [div_eq_div_iff hz (Complex.ofReal_ne_zero.mpr hden_ne)]
      calc (a : ℂ) * ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) = (a : ℂ) * (z * star z) := by rw [hmul]
        _ = (a : ℂ) * star z * z := by ring
    rw [hdiv, div_eq_mul_inv, ← Complex.ofReal_inv]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

private lemma drudeEps_im (ε₀ εinf ωp γ ω ωc s : ℝ) (hω : 0 < ω) :
    (drudeEps ε₀ εinf ωp γ ω ωc s).im =
      ε₀ * ωp ^ 2 * γ / (ω * ((ω + s * ωc) ^ 2 + γ ^ 2)) := by
  unfold drudeEps
  set z : ℂ := ((ω + s * ωc : ℝ) : ℂ) + Complex.I * (γ : ℂ)
  have hzre : z.re = ω + s * ωc := by simp [z]
  have hzim : z.im = γ := by simp [z]
  have hmul_re : ((ω : ℂ) * z).re = ω * (ω + s * ωc) := by
    simp [Complex.mul_re, hzre, hzim]
  have hmul_im : ((ω : ℂ) * z).im = ω * γ := by
    simp [Complex.mul_im, hzre, hzim]
  have him_div := complex_ofReal_div_im (ωp ^ 2) ((ω : ℂ) * z)
  rw [hmul_re, hmul_im] at him_div
  have hstep :
      ((ε₀ : ℂ) * ((εinf : ℂ) - ((ωp ^ 2 : ℝ) : ℂ) / ((ω : ℂ) * z))).im =
        ε₀ * (-(((ωp ^ 2 : ℝ) : ℂ) / ((ω : ℂ) * z)).im) := by
    simp [Complex.mul_im, Complex.sub_im]
  rw [hstep, him_div]
  have hωne : ω ≠ 0 := ne_of_gt hω
  have hden : (ω * (ω + s * ωc)) ^ 2 + (ω * γ) ^ 2 =
      ω ^ 2 * ((ω + s * ωc) ^ 2 + γ ^ 2) := by ring
  rw [hden]
  by_cases h0 : (ω + s * ωc) ^ 2 + γ ^ 2 = 0
  · rw [h0]; simp
  · field_simp [hωne, h0]

private lemma bilForm_sub_opTranspose
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : RealStructure H) (S : H →L[ℂ] H) (a b : H) :
    bilForm J a ((S - opTranspose J S) b) = bilForm J a (S b) - bilForm J b (S a) := by
  have hsub : (S - opTranspose J S) b = S b - opTranspose J S b := by simp
  rw [hsub, ← bilForm_opTranspose J S a b]
  exact inner_sub_right (J.conj a) (S b) (opTranspose J S b)

private lemma realSymPart_isHermitian {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℝ) :
    (realSymPart Z).IsHermitian := by
  ext i j
  simp [realSymPart, Matrix.conjTranspose_apply]
  ring

private lemma dotProduct_transpose_mulVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (u w : Fin N → ℝ) :
    dotProduct u (Aᵀ.mulVec w) = dotProduct (A.mulVec u) w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma abs_dotProduct_le {N : ℕ} (x w : Fin N → ℝ) :
    |dotProduct x w| ≤ Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct w w) := by
  have hxx : 0 ≤ dotProduct x x :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hww : 0 ≤ dotProduct w w :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have hsq : (dotProduct x w) ^ 2 ≤ dotProduct x x * dotProduct w w := by
    have hsum : (0 : ℝ) ≤ ∑ i : Fin N, ∑ j : Fin N, (x i * w j - x j * w i) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hexp : ∑ i : Fin N, ∑ j : Fin N, (x i * w j - x j * w i) ^ 2 =
        2 * (dotProduct x x * dotProduct w w - (dotProduct x w) ^ 2) := by
      simp_rw [sub_sq]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, dotProduct]
      have h1 : ∑ i : Fin N, ∑ j : Fin N, (x i * w j) ^ 2 =
          (∑ i : Fin N, x i * x i) * (∑ j : Fin N, w j * w j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      have h2 : ∑ i : Fin N, ∑ j : Fin N, (x j * w i) ^ 2 =
          (∑ i : Fin N, x i * x i) * (∑ j : Fin N, w j * w j) := by
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      have h3 : ∑ i : Fin N, ∑ j : Fin N, 2 * (x i * w j) * (x j * w i) =
          2 * (∑ i : Fin N, x i * w i) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [h1, h2, h3]
      ring
    linarith
  rw [← Real.sqrt_mul hxx, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

private def cycNext {N : ℕ} (hN : 0 < N) : Equiv.Perm (Fin N) where
  toFun i := ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩
  invFun i := ⟨(i.val + N - 1) % N, Nat.mod_lt _ hN⟩
  left_inv i := by
    ext
    dsimp
    by_cases h : i.val + 1 < N
    · rw [Nat.mod_eq_of_lt h]
      have h1 : i.val + 1 + N - 1 = i.val + N := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · have hi : i.val + 1 = N := by omega
      rw [hi, Nat.mod_self]
      have h1 : 0 + N - 1 = i.val := by omega
      rw [h1, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext
    dsimp
    by_cases h : i.val = 0
    · rw [h]
      have h1 : 0 + N - 1 = N - 1 := by omega
      have hlt : N - 1 < N := by omega
      rw [h1, Nat.mod_eq_of_lt hlt]
      have h2 : N - 1 + 1 = N := by omega
      rw [h2, Nat.mod_self]
    · have h1 : i.val + N - 1 = (i.val - 1) + N := by omega
      have hlt : i.val - 1 < N := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      have h2 : i.val - 1 + 1 = i.val := by omega
      rw [h2, Nat.mod_eq_of_lt i.isLt]

private lemma cyclicShift_mulVec {N : ℕ} (hN : 0 < N) (v : Fin N → ℂ) (i : Fin N) :
    (cyclicShift N).mulVec v i = v ((cycNext hN).symm i) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ((cycNext hN).symm i)]
  · have h1 : cyclicShift N i ((cycNext hN).symm i) = 1 := by
      have hval : i.val = (((cycNext hN).symm i).val + 1) % N := by
        have := congr_arg Fin.val ((cycNext hN).apply_symm_apply i)
        simpa [cycNext] using this.symm
      simp [cyclicShift, hval]
    rw [h1, one_mul]
  · intro j _ hj
    have h0 : cyclicShift N i j = 0 := by
      simp only [cyclicShift, Matrix.of_apply, ite_eq_right_iff]
      intro heq
      exfalso
      apply hj
      have hji : cycNext hN j = i := Fin.ext heq.symm
      rw [← hji, (cycNext hN).symm_apply_apply]
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma cyclicShiftReal_mulVec {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) (i : Fin N) :
    (cyclicShiftReal N).mulVec v i = v ((cycNext hN).symm i) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ((cycNext hN).symm i)]
  · have h1 : cyclicShiftReal N i ((cycNext hN).symm i) = 1 := by
      have hval : i.val = (((cycNext hN).symm i).val + 1) % N := by
        have := congr_arg Fin.val ((cycNext hN).apply_symm_apply i)
        simpa [cycNext] using this.symm
      simp [cyclicShiftReal, hval]
    rw [h1, one_mul]
  · intro j _ hj
    have h0 : cyclicShiftReal N i j = 0 := by
      simp only [cyclicShiftReal, Matrix.of_apply, ite_eq_right_iff]
      intro heq
      exfalso
      apply hj
      have hji : cycNext hN j = i := Fin.ext heq.symm
      rw [← hji, (cycNext hN).symm_apply_apply]
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma cyclicShiftReal_transpose_mulVec {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) (i : Fin N) :
    (cyclicShiftReal N)ᵀ.mulVec v i = v (cycNext hN i) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_eq_single (cycNext hN i)]
  · have h1 : cyclicShiftReal N (cycNext hN i) i = 1 := by
      simp [cyclicShiftReal, cycNext]
    rw [h1, one_mul]
  · intro j _ hj
    have h0 : cyclicShiftReal N j i = 0 := by
      simp only [cyclicShiftReal, Matrix.of_apply, ite_eq_right_iff]
      intro heq
      exact absurd (Fin.ext heq) hj
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma cyclicShiftReal_transpose_mul {N : ℕ} (hN : 0 < N) :
    (cyclicShiftReal N)ᵀ * cyclicShiftReal N = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (cycNext hN j)]
  · have h2 : cyclicShiftReal N (cycNext hN j) j = 1 := by
      simp [cyclicShiftReal, cycNext]
    rw [h2, mul_one, Matrix.transpose_apply]
    by_cases h : i = j
    · subst h
      simp [cyclicShiftReal, cycNext]
    · simp only [h, ↓reduceIte, cyclicShiftReal, Matrix.of_apply, ite_eq_right_iff]
      intro heq
      exfalso
      apply h
      have hji : cycNext hN j = cycNext hN i := Fin.ext heq
      exact ((cycNext hN).injective hji).symm
  · intro l _ hl
    have h0 : cyclicShiftReal N l j = 0 := by
      simp only [cyclicShiftReal, Matrix.of_apply, ite_eq_right_iff]
      intro heq
      exact absurd (Fin.ext heq) hl
    rw [h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma cyclicShiftReal_pow_apply {N : ℕ} (hN : 0 < N) (m : ℕ) (i j : Fin N) :
    (cyclicShiftReal N ^ m) i j = if i.val = (j.val + m) % N then 1 else 0 := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.add_zero, Nat.mod_eq_of_lt j.isLt]
    by_cases h : i = j
    · subst h; simp
    · have hv : i.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [h, hv]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    have hsum : ∑ l : Fin N,
        (if i.val = (l.val + m) % N then (1 : ℝ) else 0) * cyclicShiftReal N l j =
        if i.val = ((cycNext hN j).val + m) % N then 1 else 0 := by
      rw [Finset.sum_eq_single (cycNext hN j)]
      · have h1 : cyclicShiftReal N (cycNext hN j) j = 1 := by
          simp [cyclicShiftReal, cycNext]
        rw [h1, mul_one]
      · intro l _ hl
        have h0 : cyclicShiftReal N l j = 0 := by
          simp only [cyclicShiftReal, Matrix.of_apply, ite_eq_right_iff]
          intro heq
          exact absurd (Fin.ext heq) hl
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have hmod : ((cycNext hN j).val + m) % N = (j.val + (m + 1)) % N := by
      simp only [cycNext, Equiv.coe_fn_mk]
      rw [Nat.mod_add_mod]
      congr 1
      omega
    rw [hmod]

private lemma cyclicShiftReal_pow_N {N : ℕ} (hN : 0 < N) :
    cyclicShiftReal N ^ N = 1 := by
  ext i j
  rw [cyclicShiftReal_pow_apply hN N i j, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt,
    Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have hv : i.val ≠ j.val := fun hv => h (Fin.ext hv)
    simp [hv, h]

private lemma one_sub_mul_geom_sum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (n : ℕ) :
    (1 - A) * (∑ k ∈ Finset.range n, A ^ k) = 1 - A ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

private lemma cexp_mul_I_real (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma norm_cexp_mul_I_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  have hsq : ‖Complex.exp (Complex.I * (x : ℂ))‖ ^ 2 = 1 := by
    rw [complex_norm_sq, cexp_mul_I_real]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im]
    nlinarith [Real.cos_sq_add_sin_sq x]
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (x : ℂ)))]

private lemma star_cexp_mul_I_real (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) := by
  rw [cexp_mul_I_real, cexp_mul_I_real, Real.cos_neg, Real.sin_neg]
  apply Complex.ext <;> simp

private lemma cexp_I_two_pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
  rw [cexp_mul_I_real, Real.cos_two_pi, Real.sin_two_pi]
  simp

private lemma cexp_I_two_pi_mul_nat (m : ℕ) :
    Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) = 1 := by
  have h : Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) =
      (m : ℂ) * (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) := by
    push_cast; ring
  rw [h, Complex.exp_natCast_mul, cexp_I_two_pi, one_pow]

private lemma cexp_I_two_pi_mul_int (m : ℤ) :
    Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) = 1 := by
  rcases m with n | n
  · simpa using cexp_I_two_pi_mul_nat n
  · have hneg : Complex.I * ((2 * Real.pi * ((Int.negSucc n : ℤ) : ℝ) : ℝ) : ℂ) =
        -(Complex.I * ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      push_cast; ring
    rw [hneg, Complex.exp_neg, cexp_I_two_pi_mul_nat (n + 1), inv_one]

private lemma fin_geom_sum_eq_zero {N : ℕ} (r : ℂ) (hr1 : r ≠ 1) (hrN : r ^ N = 1) :
    ∑ k : Fin N, r ^ k.val = 0 := by
  have h : (∑ k : Fin N, r ^ k.val) * (r - 1) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => r ^ k) N, geom_sum_mul, hrN, sub_self]
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hr1)

private lemma cexp_cycNext {N : ℕ} (hN : 0 < N) (k j : Fin N) (s : ℤ) :
    Complex.exp (Complex.I *
      (((s : ℝ) * (2 * Real.pi * (k.val : ℝ) * ((cycNext hN j).val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) =
    Complex.exp (Complex.I *
      (((s : ℝ) * (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) *
    Complex.exp (Complex.I *
      (((s : ℝ) * (2 * Real.pi * (k.val : ℝ) * (j.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases h : j.val + 1 < N
  · have hj : ((cycNext hN j).val : ℝ) = (j.val : ℝ) + 1 := by
      simp only [cycNext, Equiv.coe_fn_mk]
      rw [Nat.mod_eq_of_lt h]
      push_cast
      rfl
    rw [hj]
    congr 1
    push_cast
    ring
  · have hjN : j.val + 1 = N := by omega
    have hj0 : ((cycNext hN j).val : ℝ) = 0 := by
      simp only [cycNext, Equiv.coe_fn_mk, hjN, Nat.mod_self, Nat.cast_zero]
    have hjval : (j.val : ℂ) = (N : ℂ) - 1 := by
      have h1 : (j.val : ℂ) + 1 = (N : ℂ) := by exact_mod_cast hjN
      linear_combination h1
    rw [hj0]
    have hexp :
        Complex.I * (((s : ℝ) * (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) +
        Complex.I * (((s : ℝ) * (2 * Real.pi * (k.val : ℝ) * (j.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) =
        Complex.I * ((2 * Real.pi * (((s * (k.val : ℤ)) : ℤ) : ℝ) : ℝ) : ℂ) := by
      push_cast
      rw [hjval]
      field_simp [hN0]
      ring
    rw [hexp, cexp_I_two_pi_mul_int]
    simp

private lemma cexp_cycPrev {N : ℕ} (hN : 0 < N) (k j : Fin N) (s : ℤ) :
    Complex.exp (Complex.I *
      (((s : ℝ) * (2 * Real.pi * (k.val : ℝ) * (((cycNext hN).symm j).val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) =
    Complex.exp (Complex.I *
      ((((-s : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) *
    Complex.exp (Complex.I *
      (((s : ℝ) * (2 * Real.pi * (k.val : ℝ) * (j.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) := by
  have h := cexp_cycNext hN k ((cycNext hN).symm j) s
  rw [(cycNext hN).apply_symm_apply] at h
  have hcancel :
      Complex.exp (Complex.I * ((((-s : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (((s : ℝ) * (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have h0 :
        Complex.I * ((((-s : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) +
        Complex.I * (((s : ℝ) * (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero]
  rw [h, ← mul_assoc, hcancel, one_mul]

private lemma matrixToCLM_apply_ofLp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) :
    (matrixToCLM M v).ofLp = M.mulVec v.ofLp := by
  simp [matrixToCLM, Matrix.toEuclideanLin]

private lemma norm_cyclicShift_clm {N : ℕ} (hN : 0 < N) (x : EuclideanSpace ℂ (Fin N)) :
    ‖matrixToCLM (cyclicShift N) x‖ = ‖x‖ := by
  have hsq : ‖matrixToCLM (cyclicShift N) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hpt : ∀ i : Fin N, ‖(matrixToCLM (cyclicShift N) x) i‖ ^ 2 =
        ‖x ((cycNext hN).symm i)‖ ^ 2 := by
      intro i
      rw [matrixToCLM_apply_ofLp, cyclicShift_mulVec hN]
    simp_rw [hpt]
    exact Equiv.sum_comp (cycNext hN).symm (fun i => ‖x i‖ ^ 2)
  nlinarith [norm_nonneg (matrixToCLM (cyclicShift N) x), norm_nonneg x]

private lemma bilForm_euclidean {n : ℕ} (a b : EuclideanSpace ℂ (Fin n)) :
    bilForm (euclideanRealStructure n) a b = ∑ i : Fin n, a.ofLp i * b.ofLp i := by
  simp [bilForm, euclideanRealStructure, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    mul_comm]

private lemma circConst_pos (N : ℕ) (hN : 3 ≤ N) : 0 < circConst N (by omega) := by
  unfold circConst
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNge : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let k1 : Fin N := ⟨1, by omega⟩
  have hk1_val : (k1.val : ℝ) = 1 := by simp [k1]
  have hθ_pos : 0 < 2 * Real.pi * (k1.val : ℝ) / (N : ℝ) := by
    rw [hk1_val]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hθ_lt : 2 * Real.pi * (k1.val : ℝ) / (N : ℝ) < Real.pi := by
    rw [hk1_val, div_lt_iff₀ hNpos]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (2 * Real.pi * (k1.val : ℝ) / (N : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hle : |Real.sin (2 * Real.pi * (k1.val : ℝ) / (N : ℝ))| ≤
      Finset.sup' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun k : Fin N => |Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ))|) :=
    Finset.le_sup' (f := fun k : Fin N => |Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ))|)
      (Finset.mem_univ k1)
  have habs_pos : 0 < |Real.sin (2 * Real.pi * (k1.val : ℝ) / (N : ℝ))| :=
    abs_pos.mpr (ne_of_gt hsin_pos)
  linarith

private noncomputable def dft {N : ℕ} (w : Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ j : Fin N, w j *
    Complex.exp (Complex.I * ((((-1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) * (j.val : ℝ) / (N : ℝ)) : ℝ) : ℂ))

private lemma dft_ortho {N : ℕ} (hN : 0 < N) (a b : Fin N) :
    ∑ k : Fin N,
      Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) * ((a.val : ℝ) - (b.val : ℝ)) / (N : ℝ) : ℝ) : ℂ)) =
    if a = b then (N : ℂ) else 0 := by
  by_cases hab : a = b
  · subst hab
    simp
  · simp only [hab, ↓reduceIte]
    set α : ℝ := 2 * Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (N : ℝ)
    set r : ℂ := Complex.exp (Complex.I * (α : ℂ))
    have hterm : ∀ k : Fin N,
        Complex.exp (Complex.I *
          ((2 * Real.pi * (k.val : ℝ) * ((a.val : ℝ) - (b.val : ℝ)) / (N : ℝ) : ℝ) : ℂ)) =
        r ^ k.val := by
      intro k
      dsimp only [r, α]
      rw [← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
    simp_rw [hterm]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hrN : r ^ N = 1 := by
      dsimp only [r, α]
      rw [← Complex.exp_natCast_mul]
      have harg : (N : ℂ) * (Complex.I * ((2 * Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (N : ℝ) : ℝ) : ℂ)) =
          Complex.I * ((2 * Real.pi * ((((a.val : ℤ) - (b.val : ℤ)) : ℤ) : ℝ) : ℝ) : ℂ) := by
        push_cast
        field_simp [hN0]
      rw [harg]
      exact cexp_I_two_pi_mul_int ((a.val : ℤ) - (b.val : ℤ))
    have hr1 : r ≠ 1 := by
      intro h1
      have hre : Real.cos α = 1 := by
        have h := congr_arg Complex.re h1
        rw [show r = Complex.exp (Complex.I * (α : ℂ)) from rfl, cexp_mul_I_real] at h
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, Complex.one_re, zero_mul, mul_zero, sub_zero, add_zero] at h
        linarith
      have hcos2 : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
        have h2 : Real.cos α = Real.cos (2 * (α / 2)) := by congr 1; ring
        rw [h2, Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (α / 2)]
      have hsin0 : Real.sin (α / 2) = 0 := by
        have hsq : Real.sin (α / 2) ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp hsq
      have hdiff_ne : (a.val : ℝ) - (b.val : ℝ) ≠ 0 := by
        intro h0
        apply hab
        apply Fin.ext
        have : (a.val : ℝ) = (b.val : ℝ) := by linarith
        exact Nat.cast_injective this
      have hdiff_lt : |(a.val : ℝ) - (b.val : ℝ)| < (N : ℝ) := by
        rw [abs_lt]
        have haN : (a.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr a.isLt
        have hbN : (b.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr b.isLt
        have ha0 : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
        have hb0 : (0 : ℝ) ≤ (b.val : ℝ) := Nat.cast_nonneg _
        constructor <;> linarith
      have habs_eq : |α / 2| = Real.pi * |(a.val : ℝ) - (b.val : ℝ)| / (N : ℝ) := by
        have hα2 : α / 2 = Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (N : ℝ) := by
          dsimp only [α]; ring
        rw [hα2, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hNpos]
      have hpos : 0 < |α / 2| := by
        rw [habs_eq]
        have hpi := Real.pi_pos
        have habs_pos : 0 < |(a.val : ℝ) - (b.val : ℝ)| := abs_pos.mpr hdiff_ne
        positivity
      have hlt : |α / 2| < Real.pi := by
        rw [habs_eq, div_lt_iff₀ hNpos]
        nlinarith [Real.pi_pos, hdiff_lt]
      have hsin_abs_pos : 0 < Real.sin |α / 2| := Real.sin_pos_of_pos_of_lt_pi hpos hlt
      rcases le_or_gt 0 (α / 2) with hge | hlt0
      · rw [abs_of_nonneg hge, hsin0] at hsin_abs_pos
        linarith
      · rw [abs_of_neg hlt0, Real.sin_neg, hsin0, neg_zero] at hsin_abs_pos
        linarith
    exact fin_geom_sum_eq_zero r hr1 hrN

private lemma dft_parseval {N : ℕ} (hN : 0 < N) (w : Fin N → ℂ) :
    ∑ k : Fin N, ‖dft w k‖ ^ 2 = (N : ℝ) * ∑ j : Fin N, ‖w j‖ ^ 2 := by
  have hC : ∑ k : Fin N, star (dft w k) * dft w k = (N : ℂ) * ∑ j : Fin N, star (w j) * w j := by
    have hexpand : ∀ k : Fin N, star (dft w k) * dft w k =
        ∑ a : Fin N, ∑ b : Fin N,
          star (w a) * w b *
            Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) * ((a.val : ℝ) - (b.val : ℝ)) / (N : ℝ) : ℝ) : ℂ)) := by
      intro k
      unfold dft
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [star_mul', star_cexp_mul_I_real]
      have hmul :
          star (w a) * Complex.exp (Complex.I * ((-(((-1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) * (a.val : ℝ) / (N : ℝ))) : ℝ) : ℂ)) *
            (w b * Complex.exp (Complex.I * ((((-1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) * (b.val : ℝ) / (N : ℝ)) : ℝ) : ℂ))) =
          star (w a) * w b *
            (Complex.exp (Complex.I * ((-(((-1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) * (a.val : ℝ) / (N : ℝ))) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((((-1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) * (b.val : ℝ) / (N : ℝ)) : ℝ) : ℂ))) := by
        ring
      rw [hmul, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hswap : ∀ a : Fin N,
        (∑ k : Fin N, ∑ b : Fin N,
          star (w a) * w b *
            Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) * ((a.val : ℝ) - (b.val : ℝ)) / (N : ℝ) : ℝ) : ℂ))) =
        (N : ℂ) * (star (w a) * w a) := by
      intro a
      rw [Finset.sum_comm]
      have hinner : ∀ b : Fin N,
          (∑ k : Fin N,
            star (w a) * w b *
              Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) * ((a.val : ℝ) - (b.val : ℝ)) / (N : ℝ) : ℝ) : ℂ))) =
          star (w a) * w b * (if a = b then (N : ℂ) else 0) := by
        intro b
        rw [← Finset.mul_sum, dft_ortho hN a b]
      simp_rw [hinner]
      rw [Finset.sum_eq_single a]
      · simp; ring
      · intro b _ hb
        simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hswap]
    rw [← Finset.mul_sum]
  have hre := congr_arg Complex.re hC
  rw [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.re_sum] at hre
  simp_rw [star_mul_self_re] at hre
  exact hre

private lemma skew_cyclicShift_norm_sq_le {N : ℕ} (hN : 0 < N) (y : Fin N → ℝ) :
    dotProduct ((cyclicShiftReal N - (cyclicShiftReal N)ᵀ).mulVec y)
      ((cyclicShiftReal N - (cyclicShiftReal N)ᵀ).mulVec y) ≤
    (circConst N hN) ^ 2 * dotProduct y y := by
  let P := cyclicShiftReal N
  let w : Fin N → ℂ := fun j => (((P - Pᵀ).mulVec y) j : ℂ)
  let yc : Fin N → ℂ := fun j => (y j : ℂ)
  have hdft_w : ∀ k : Fin N,
      dft w k =
        (Complex.I * ((-2 * Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) * dft yc k := by
    intro k
    have hw : ∀ j : Fin N, w j = yc ((cycNext hN).symm j) - yc (cycNext hN j) := by
      intro j
      dsimp only [w, yc, P]
      rw [Matrix.sub_mulVec, Pi.sub_apply, cyclicShiftReal_mulVec hN,
        cyclicShiftReal_transpose_mulVec hN, Complex.ofReal_sub]
    unfold dft
    simp_rw [hw, sub_mul]
    rw [Finset.sum_sub_distrib]
    have h1 :
        (∑ j : Fin N, yc ((cycNext hN).symm j) *
          Complex.exp (Complex.I * ((((-1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) * (j.val : ℝ) / (N : ℝ)) : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((((-1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) *
        (∑ j : Fin N, yc j *
          Complex.exp (Complex.I * ((((-1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) * (j.val : ℝ) / (N : ℝ)) : ℝ) : ℂ))) := by
      rw [← Equiv.sum_comp (cycNext hN)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(cycNext hN).symm_apply_apply, cexp_cycNext hN k j (-1)]
      ring
    have h2 :
        (∑ j : Fin N, yc (cycNext hN j) *
          Complex.exp (Complex.I * ((((-1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) * (j.val : ℝ) / (N : ℝ)) : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((((1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) *
        (∑ j : Fin N, yc j *
          Complex.exp (Complex.I * ((((-1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) * (j.val : ℝ) / (N : ℝ)) : ℝ) : ℂ))) := by
      rw [← Equiv.sum_comp (cycNext hN).symm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(cycNext hN).apply_symm_apply, cexp_cycPrev hN k j (-1)]
      have hneg : (-(-1 : ℤ)) = (1 : ℤ) := rfl
      rw [hneg]
      ring
    rw [h1, h2, ← sub_mul]
    congr 1
    set θ : ℝ := 2 * Real.pi * (k.val : ℝ) / (N : ℝ)
    have ha : ((((-1 : ℤ) : ℝ) * θ : ℝ) : ℂ) = ((-θ : ℝ) : ℂ) := by push_cast; ring
    have hb : ((((1 : ℤ) : ℝ) * θ : ℝ) : ℂ) = (θ : ℂ) := by push_cast; ring
    rw [ha, hb, cexp_mul_I_real (-θ), cexp_mul_I_real θ, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hnorm_le : ∀ k : Fin N, ‖dft w k‖ ^ 2 ≤ (circConst N hN) ^ 2 * ‖dft yc k‖ ^ 2 := by
    intro k
    rw [hdft_w k, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow]
    have habs : |-2 * Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ))| =
        2 * |Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ))| := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [habs]
    have hle : 2 * |Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ))| ≤ circConst N hN := by
      unfold circConst
      have hsup := Finset.le_sup'
        (f := fun k : Fin N => |Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ))|)
        (Finset.mem_univ k)
      linarith
    have hsq : (2 * |Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ))|) ^ 2 ≤ (circConst N hN) ^ 2 := by
      nlinarith [abs_nonneg (Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ)))]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hsum_le : ∑ k : Fin N, ‖dft w k‖ ^ 2 ≤ (circConst N hN) ^ 2 * ∑ k : Fin N, ‖dft yc k‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hnorm_le k
  rw [dft_parseval hN w, dft_parseval hN yc] at hsum_le
  have hNw : ∑ j : Fin N, ‖w j‖ ^ 2 = dotProduct ((P - Pᵀ).mulVec y) ((P - Pᵀ).mulVec y) := by
    simp only [w, dotProduct, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [sq]
  have hNy : ∑ j : Fin N, ‖yc j‖ ^ 2 = dotProduct y y := by
    simp only [yc, dotProduct, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [sq]
  rw [hNw, hNy] at hsum_le
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  nlinarith

/-! ## Theorem 1(2): Exact Material Invariants -/

/-- Theorem 1(2a) (Eq. (10)): Exact magnetized Drude invariant `Γ_NR^Drude(ω) = |ω_c| / γ`,
identically independent of `ω`, `ω_p`, carrier density, and lossless background `ε_∞ ≥ 1`. -/
theorem theorem1_drude_invariant (ε₀ εinf ωp γ ω ωc : ℝ)
    (hε₀ : 0 < ε₀) (hεinf : 1 ≤ εinf) (hωp : 0 < ωp) (hγ : 0 < γ) (hω : 0 < ω)
    (μ : Matrix (Fin 3) (Fin 3) ℂ) (hμT : μᵀ = μ) (hμP : IsPassiveMatrix μ) :
    let εp := drudeEps ε₀ εinf ωp γ ω ωc 1
    let εm := drudeEps ε₀ εinf ωp γ ω ωc (-1)
    let εpar := drudeEps ε₀ εinf ωp γ ω ωc 0
    0 < εp.im ∧ 0 < εm.im ∧ 0 < εpar.im ∧
    gammaNR (electricMedium (uniaxialGyroEps εp εm εpar) μ) = ENNReal.ofReal (|ωc| / γ) := by
  intro εp εm εpar
  have _ := hεinf
  have hεp_im : εp.im = ε₀ * ωp ^ 2 * γ / (ω * ((ω + 1 * ωc) ^ 2 + γ ^ 2)) :=
    drudeEps_im ε₀ εinf ωp γ ω ωc 1 hω
  have hεm_im : εm.im = ε₀ * ωp ^ 2 * γ / (ω * ((ω + (-1) * ωc) ^ 2 + γ ^ 2)) :=
    drudeEps_im ε₀ εinf ωp γ ω ωc (-1) hω
  have hεpar_im : εpar.im = ε₀ * ωp ^ 2 * γ / (ω * ((ω + 0 * ωc) ^ 2 + γ ^ 2)) :=
    drudeEps_im ε₀ εinf ωp γ ω ωc 0 hω
  have hp : 0 < εp.im := by rw [hεp_im]; positivity
  have hm : 0 < εm.im := by rw [hεm_im]; positivity
  have hpar : 0 < εpar.im := by rw [hεpar_im]; positivity
  refine ⟨hp, hm, hpar, ?_⟩
  rw [(gammaNR_uniaxial_gyrotropic εp εm εpar μ hμT hμP hp hm (le_of_lt hpar)).1]
  congr 1
  set zp : ℂ := ((ω + 1 * ωc : ℝ) : ℂ) + Complex.I * (γ : ℂ)
  set zm : ℂ := ((ω + (-1) * ωc : ℝ) : ℂ) + Complex.I * (γ : ℂ)
  have hzp_ne : zp ≠ 0 := by
    intro h
    have := congr_arg Complex.im h
    simp [zp] at this
    linarith
  have hzm_ne : zm ≠ 0 := by
    intro h
    have := congr_arg Complex.im h
    simp [zm] at this
    linarith
  have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hω)
  have hzp_norm_pos : 0 < ‖zp‖ := norm_pos_iff.mpr hzp_ne
  have hzm_norm_pos : 0 < ‖zm‖ := norm_pos_iff.mpr hzm_ne
  have hzp_sq : ‖zp‖ ^ 2 = (ω + 1 * ωc) ^ 2 + γ ^ 2 := by
    rw [complex_norm_sq]
    simp [zp]
  have hzm_sq : ‖zm‖ ^ 2 = (ω + (-1) * ωc) ^ 2 + γ ^ 2 := by
    rw [complex_norm_sq]
    simp [zm]
  have hdiff : εp - εm = ((ε₀ * (2 * ωp ^ 2 * ωc) : ℝ) : ℂ) / ((ω : ℂ) * zp * zm) := by
    dsimp only [εp, εm, drudeEps]
    change (ε₀ : ℂ) * ((εinf : ℂ) - ((ωp ^ 2 : ℝ) : ℂ) / ((ω : ℂ) * zp)) -
        (ε₀ : ℂ) * ((εinf : ℂ) - ((ωp ^ 2 : ℝ) : ℂ) / ((ω : ℂ) * zm)) =
      ((ε₀ * (2 * ωp ^ 2 * ωc) : ℝ) : ℂ) / ((ω : ℂ) * zp * zm)
    have hzd : zp - zm = 2 * (ωc : ℂ) := by
      dsimp only [zp, zm]
      push_cast
      ring
    have hstep : (ε₀ : ℂ) * ((εinf : ℂ) - ((ωp ^ 2 : ℝ) : ℂ) / ((ω : ℂ) * zp)) -
        (ε₀ : ℂ) * ((εinf : ℂ) - ((ωp ^ 2 : ℝ) : ℂ) / ((ω : ℂ) * zm)) =
      (ε₀ : ℂ) * ((ωp ^ 2 : ℝ) : ℂ) * (zp - zm) / ((ω : ℂ) * zp * zm) := by
      field_simp [hω_ne, hzp_ne, hzm_ne]
      ring
    rw [hstep, hzd]
    push_cast
    ring
  have hnorm_diff : ‖εp - εm‖ = ε₀ * (2 * ωp ^ 2 * |ωc|) / (ω * ‖zp‖ * ‖zm‖) := by
    rw [hdiff, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hω, abs_mul, abs_of_pos hε₀,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * ωp ^ 2)]
  have hsqrt : Real.sqrt (εp.im * εm.im) = ε₀ * ωp ^ 2 * γ / (ω * ‖zp‖ * ‖zm‖) := by
    have hprod : εp.im * εm.im = (ε₀ * ωp ^ 2 * γ / (ω * ‖zp‖ * ‖zm‖)) ^ 2 := by
      rw [hεp_im, hεm_im, ← hzp_sq, ← hzm_sq]
      ring
    rw [hprod, Real.sqrt_sq (by positivity)]
  rw [hnorm_diff, hsqrt]
  field_simp [ne_of_gt hε₀, ne_of_gt hωp, ne_of_gt hγ, ne_of_gt hω,
    ne_of_gt hzp_norm_pos, ne_of_gt hzm_norm_pos]

/-- Theorem 1(2b) (Eq. (11)): Nondichroic magneto-optical garnet figure of merit
`|FoM| [deg/dB] = (9 ln 10 / π) Γ_NR + O(δ² Γ_NR)` with explicit remainder bound for `δ ≤ 1/4`. -/
theorem theorem1_garnet_fom (ε₀ εr g ε'' : ℝ)
    (hε₀ : 0 < ε₀) (hεr : 0 < εr) (hε'' : 0 < ε'')
    (μ : Matrix (Fin 3) (Fin 3) ℂ) (hμT : μᵀ = μ) (hμP : IsPassiveMatrix μ) :
    let εp := garnetEps ε₀ εr g ε'' 1
    let εm := garnetEps ε₀ εr g ε'' (-1)
    let εpar := garnetEps ε₀ εr 0 ε'' 0
    let Γ := |g| / ε''
    let δ := max |g| ε'' / εr
    gammaNR (electricMedium (uniaxialGyroEps εp εm εpar) μ) = ENNReal.ofReal Γ ∧
    (δ ≤ 1 / 4 →
      ∃ n_p n_m : ℂ,
        n_p ^ 2 = garnetEps 1 εr g ε'' 1 ∧ 0 < n_p.re ∧
        n_m ^ 2 = garnetEps 1 εr g ε'' (-1) ∧ 0 < n_m.re ∧
        0 < (n_p + n_m).im ∧
        |((180 / Real.pi) / (10 / Real.log 10)) * (|(n_p - n_m).re| / 2) / (n_p + n_m).im -
          (9 * Real.log 10 / Real.pi) * Γ| ≤ 20 * δ ^ 2 * Γ) := by
  intro εp εm εpar Γ δ
  have hεp_im : εp.im = ε₀ * ε'' := by simp [εp, garnetEps, Complex.mul_im]
  have hεm_im : εm.im = ε₀ * ε'' := by simp [εm, garnetEps, Complex.mul_im]
  have hεpar_im : εpar.im = ε₀ * ε'' := by simp [εpar, garnetEps, Complex.mul_im]
  have hp : 0 < εp.im := by rw [hεp_im]; positivity
  have hm : 0 < εm.im := by rw [hεm_im]; positivity
  have hpar : 0 ≤ εpar.im := by rw [hεpar_im]; positivity
  refine ⟨?_, ?_⟩
  · rw [(gammaNR_uniaxial_gyrotropic εp εm εpar μ hμT hμP hp hm hpar).1]
    congr 1
    have hdiff : εp - εm = ((2 * ε₀ * g : ℝ) : ℂ) := by
      simp [εp, εm, garnetEps]
      ring
    have hnorm : ‖εp - εm‖ = 2 * ε₀ * |g| := by
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hε₀]
    have hsqrt : Real.sqrt (εp.im * εm.im) = ε₀ * ε'' := by
      rw [hεp_im, hεm_im, Real.sqrt_mul_self (by positivity)]
    rw [hnorm, hsqrt]
    dsimp only [Γ]
    field_simp [ne_of_gt hε₀, ne_of_gt hε'']
  · intro hδ
    set u : ℝ := g / εr
    set v : ℝ := ε'' / εr
    have hu_le : |u| ≤ δ := by
      dsimp only [u, δ]
      rw [abs_div, abs_of_pos hεr]
      exact div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hεr)
    have hv_pos : 0 < v := div_pos hε'' hεr
    have hv_le : v ≤ δ := by
      dsimp only [v, δ]
      exact div_le_div_of_nonneg_right (le_max_right _ _) (le_of_lt hεr)
    have hu_14 : |u| ≤ 1 / 4 := le_trans hu_le hδ
    have h1pu : 3 / 4 ≤ 1 + u := by linarith [(abs_le.mp hu_14).1]
    have h1mu : 3 / 4 ≤ 1 - u := by linarith [(abs_le.mp hu_14).2]
    set rp : ℝ := Real.sqrt ((1 + u) ^ 2 + v ^ 2)
    set rm : ℝ := Real.sqrt ((1 - u) ^ 2 + v ^ 2)
    have hrp_sq : rp ^ 2 = (1 + u) ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
    have hrm_sq : rm ^ 2 = (1 - u) ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
    have hrp_ge : 1 + u ≤ rp := by
      calc 1 + u = Real.sqrt ((1 + u) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ rp := Real.sqrt_le_sqrt (by linarith [sq_nonneg v])
    have hrm_ge : 1 - u ≤ rm := by
      calc 1 - u = Real.sqrt ((1 - u) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ rm := Real.sqrt_le_sqrt (by linarith [sq_nonneg v])
    have hr_sum_ge : 2 ≤ rp + rm := by linarith
    set ap : ℝ := Real.sqrt ((rp + (1 + u)) / 2)
    set am : ℝ := Real.sqrt ((rm + (1 - u)) / 2)
    have hap_sq : ap ^ 2 = (rp + (1 + u)) / 2 := Real.sq_sqrt (by linarith)
    have ham_sq : am ^ 2 = (rm + (1 - u)) / 2 := Real.sq_sqrt (by linarith)
    have hap_pos : 0 < ap := Real.sqrt_pos.mpr (by linarith)
    have ham_pos : 0 < am := Real.sqrt_pos.mpr (by linarith)
    set bp : ℝ := v / (2 * ap)
    set bm : ℝ := v / (2 * am)
    have hbp_pos : 0 < bp := by positivity
    have hbm_pos : 0 < bm := by positivity
    set s : ℝ := Real.sqrt εr
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hεr
    have hs_sq : s ^ 2 = εr := Real.sq_sqrt (le_of_lt hεr)
    let n_p : ℂ := ⟨s * ap, s * bp⟩
    let n_m : ℂ := ⟨s * am, s * bm⟩
    refine ⟨n_p, n_m, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have habp : ap ^ 2 - bp ^ 2 = 1 + u := by
        dsimp only [bp]
        have hpos : 0 < rp + (1 + u) := by linarith
        have h2ap : (2 * ap) ^ 2 = 2 * (rp + (1 + u)) := by rw [mul_pow, hap_sq]; ring
        rw [div_pow, h2ap, hap_sq,
          div_sub_div _ _ (by norm_num : (2 : ℝ) ≠ 0) (by linarith),
          div_eq_iff (by positivity)]
        linear_combination 2 * hrp_sq
      have h2abp : 2 * ap * bp = v := by
        dsimp only [bp]
        field_simp [ne_of_gt hap_pos]
      apply Complex.ext
      · simp only [sq, Complex.mul_re, n_p, garnetEps, Complex.add_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, one_mul, mul_zero, zero_mul, sub_zero,
          add_zero]
        have h1 : s * ap * (s * ap) - s * bp * (s * bp) = s ^ 2 * (ap ^ 2 - bp ^ 2) := by ring
        rw [h1, hs_sq, habp]
        dsimp only [u]
        field_simp [ne_of_gt hεr]
      · simp only [sq, Complex.mul_im, n_p, garnetEps, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, one_mul, mul_zero, zero_mul, add_zero,
          zero_add]
        have h1 : s * ap * (s * bp) + s * bp * (s * ap) = s ^ 2 * (2 * ap * bp) := by ring
        rw [h1, hs_sq, h2abp]
        dsimp only [v]
        field_simp [ne_of_gt hεr]
    · simp only [n_p]; positivity
    · have habm : am ^ 2 - bm ^ 2 = 1 - u := by
        dsimp only [bm]
        have hpos : 0 < rm + (1 - u) := by linarith
        have h2am : (2 * am) ^ 2 = 2 * (rm + (1 - u)) := by rw [mul_pow, ham_sq]; ring
        rw [div_pow, h2am, ham_sq,
          div_sub_div _ _ (by norm_num : (2 : ℝ) ≠ 0) (by linarith),
          div_eq_iff (by positivity)]
        linear_combination 2 * hrm_sq
      have h2abm : 2 * am * bm = v := by
        dsimp only [bm]
        field_simp [ne_of_gt ham_pos]
      apply Complex.ext
      · simp only [sq, Complex.mul_re, n_m, garnetEps, Complex.add_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, one_mul, mul_zero, zero_mul, sub_zero,
          add_zero]
        have h1 : s * am * (s * am) - s * bm * (s * bm) = s ^ 2 * (am ^ 2 - bm ^ 2) := by ring
        rw [h1, hs_sq, habm]
        dsimp only [u]
        field_simp [ne_of_gt hεr]
        ring
      · simp only [sq, Complex.mul_im, n_m, garnetEps, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, one_mul, mul_zero, zero_mul, add_zero,
          zero_add]
        have h1 : s * am * (s * bm) + s * bm * (s * am) = s ^ 2 * (2 * am * bm) := by ring
        rw [h1, hs_sq, h2abm]
        dsimp only [v]
        field_simp [ne_of_gt hεr]
    · simp only [n_m]; positivity
    · simp only [Complex.add_im, n_p, n_m]; positivity
    · have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
      have hlog10_le : Real.log 10 ≤ 3 := by
        have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
          linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
        have h2 : (3 / 2 : ℝ) ^ 6 ≤ (Real.exp (1 / 2)) ^ 6 :=
          pow_le_pow_left₀ (by norm_num) h1 6
        rw [← Real.exp_natCast_mul] at h2
        have h10 : (10 : ℝ) ≤ Real.exp 3 := by
          norm_num at h2
          linarith
        calc Real.log 10 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h10
          _ = 3 := Real.log_exp 3
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hpi_ge : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      set F₁ : ℝ := (rp + rm + 2) / (2 * (rp + rm))
      set F₂ : ℝ := 4 * ap * am / (ap + am) ^ 2
      have hr_diff : rp - rm = 4 * u / (rp + rm) := by
        rw [eq_div_iff (show rp + rm ≠ 0 by linarith)]
        linear_combination hrp_sq - hrm_sq
      have ha_sq_diff : ap ^ 2 - am ^ 2 = u * ((rp + rm + 2) / (rp + rm)) := by
        rw [hap_sq, ham_sq]
        have hstep : (rp + (1 + u)) / 2 - (rm + (1 - u)) / 2 = u + (rp - rm) / 2 := by ring
        rw [hstep, hr_diff]
        field_simp [show rp + rm ≠ 0 by linarith]
        ring
      have ha_diff : ap - am = u * ((rp + rm + 2) / (rp + rm)) / (ap + am) := by
        rw [eq_div_iff (show ap + am ≠ 0 by linarith)]
        calc (ap - am) * (ap + am) = ap ^ 2 - am ^ 2 := by ring
          _ = u * ((rp + rm + 2) / (rp + rm)) := ha_sq_diff
      have habs_a_diff : |ap - am| = |u| * ((rp + rm + 2) / (rp + rm)) / (ap + am) := by
        rw [ha_diff, abs_div, abs_mul,
          abs_of_pos (show 0 < (rp + rm + 2) / (rp + rm) by positivity),
          abs_of_pos (show 0 < ap + am by linarith)]
      have hb_sum : bp + bm = v * (ap + am) / (2 * ap * am) := by
        dsimp only [bp, bm]
        field_simp [ne_of_gt hap_pos, ne_of_gt ham_pos]
        ring
      have hΓ_uv : Γ = |u| / v := by
        dsimp only [Γ, u, v]
        rw [abs_div, abs_of_pos hεr]
        field_simp [ne_of_gt hεr, ne_of_gt hε'']
      have hFoM_eq :
          ((180 / Real.pi) / (10 / Real.log 10)) * (|(n_p - n_m).re| / 2) / (n_p + n_m).im =
            (9 * Real.log 10 / Real.pi) * Γ * (F₁ * F₂) := by
        have hre_sub : (n_p - n_m).re = s * (ap - am) := by
          simp only [Complex.sub_re, n_p, n_m]; ring
        have him_add : (n_p + n_m).im = s * (bp + bm) := by
          simp only [Complex.add_im, n_p, n_m]; ring
        rw [hre_sub, him_add, abs_mul, abs_of_pos hs_pos, habs_a_diff, hb_sum, hΓ_uv]
        dsimp only [F₁, F₂]
        field_simp [ne_of_gt hpi_pos, ne_of_gt hlog10_pos, ne_of_gt hs_pos, ne_of_gt hv_pos,
          ne_of_gt hap_pos, ne_of_gt ham_pos, show ap + am ≠ 0 by linarith,
          show rp + rm ≠ 0 by linarith]
        ring
      have hF₁_pos : 0 ≤ F₁ := by dsimp only [F₁]; positivity
      have hF₁_le : F₁ ≤ 1 := by
        dsimp only [F₁]
        rw [div_le_one (by linarith)]
        linarith
      have hF₂_pos : 0 ≤ F₂ := by dsimp only [F₂]; positivity
      have hrp_le : rp ≤ 1 + u + (2 / 3) * v ^ 2 := by
        dsimp only [rp]
        rw [Real.sqrt_le_left (by linarith [sq_nonneg v])]
        have hdiff : (1 + u + (2 / 3) * v ^ 2) ^ 2 - ((1 + u) ^ 2 + v ^ 2) =
            v ^ 2 * ((4 / 3) * (1 + u) - 1 + (4 / 9) * v ^ 2) := by ring
        have h1 : 0 ≤ (4 / 3) * (1 + u) - 1 + (4 / 9) * v ^ 2 := by linarith [sq_nonneg v]
        have h2 : 0 ≤ v ^ 2 * ((4 / 3) * (1 + u) - 1 + (4 / 9) * v ^ 2) :=
          mul_nonneg (sq_nonneg v) h1
        linarith
      have hrm_le : rm ≤ 1 - u + (2 / 3) * v ^ 2 := by
        dsimp only [rm]
        rw [Real.sqrt_le_left (by linarith [sq_nonneg v])]
        have hdiff : (1 - u + (2 / 3) * v ^ 2) ^ 2 - ((1 - u) ^ 2 + v ^ 2) =
            v ^ 2 * ((4 / 3) * (1 - u) - 1 + (4 / 9) * v ^ 2) := by ring
        have h1 : 0 ≤ (4 / 3) * (1 - u) - 1 + (4 / 9) * v ^ 2 := by linarith [sq_nonneg v]
        have h2 : 0 ≤ v ^ 2 * ((4 / 3) * (1 - u) - 1 + (4 / 9) * v ^ 2) :=
          mul_nonneg (sq_nonneg v) h1
        linarith
      have h1mF₁ : 1 - F₁ ≤ (1 / 3) * δ ^ 2 := by
        have h1 : 1 - F₁ = (rp + rm - 2) / (2 * (rp + rm)) := by
          dsimp only [F₁]
          field_simp [show rp + rm ≠ 0 by linarith]
          ring
        rw [h1, div_le_iff₀ (by linarith)]
        have hv_sq : v ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (le_of_lt hv_pos) hv_le 2
        have hmul4 : (1 / 3) * δ ^ 2 * 4 ≤ (1 / 3) * δ ^ 2 * (2 * (rp + rm)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith [hrp_le, hrm_le]
      have h1mF₂_eq : 1 - F₂ = (ap - am) ^ 2 / (ap + am) ^ 2 := by
        dsimp only [F₂]
        field_simp [show ap + am ≠ 0 by linarith]
        ring
      have h1mF₂_nonneg : 0 ≤ 1 - F₂ := by rw [h1mF₂_eq]; positivity
      have hF₂_le : F₂ ≤ 1 := by linarith
      have h1mF₂ : 1 - F₂ ≤ (4 / 9) * δ ^ 2 := by
        have h1' : 1 - F₂ = (ap ^ 2 - am ^ 2) ^ 2 / (ap + am) ^ 4 := by
          rw [h1mF₂_eq]
          field_simp [show ap + am ≠ 0 by linarith]
          ring
        have hap_sq_ge : 3 / 4 ≤ ap ^ 2 := by linarith
        have ham_sq_ge : 3 / 4 ≤ am ^ 2 := by linarith
        have hapam_sq_ge : (3 / 4 : ℝ) ^ 2 ≤ (ap * am) ^ 2 := by
          rw [sq (3 / 4 : ℝ), mul_pow]
          exact mul_le_mul hap_sq_ge ham_sq_ge (by norm_num) (by positivity)
        have hapam_ge : 3 / 4 ≤ ap * am := by
          have h := Real.sqrt_le_sqrt hapam_sq_ge
          rw [Real.sqrt_sq (by norm_num), Real.sqrt_sq (by positivity)] at h
          exact h
        have hsum_sq_ge : 3 ≤ (ap + am) ^ 2 := by
          have hexp : (ap + am) ^ 2 = ap ^ 2 + 2 * (ap * am) + am ^ 2 := by ring
          linarith
        have hsum_4_ge : 9 ≤ (ap + am) ^ 4 := by
          calc (9 : ℝ) = 3 ^ 2 := by norm_num
            _ ≤ ((ap + am) ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hsum_sq_ge 2
            _ = (ap + am) ^ 4 := by ring
        have hfac_pos : 0 ≤ (rp + rm + 2) / (rp + rm) := by positivity
        have hfac_le : (rp + rm + 2) / (rp + rm) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        have hu_sq : u ^ 2 ≤ δ ^ 2 := by
          rw [← sq_abs u]
          exact pow_le_pow_left₀ (abs_nonneg u) hu_le 2
        have hdiff_sq_le : (ap ^ 2 - am ^ 2) ^ 2 ≤ 4 * δ ^ 2 := by
          rw [ha_sq_diff, mul_pow]
          have hfac_sq : ((rp + rm + 2) / (rp + rm)) ^ 2 ≤ 4 := by
            calc ((rp + rm + 2) / (rp + rm)) ^ 2 ≤ (2 : ℝ) ^ 2 :=
                  pow_le_pow_left₀ hfac_pos hfac_le 2
              _ = 4 := by norm_num
          calc u ^ 2 * ((rp + rm + 2) / (rp + rm)) ^ 2 ≤ δ ^ 2 * 4 :=
                mul_le_mul hu_sq hfac_sq (sq_nonneg _) (sq_nonneg _)
            _ = 4 * δ ^ 2 := by ring
        rw [h1', div_le_iff₀ (by positivity)]
        have hmul9 : (4 / 9) * δ ^ 2 * 9 ≤ (4 / 9) * δ ^ 2 * (ap + am) ^ 4 :=
          mul_le_mul_of_nonneg_left hsum_4_ge (by positivity)
        linarith
      have h1mF : 1 - F₁ * F₂ ≤ (7 / 9) * δ ^ 2 := by
        have hmul : F₁ * (1 - F₂) ≤ 1 * (1 - F₂) :=
          mul_le_mul_of_nonneg_right hF₁_le h1mF₂_nonneg
        have hid : 1 - F₁ * F₂ = (1 - F₁) + F₁ * (1 - F₂) := by ring
        linarith
      have hF_le1 : F₁ * F₂ ≤ 1 := by
        calc F₁ * F₂ ≤ 1 * 1 := mul_le_mul hF₁_le hF₂_le hF₂_pos (by norm_num)
          _ = 1 := one_mul 1
      have hΓ_nonneg : 0 ≤ Γ := by dsimp only [Γ]; positivity
      have hC_bound : (9 * Real.log 10 / Real.pi) * (7 / 9) ≤ 20 := by
        have h1 : (9 * Real.log 10 / Real.pi) * (7 / 9) = 7 * Real.log 10 / Real.pi := by ring
        rw [h1, div_le_iff₀ hpi_pos]
        linarith
      rw [hFoM_eq]
      have hsub : (9 * Real.log 10 / Real.pi) * Γ * (F₁ * F₂) - (9 * Real.log 10 / Real.pi) * Γ =
          -((9 * Real.log 10 / Real.pi) * Γ * (1 - F₁ * F₂)) := by ring
      rw [hsub, abs_neg, abs_of_nonneg (by
        have h0 : 0 ≤ 9 * Real.log 10 / Real.pi := by positivity
        have h1 : 0 ≤ 1 - F₁ * F₂ := by linarith
        positivity)]
      calc (9 * Real.log 10 / Real.pi) * Γ * (1 - F₁ * F₂)
          ≤ (9 * Real.log 10 / Real.pi) * Γ * ((7 / 9) * δ ^ 2) :=
            mul_le_mul_of_nonneg_left h1mF (by positivity)
        _ = ((9 * Real.log 10 / Real.pi) * (7 / 9)) * (δ ^ 2 * Γ) := by ring
        _ ≤ 20 * (δ ^ 2 * Γ) := mul_le_mul_of_nonneg_right hC_bound (by positivity)
        _ = 20 * δ ^ 2 * Γ := by ring

/-! ## Theorem 1(3): Sharp Isolator-vs-Circulator Scaling Dichotomy -/

/-- Theorem 1(3a) (Eqs. (12)–(13)): Two-port isolation inequality and `O(Γ_NR⁻²)` ideal
absorptive isolator insertion-loss floor. -/
theorem theorem1_two_port_isolator
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : RealStructure H) (S : H →L[ℂ] H) (Γ : ℝ)
    (hS : HasBilinearNRBound J S Γ)
    (e₁ e₂ : H) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (hJ₁ : J.conj e₁ = e₁) (hJ₂ : J.conj e₂ = e₂)
    (horth : inner ℂ e₁ e₂ = 0) :
    let S21 := inner ℂ e₂ (S e₁)
    let S12 := inner ℂ e₁ (S e₂)
    ‖S21 - S12‖ ≤ Γ * Real.sqrt (absorptivity S e₁ * absorptivity S e₂) ∧
    ‖S21 - S12‖ ≤ Γ * Real.sqrt ((1 - ‖S21‖ ^ 2) * (1 - ‖S12‖ ^ 2)) ∧
    (S12 = 0 → ‖S21‖ ^ 2 ≤ Γ ^ 2 / (1 + Γ ^ 2) ∧ 1 - ‖S21‖ ^ 2 ≥ 1 / (1 + Γ ^ 2)) := by
  intro S21 S12
  have _ := horth
  have hΓ : 0 ≤ Γ := hS.1
  have hcontr := hS.2.1
  have hbil := hS.2.2 e₂ e₁
  have hform : bilForm J e₂ ((S - opTranspose J S) e₁) = S21 - S12 := by
    rw [bilForm_sub_opTranspose]
    simp only [bilForm, hJ₁, hJ₂, S21, S12]
  have hα₁_nonneg : 0 ≤ absorptivity S e₁ := by
    unfold absorptivity
    have h1 : ‖S e₁‖ ≤ 1 := by simpa [he₁] using hcontr e₁
    nlinarith [norm_nonneg (S e₁)]
  have hα₂_nonneg : 0 ≤ absorptivity S e₂ := by
    unfold absorptivity
    have h2 : ‖S e₂‖ ≤ 1 := by simpa [he₂] using hcontr e₂
    nlinarith [norm_nonneg (S e₂)]
  have hbound1 : ‖S21 - S12‖ ≤ Γ * Real.sqrt (absorptivity S e₁ * absorptivity S e₂) := by
    rw [hform, he₁, he₂, one_pow] at hbil
    change ‖S21 - S12‖ ≤ Γ * Real.sqrt (absorptivity S e₂) * Real.sqrt (absorptivity S e₁) at hbil
    rw [mul_assoc, ← Real.sqrt_mul hα₂_nonneg, mul_comm (absorptivity S e₂)] at hbil
    exact hbil
  have hS21_le : ‖S21‖ ≤ ‖S e₁‖ := by
    have h : ‖inner ℂ e₂ (S e₁)‖ ≤ ‖e₂‖ * ‖S e₁‖ := norm_inner_le_norm e₂ (S e₁)
    simpa [S21, he₂] using h
  have hS12_le : ‖S12‖ ≤ ‖S e₂‖ := by
    have h : ‖inner ℂ e₁ (S e₂)‖ ≤ ‖e₁‖ * ‖S e₂‖ := norm_inner_le_norm e₁ (S e₂)
    simpa [S12, he₁] using h
  have hα₁_le : absorptivity S e₁ ≤ 1 - ‖S21‖ ^ 2 := by
    unfold absorptivity
    nlinarith [norm_nonneg S21, norm_nonneg (S e₁)]
  have hα₂_le : absorptivity S e₂ ≤ 1 - ‖S12‖ ^ 2 := by
    unfold absorptivity
    nlinarith [norm_nonneg S12, norm_nonneg (S e₂)]
  have hbound2 : ‖S21 - S12‖ ≤ Γ * Real.sqrt ((1 - ‖S21‖ ^ 2) * (1 - ‖S12‖ ^ 2)) := by
    refine le_trans hbound1 ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hΓ
    exact mul_le_mul hα₁_le hα₂_le hα₂_nonneg (le_trans hα₁_nonneg hα₁_le)
  refine ⟨hbound1, hbound2, ?_⟩
  intro hS12
  have h2 := hbound2
  rw [hS12, sub_zero, norm_zero, zero_pow (by norm_num), sub_zero, mul_one] at h2
  have h1m_nonneg : 0 ≤ 1 - ‖S21‖ ^ 2 := le_trans hα₁_nonneg hα₁_le
  have hsq : ‖S21‖ ^ 2 ≤ Γ ^ 2 * (1 - ‖S21‖ ^ 2) := by
    have hpow : ‖S21‖ ^ 2 ≤ (Γ * Real.sqrt (1 - ‖S21‖ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg S21) h2 2
    rw [mul_pow, Real.sq_sqrt h1m_nonneg] at hpow
    exact hpow
  have hden : 0 < 1 + Γ ^ 2 := by positivity
  have hmain : ‖S21‖ ^ 2 ≤ Γ ^ 2 / (1 + Γ ^ 2) := by
    rw [le_div_iff₀ hden]
    linarith
  refine ⟨hmain, ?_⟩
  have h1 : 1 - Γ ^ 2 / (1 + Γ ^ 2) = 1 / (1 + Γ ^ 2) := by
    field_simp [ne_of_gt hden]
    ring
  linarith

/-- Theorem 1(3a) Attainment: Exact passive network realization of the ideal 2-port isolator
floor `1 - |S₂₁|² = (1 + Γ²)⁻¹` via `Z_g = I₂ + Γ J₂`, 45° hybrid `Q`, and transformer `D`. -/
theorem theorem1_isolator_attainment (Γ : ℝ) (hΓ : 0 < Γ) :
    let t := Γ / Real.sqrt (1 + Γ ^ 2)
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; t, 0]
    let Z : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 2 * t, 1]
    let D : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal ![1 / Real.sqrt (1 + t), 1 / Real.sqrt (1 - t)]
    Z * (1 - S) = 1 + S ∧
    D * hybridQᵀ * Z * hybridQ * D = 1 + Γ • J2 ∧
    HasExactNetGamma Z Γ ∧
    1 - t ^ 2 = 1 / (1 + Γ ^ 2) := by
  intro t S Z D
  have h1G : 0 < 1 + Γ ^ 2 := by positivity
  have hsG : 0 < Real.sqrt (1 + Γ ^ 2) := Real.sqrt_pos.mpr h1G
  have hsqG : Real.sqrt (1 + Γ ^ 2) ^ 2 = 1 + Γ ^ 2 := Real.sq_sqrt (le_of_lt h1G)
  have ht_pos : 0 < t := div_pos hΓ hsG
  have ht_sq : t ^ 2 = Γ ^ 2 / (1 + Γ ^ 2) := by
    dsimp only [t]
    rw [div_pow, hsqG]
  have h1mt2 : 1 - t ^ 2 = 1 / (1 + Γ ^ 2) := by
    rw [ht_sq]
    field_simp [ne_of_gt h1G]
    ring
  have h1mt2_pos : 0 < 1 - t ^ 2 := by rw [h1mt2]; positivity
  have ht_lt1 : t < 1 := by nlinarith
  have h1pt : 0 < 1 + t := by linarith
  have h1mt : 0 < 1 - t := by linarith
  have hsqrt_prod : Real.sqrt (1 + t) * Real.sqrt (1 - t) = 1 / Real.sqrt (1 + Γ ^ 2) := by
    rw [← Real.sqrt_mul (le_of_lt h1pt)]
    have hmul : (1 + t) * (1 - t) = 1 - t ^ 2 := by ring
    rw [hmul, h1mt2, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  refine ⟨?_, ?_, ?_, h1mt2⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z, S, Matrix.mul_apply, Fin.sum_univ_two];
      ring
  · have hQZQ : hybridQᵀ * Z * hybridQ = !![1 + t, t; -t, 1 - t] := by
      have hs2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
      have h1 : hybridQᵀ * Z * hybridQ =
          ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) •
            ((!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * Z * !![1, 1; 1, -1]) := by
        simp only [hybridQ, Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [h1, hs2]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Z, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring
    have hassoc : D * hybridQᵀ * Z * hybridQ * D = D * (hybridQᵀ * Z * hybridQ) * D := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hQZQ]
    have hsp : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt (le_of_lt h1pt)
    have hsm : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (le_of_lt h1mt)
    have hsp_ne : Real.sqrt (1 + t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1pt)
    have hsm_ne : Real.sqrt (1 - t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mt)
    have ht_div : t / (Real.sqrt (1 + t) * Real.sqrt (1 - t)) = Γ := by
      rw [hsqrt_prod]
      dsimp only [t]
      field_simp [ne_of_gt hsG]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, J2, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hsp_ne]; linear_combination -hsp
    · rw [← ht_div]; ring
    · rw [← ht_div]; ring
    · field_simp [hsm_ne]; linear_combination -hsm
  · have hRu : ∀ u : Fin 2 → ℝ,
        dotProduct u ((realSymPart Z).mulVec u) = u 0 ^ 2 + 2 * t * u 0 * u 1 + u 1 ^ 2 := by
      intro u
      simp only [dotProduct, Matrix.mulVec, realSymPart, Fin.sum_univ_two,
        Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
      simp [Z]
      ring
    have hKuv : ∀ u v : Fin 2 → ℝ,
        dotProduct u ((realSkewPart Z).mulVec v) = t * (u 1 * v 0 - u 0 * v 1) := by
      intro u v
      simp only [dotProduct, Matrix.mulVec, realSkewPart, Fin.sum_univ_two,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
      simp [Z]
      ring
    have hRu_nonneg : ∀ u : Fin 2 → ℝ, 0 ≤ dotProduct u ((realSymPart Z).mulVec u) := by
      intro u
      rw [hRu u]
      have hid : u 0 ^ 2 + 2 * t * u 0 * u 1 + u 1 ^ 2 =
          (u 0 + t * u 1) ^ 2 + (1 - t ^ 2) * u 1 ^ 2 := by ring
      rw [hid]
      nlinarith [sq_nonneg (u 0 + t * u 1), sq_nonneg (u 1)]
    have hPosDef : (realSymPart Z).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨realSymPart_isHermitian Z, fun x hx => ?_⟩
      have hstar : star x = x := by ext i; simp
      rw [hstar, hRu x]
      have hid : x 0 ^ 2 + 2 * t * x 0 * x 1 + x 1 ^ 2 =
          (x 0 + t * x 1) ^ 2 + (1 - t ^ 2) * x 1 ^ 2 := by ring
      rw [hid]
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := by
          intro h0
          apply hx
          ext i
          fin_cases i <;> assumption
        rw [hx1]
        have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
        nlinarith
      · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
        nlinarith [sq_nonneg (x 0 + t * x 1)]
    refine ⟨⟨le_of_lt hΓ, hPosDef, fun u v => ?_⟩, ?_⟩
    · rw [hKuv u v]
      have hid :
          (dotProduct u ((realSymPart Z).mulVec u)) * (dotProduct v ((realSymPart Z).mulVec v)) =
            (u 0 * v 0 + t * (u 0 * v 1 + u 1 * v 0) + u 1 * v 1) ^ 2 +
              (1 - t ^ 2) * (u 1 * v 0 - u 0 * v 1) ^ 2 := by
        rw [hRu u, hRu v]
        ring
      have hineq : (1 - t ^ 2) * (u 1 * v 0 - u 0 * v 1) ^ 2 ≤
          dotProduct u ((realSymPart Z).mulVec u) * dotProduct v ((realSymPart Z).mulVec v) := by
        nlinarith [hid, sq_nonneg (u 0 * v 0 + t * (u 0 * v 1 + u 1 * v 0) + u 1 * v 1)]
      have ht2_eq : t ^ 2 = Γ ^ 2 * (1 - t ^ 2) := by
        rw [h1mt2, ht_sq]
        ring
      have hsq : (t * (u 1 * v 0 - u 0 * v 1)) ^ 2 ≤
          (Γ * Real.sqrt (dotProduct u ((realSymPart Z).mulVec u)) *
            Real.sqrt (dotProduct v ((realSymPart Z).mulVec v))) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hRu_nonneg u), Real.sq_sqrt (hRu_nonneg v)]
        calc t ^ 2 * (u 1 * v 0 - u 0 * v 1) ^ 2
            = Γ ^ 2 * ((1 - t ^ 2) * (u 1 * v 0 - u 0 * v 1) ^ 2) := by
              linear_combination (u 1 * v 0 - u 0 * v 1) ^ 2 * ht2_eq
          _ ≤ Γ ^ 2 * (dotProduct u ((realSymPart Z).mulVec u) *
                dotProduct v ((realSymPart Z).mulVec v)) :=
              mul_le_mul_of_nonneg_left hineq (sq_nonneg Γ)
          _ = Γ ^ 2 * dotProduct u ((realSymPart Z).mulVec u) *
                dotProduct v ((realSymPart Z).mulVec v) := by ring
      have hrhs_nonneg : 0 ≤ Γ * Real.sqrt (dotProduct u ((realSymPart Z).mulVec u)) *
          Real.sqrt (dotProduct v ((realSymPart Z).mulVec v)) := by positivity
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nonneg]
      exact Real.sqrt_le_sqrt hsq
    · have hu0 : (![1, 0] : Fin 2 → ℝ) 0 = 1 := rfl
      have hu1 : (![1, 0] : Fin 2 → ℝ) 1 = 0 := rfl
      have hv0 : (![-t, 1] : Fin 2 → ℝ) 0 = -t := rfl
      have hv1 : (![-t, 1] : Fin 2 → ℝ) 1 = 1 := rfl
      refine ⟨![1, 0], ![-t, 1], ?_, ?_, ?_⟩
      · rw [hRu, hu0, hu1]; norm_num
      · rw [hRu, hv0, hv1]
        have : (-t) ^ 2 + 2 * t * (-t) * 1 + 1 ^ 2 = 1 - t ^ 2 := by ring
        linarith
      · rw [hKuv, hRu, hRu, hu0, hu1, hv0, hv1]
        have h1 : (1 : ℝ) ^ 2 + 2 * t * 1 * 0 + 0 ^ 2 = 1 := by ring
        have h2 : (-t) ^ 2 + 2 * t * (-t) * 1 + 1 ^ 2 = 1 - t ^ 2 := by ring
        have h3 : t * (0 * -t - 1 * 1) = -t := by ring
        rw [h1, h2, h3, Real.sqrt_one, mul_one, h1mt2,
          Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, abs_neg,
          abs_of_pos ht_pos]
        dsimp only [t]
        ring

/-- Exact values of the circulator spectral norm constants `c_N = ‖P_N - P_Nᵀ‖_op`. -/
theorem theorem1_circulator_constants :
    circConst 3 (Nat.zero_lt_succ 2) = Real.sqrt 3 ∧
    circConst 4 (Nat.zero_lt_succ 3) = 2 ∧
    circConst 6 (Nat.zero_lt_succ 5) = Real.sqrt 3 ∧
    ∀ (N : ℕ) (hN : 0 < N), 4 ∣ N → circConst N hN = 2 := by
  have hdiv4 : ∀ (N : ℕ) (hN : 0 < N), 4 ∣ N → circConst N hN = 2 := by
    intro N hN h4
    rcases h4 with ⟨m, rfl⟩
    have hm : 0 < m := by omega
    unfold circConst
    have hsup : Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        (fun k : Fin (4 * m) => |Real.sin (2 * Real.pi * (k.val : ℝ) / ((4 * m : ℕ) : ℝ))|) = 1 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun k _ => ?_
        exact abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
      · have hle := Finset.le_sup'
          (f := fun k : Fin (4 * m) => |Real.sin (2 * Real.pi * (k.val : ℝ) / ((4 * m : ℕ) : ℝ))|)
          (Finset.mem_univ ⟨m, by omega⟩)
        have harg : 2 * Real.pi * ((⟨m, by omega⟩ : Fin (4 * m)).val : ℝ) / ((4 * m : ℕ) : ℝ) =
            Real.pi / 2 := by
          dsimp
          push_cast
          rw [div_eq_div_iff (by positivity) (by norm_num)]
          ring
        rw [harg, Real.sin_pi_div_two, abs_one] at hle
        exact hle
    rw [hsup, mul_one]
  have hsin_2pi3 : |Real.sin (2 * Real.pi / 3)| = Real.sqrt 3 / 2 := by
    have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.sin_sub, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_three]
    simp only [zero_mul, zero_sub, neg_mul, one_mul, neg_neg]
    exact abs_of_nonneg (by positivity)
  have hsin_4pi3 : |Real.sin (4 * Real.pi / 3)| = Real.sqrt 3 / 2 := by
    have h : 4 * Real.pi / 3 = Real.pi + Real.pi / 3 := by ring
    rw [h, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_three]
    simp only [zero_mul, zero_add, neg_mul, one_mul, abs_neg]
    exact abs_of_nonneg (by positivity)
  have hsin_5pi3 : |Real.sin (5 * Real.pi / 3)| = Real.sqrt 3 / 2 := by
    have h : 5 * Real.pi / 3 = Real.pi + (Real.pi - Real.pi / 3) := by ring
    rw [h, Real.sin_add, Real.sin_sub, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_three]
    simp only [zero_mul, zero_add, zero_sub, neg_mul, one_mul, neg_neg, abs_neg]
    exact abs_of_nonneg (by positivity)
  have hc3 : circConst 3 (Nat.zero_lt_succ 2) = Real.sqrt 3 := by
    unfold circConst
    have hsup : Finset.sup' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun k : Fin 3 => |Real.sin (2 * Real.pi * (k.val : ℝ) / ((3 : ℕ) : ℝ))|) =
        Real.sqrt 3 / 2 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun k _ => ?_
        fin_cases k
        · change |Real.sin (2 * Real.pi * ((0 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))| ≤ Real.sqrt 3 / 2
          simp; positivity
        · change |Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))| ≤ Real.sqrt 3 / 2
          rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 2 * Real.pi / 3 by
            push_cast; ring, hsin_2pi3]
        · change |Real.sin (2 * Real.pi * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))| ≤ Real.sqrt 3 / 2
          rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 4 * Real.pi / 3 by
            push_cast; ring, hsin_4pi3]
      · have hle := Finset.le_sup'
          (f := fun k : Fin 3 => |Real.sin (2 * Real.pi * (k.val : ℝ) / ((3 : ℕ) : ℝ))|)
          (Finset.mem_univ (1 : Fin 3))
        change |Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))| ≤ _ at hle
        rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 2 * Real.pi / 3 by
          push_cast; ring, hsin_2pi3] at hle
        exact hle
    rw [hsup]
    ring
  have hc6 : circConst 6 (Nat.zero_lt_succ 5) = Real.sqrt 3 := by
    unfold circConst
    have hsup : Finset.sup' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun k : Fin 6 => |Real.sin (2 * Real.pi * (k.val : ℝ) / ((6 : ℕ) : ℝ))|) =
        Real.sqrt 3 / 2 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun k _ => ?_
        fin_cases k
        · change |Real.sin (2 * Real.pi * ((0 : ℕ) : ℝ) / ((6 : ℕ) : ℝ))| ≤ Real.sqrt 3 / 2
          simp; positivity
        · change |Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) / ((6 : ℕ) : ℝ))| ≤ Real.sqrt 3 / 2
          rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = Real.pi / 3 by
            push_cast; ring, Real.sin_pi_div_three, abs_of_nonneg (by positivity)]
        · change |Real.sin (2 * Real.pi * ((2 : ℕ) : ℝ) / ((6 : ℕ) : ℝ))| ≤ Real.sqrt 3 / 2
          rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = 2 * Real.pi / 3 by
            push_cast; ring, hsin_2pi3]
        · change |Real.sin (2 * Real.pi * ((3 : ℕ) : ℝ) / ((6 : ℕ) : ℝ))| ≤ Real.sqrt 3 / 2
          rw [show 2 * Real.pi * ((3 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = Real.pi by
            push_cast; ring, Real.sin_pi, abs_zero]
          positivity
        · change |Real.sin (2 * Real.pi * ((4 : ℕ) : ℝ) / ((6 : ℕ) : ℝ))| ≤ Real.sqrt 3 / 2
          rw [show 2 * Real.pi * ((4 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = 4 * Real.pi / 3 by
            push_cast; ring, hsin_4pi3]
        · change |Real.sin (2 * Real.pi * ((5 : ℕ) : ℝ) / ((6 : ℕ) : ℝ))| ≤ Real.sqrt 3 / 2
          rw [show 2 * Real.pi * ((5 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = 5 * Real.pi / 3 by
            push_cast; ring, hsin_5pi3]
      · have hle := Finset.le_sup'
          (f := fun k : Fin 6 => |Real.sin (2 * Real.pi * (k.val : ℝ) / ((6 : ℕ) : ℝ))|)
          (Finset.mem_univ (1 : Fin 6))
        change |Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) / ((6 : ℕ) : ℝ))| ≤ _ at hle
        rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = Real.pi / 3 by
          push_cast; ring, Real.sin_pi_div_three, abs_of_nonneg (by positivity)] at hle
        exact hle
    rw [hsup]
    ring
  exact ⟨hc3, hdiv4 4 (by omega) ⟨1, rfl⟩, hc6, hdiv4⟩

/-- Theorem 1(3b) (Eq. (14)): Exact `N`-port symmetric circulator (`S = t P_N`, `N ≥ 3`)
floor `|t| = 0` at `Γ = 0` and `O(Γ⁻¹)` insertion-loss floor for `Γ > 0`, plus matched
reciprocal-load-terminated symmetric 3-port circulator trapping. -/
theorem theorem1_circulator_floor (N : ℕ) (hN : 3 ≤ N) (t : ℂ) (Γ : ℝ)
    (hS : HasBilinearNRBound (euclideanRealStructure N)
      (t • matrixToCLM (cyclicShift N)) Γ) :
    let cN := circConst N (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hN)
    (Γ = 0 → t = 0) ∧
    (0 < Γ →
      ‖t‖ ≤ (Real.sqrt (4 * Γ ^ 2 + cN ^ 2) - cN) / (2 * Γ) ∧
      1 - ‖t‖ ^ 2 ≥ cN * (Real.sqrt (4 * Γ ^ 2 + cN ^ 2) - cN) / (2 * Γ ^ 2)) := by
  intro cN
  have hN' : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hcN_pos : 0 < cN := circConst_pos N hN
  let J := euclideanRealStructure N
  let S := t • matrixToCLM (cyclicShift N)
  have hmode : ∀ k : Fin N,
      ‖t‖ * (2 * |Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ))|) ≤ Γ * (1 - ‖t‖ ^ 2) := by
    intro k
    let b : EuclideanSpace ℂ (Fin N) :=
      WithLp.toLp 2 (fun j : Fin N =>
        Complex.exp (Complex.I *
          ((((1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) * (j.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)))
    let a : EuclideanSpace ℂ (Fin N) := J.conj b
    have hb_sq : ‖b‖ ^ 2 = (N : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      have hpt : ∀ j : Fin N, ‖b j‖ ^ 2 = 1 := by
        intro j
        dsimp only [b]
        rw [norm_cexp_mul_I_real, one_pow]
      simp_rw [hpt]
      simp
    have ha_sq : ‖a‖ ^ 2 = (N : ℝ) := by
      dsimp only [a]
      rw [J.norm_conj, hb_sq]
    have hSb_sq : ‖S b‖ ^ 2 = ‖t‖ ^ 2 * (N : ℝ) := by
      have h1 : ‖S b‖ = ‖t‖ * ‖b‖ := by
        change ‖t • matrixToCLM (cyclicShift N) b‖ = ‖t‖ * ‖b‖
        rw [norm_smul, norm_cyclicShift_clm hN']
      rw [h1, mul_pow, hb_sq]
    have hSa_sq : ‖S a‖ ^ 2 = ‖t‖ ^ 2 * (N : ℝ) := by
      have h1 : ‖S a‖ = ‖t‖ * ‖a‖ := by
        change ‖t • matrixToCLM (cyclicShift N) a‖ = ‖t‖ * ‖a‖
        rw [norm_smul, norm_cyclicShift_clm hN']
      rw [h1, mul_pow, ha_sq]
    have hdiff_nonneg : 0 ≤ (1 - ‖t‖ ^ 2) * (N : ℝ) := by
      have hc := hS.2.1 b
      have hsq : ‖S b‖ ^ 2 ≤ ‖b‖ ^ 2 := by nlinarith [norm_nonneg (S b), norm_nonneg b]
      rw [hSb_sq, hb_sq] at hsq
      linarith
    have hbil_val : bilForm J a ((S - opTranspose J S) b) =
        t * Complex.I * (((-2 * (N : ℝ) * Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) := by
      rw [bilForm_sub_opTranspose, bilForm_euclidean, bilForm_euclidean]
      have hSa_term : ∀ j : Fin N, (S a).ofLp j = t * a.ofLp ((cycNext hN').symm j) := by
        intro j
        change (t • matrixToCLM (cyclicShift N) a).ofLp j = t * a.ofLp ((cycNext hN').symm j)
        change t * (matrixToCLM (cyclicShift N) a).ofLp j = _
        rw [matrixToCLM_apply_ofLp, cyclicShift_mulVec hN']
      have hSb_term : ∀ j : Fin N, (S b).ofLp j = t * b.ofLp ((cycNext hN').symm j) := by
        intro j
        change t * (matrixToCLM (cyclicShift N) b).ofLp j = _
        rw [matrixToCLM_apply_ofLp, cyclicShift_mulVec hN']
      simp_rw [hSb_term, hSa_term]
      have hsum2 : ∑ j : Fin N, b.ofLp j * (t * a.ofLp ((cycNext hN').symm j)) =
          ∑ j : Fin N, b.ofLp (cycNext hN' j) * (t * a.ofLp j) := by
        rw [← Equiv.sum_comp (cycNext hN')]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(cycNext hN').symm_apply_apply]
      rw [hsum2, ← Finset.sum_sub_distrib]
      have hpt : ∀ j : Fin N,
          a.ofLp j * (t * b.ofLp ((cycNext hN').symm j)) - b.ofLp (cycNext hN' j) * (t * a.ofLp j) =
          t * (Complex.I * ((-2 * Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) := by
        intro j
        have hab1 : a.ofLp j * b.ofLp j = 1 := by
          dsimp only [a, J, euclideanRealStructure, b]
          rw [star_cexp_mul_I_real, ← Complex.exp_add]
          have h0 : Complex.I * ((-(((1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) * (j.val : ℝ) / (N : ℝ))) : ℝ) : ℂ) +
              Complex.I * ((((1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) * (j.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) = 0 := by
            push_cast; ring
          rw [h0, Complex.exp_zero]
        have hprev : b.ofLp ((cycNext hN').symm j) =
            Complex.exp (Complex.I * ((((-1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) *
              b.ofLp j := cexp_cycPrev hN' k j 1
        have hnext : b.ofLp (cycNext hN' j) =
            Complex.exp (Complex.I * ((((1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) *
              b.ofLp j := cexp_cycNext hN' k j 1
        rw [hprev, hnext]
        have hfac :
            a.ofLp j * (t * (Complex.exp (Complex.I * ((((-1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) * b.ofLp j)) -
              Complex.exp (Complex.I * ((((1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) * b.ofLp j * (t * a.ofLp j) =
            t * (a.ofLp j * b.ofLp j) *
              (Complex.exp (Complex.I * ((((-1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) -
                Complex.exp (Complex.I * ((((1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ))) := by
          ring
        rw [hfac, hab1, mul_one]
        congr 1
        set θ : ℝ := 2 * Real.pi * (k.val : ℝ) / (N : ℝ)
        have h1 : ((((-1 : ℤ) : ℝ) * θ : ℝ) : ℂ) = ((-θ : ℝ) : ℂ) := by push_cast; ring
        have h2 : ((((1 : ℤ) : ℝ) * θ : ℝ) : ℂ) = (θ : ℂ) := by push_cast; ring
        rw [h1, h2, cexp_mul_I_real (-θ), cexp_mul_I_real θ, Real.cos_neg, Real.sin_neg]
        push_cast
        ring
      simp_rw [hpt]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have hbil := hS.2.2 a b
    rw [hbil_val, ha_sq, hb_sq, hSa_sq, hSb_sq] at hbil
    have hnorm_lhs :
        ‖t * Complex.I * (((-2 * (N : ℝ) * Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ))‖ =
        ‖t‖ * (2 * |Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ))|) * (N : ℝ) := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hNpos]
      ring
    have hrhs :
        Γ * Real.sqrt ((N : ℝ) - ‖t‖ ^ 2 * (N : ℝ)) * Real.sqrt ((N : ℝ) - ‖t‖ ^ 2 * (N : ℝ)) =
        Γ * (1 - ‖t‖ ^ 2) * (N : ℝ) := by
      have hfac : (N : ℝ) - ‖t‖ ^ 2 * (N : ℝ) = (1 - ‖t‖ ^ 2) * (N : ℝ) := by ring
      rw [hfac, mul_assoc, Real.mul_self_sqrt hdiff_nonneg]
      ring
    rw [hnorm_lhs, hrhs] at hbil
    nlinarith
  have hkey : ‖t‖ * cN ≤ Γ * (1 - ‖t‖ ^ 2) := by
    dsimp only [cN, circConst]
    by_cases ht0 : ‖t‖ = 0
    · rw [ht0, zero_mul]
      exact mul_nonneg hS.1 (by norm_num)
    · have htpos : 0 < ‖t‖ := lt_of_le_of_ne (norm_nonneg t) (Ne.symm ht0)
      have hsup : Finset.sup' Finset.univ ⟨⟨0, hN'⟩, Finset.mem_univ _⟩
          (fun k : Fin N => |Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ))|) ≤
          Γ * (1 - ‖t‖ ^ 2) / (2 * ‖t‖) := by
        refine Finset.sup'_le _ _ fun k _ => ?_
        rw [le_div_iff₀ (by positivity)]
        linarith [hmode k]
      rw [le_div_iff₀ (by positivity)] at hsup
      linarith
  refine ⟨?_, ?_⟩
  · intro hΓ0
    rw [hΓ0, zero_mul] at hkey
    have h0 : ‖t‖ = 0 := by nlinarith [norm_nonneg t]
    exact norm_eq_zero.mp h0
  · intro hΓ
    set tStar : ℝ := (Real.sqrt (4 * Γ ^ 2 + cN ^ 2) - cN) / (2 * Γ)
    have hdisc : 0 ≤ 4 * Γ ^ 2 + cN ^ 2 := by positivity
    have hsqrt_gt : cN < Real.sqrt (4 * Γ ^ 2 + cN ^ 2) := by
      calc cN = Real.sqrt (cN ^ 2) := (Real.sqrt_sq (le_of_lt hcN_pos)).symm
        _ < Real.sqrt (4 * Γ ^ 2 + cN ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg cN) (by nlinarith)
    have htStar_pos : 0 < tStar := div_pos (by linarith) (by positivity)
    have htStar_eq : Γ * tStar ^ 2 + cN * tStar = Γ := by
      have h1 : 2 * Γ * tStar + cN = Real.sqrt (4 * Γ ^ 2 + cN ^ 2) := by
        dsimp only [tStar]
        rw [mul_div_cancel₀ _ (by positivity)]
        ring
      have h2 : (2 * Γ * tStar + cN) ^ 2 = 4 * Γ ^ 2 + cN ^ 2 := by
        rw [h1, Real.sq_sqrt hdisc]
      have h4 : 4 * Γ * (Γ * tStar ^ 2 + cN * tStar - Γ) = 0 := by linear_combination h2
      have h0 : Γ * tStar ^ 2 + cN * tStar - Γ = 0 :=
        (mul_eq_zero.mp h4).resolve_left (by positivity)
      linarith
    have hle : ‖t‖ ≤ tStar := by
      have hdiff : (‖t‖ - tStar) * (Γ * (‖t‖ + tStar) + cN) ≤ 0 := by
        nlinarith [hkey, htStar_eq]
      have hpos : 0 < Γ * (‖t‖ + tStar) + cN := by nlinarith [norm_nonneg t]
      nlinarith
    refine ⟨hle, ?_⟩
    have h1mt : 1 - tStar ^ 2 = cN * (Real.sqrt (4 * Γ ^ 2 + cN ^ 2) - cN) / (2 * Γ ^ 2) := by
      have h1 : 1 - tStar ^ 2 = cN * tStar / Γ := by
        rw [eq_div_iff (ne_of_gt hΓ)]
        linarith
      rw [h1]
      dsimp only [tStar]
      rw [mul_div_assoc', div_div, show 2 * Γ * Γ = 2 * Γ ^ 2 by ring]
    have hsq : ‖t‖ ^ 2 ≤ tStar ^ 2 := pow_le_pow_left₀ (norm_nonneg t) hle 2
    linarith

/-- Theorem 1(3b) Attainment: Exact real passive inverse-Cayley impedance network
`Z = (I_N + t P_N)(I_N - t P_N)⁻¹` attaining equality in Eq. (14) for every `N ≥ 3` and `Γ > 0`. -/
theorem theorem1_circulator_attainment (N : ℕ) (hN : 3 ≤ N) (Γ : ℝ) (hΓ : 0 < Γ) :
    let cN := circConst N (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hN)
    let t := (Real.sqrt (4 * Γ ^ 2 + cN ^ 2) - cN) / (2 * Γ)
    let B := (1 : Matrix (Fin N) (Fin N) ℝ) - t • cyclicShiftReal N
    let Z := ((1 : Matrix (Fin N) (Fin N) ℝ) + t • cyclicShiftReal N) * B⁻¹
    0 < t ∧ t < 1 ∧ IsUnit B.det ∧
    HasExactNetGamma Z Γ ∧
    1 - t ^ 2 = cN * (Real.sqrt (4 * Γ ^ 2 + cN ^ 2) - cN) / (2 * Γ ^ 2) := by
  intro cN t B Z
  have hN' : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hcN_pos : 0 < cN := circConst_pos N hN
  have hdisc : 0 ≤ 4 * Γ ^ 2 + cN ^ 2 := by positivity
  have hsqrt_gt : cN < Real.sqrt (4 * Γ ^ 2 + cN ^ 2) := by
    calc cN = Real.sqrt (cN ^ 2) := (Real.sqrt_sq (le_of_lt hcN_pos)).symm
      _ < Real.sqrt (4 * Γ ^ 2 + cN ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg cN) (by nlinarith)
  have ht_pos : 0 < t := div_pos (by linarith) (by positivity)
  have ht_eq : Γ * t ^ 2 + cN * t = Γ := by
    have h1 : 2 * Γ * t + cN = Real.sqrt (4 * Γ ^ 2 + cN ^ 2) := by
      dsimp only [t]
      rw [mul_div_cancel₀ _ (by positivity)]
      ring
    have h2 : (2 * Γ * t + cN) ^ 2 = 4 * Γ ^ 2 + cN ^ 2 := by
      rw [h1, Real.sq_sqrt hdisc]
    have h4 : 4 * Γ * (Γ * t ^ 2 + cN * t - Γ) = 0 := by linear_combination h2
    have h0 : Γ * t ^ 2 + cN * t - Γ = 0 :=
      (mul_eq_zero.mp h4).resolve_left (by positivity)
    linarith
  have h1mt2_eq : 1 - t ^ 2 = cN * (Real.sqrt (4 * Γ ^ 2 + cN ^ 2) - cN) / (2 * Γ ^ 2) := by
    have h1 : 1 - t ^ 2 = cN * t / Γ := by
      rw [eq_div_iff (ne_of_gt hΓ)]
      linarith
    rw [h1]
    dsimp only [t]
    rw [mul_div_assoc', div_div, show 2 * Γ * Γ = 2 * Γ ^ 2 by ring]
  have h1mt2_pos : 0 < 1 - t ^ 2 := by
    have : 1 - t ^ 2 = cN * t / Γ := by
      rw [eq_div_iff (ne_of_gt hΓ)]
      linarith
    rw [this]
    positivity
  have ht_lt1 : t < 1 := by nlinarith
  let P := cyclicShiftReal N
  have hB : IsUnit B.det := by
    have htN_lt1 : t ^ N < 1 := pow_lt_one₀ (le_of_lt ht_pos) ht_lt1 (by omega)
    have h1mtN_ne : 1 - t ^ N ≠ 0 := by linarith
    let C : Matrix (Fin N) (Fin N) ℝ :=
      (1 - t ^ N)⁻¹ • (∑ k ∈ Finset.range N, (t • P) ^ k)
    have hBC : B * C = 1 := by
      dsimp only [B, C, P]
      have hsub : (1 : Matrix (Fin N) (Fin N) ℝ) - (t ^ N) • (1 : Matrix (Fin N) (Fin N) ℝ) =
          (1 - t ^ N) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
        rw [sub_smul, one_smul]
      rw [mul_smul_comm, one_sub_mul_geom_sum, smul_pow, cyclicShiftReal_pow_N hN', hsub,
        smul_smul, inv_mul_cancel₀ h1mtN_ne, one_smul]
    have hdet : B.det * C.det = 1 := by
      rw [← Matrix.det_mul, hBC, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, zero_mul] at hdet; norm_num at hdet
  refine ⟨ht_pos, ht_lt1, hB, ?_, h1mt2_eq⟩
  have hBBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB
  have hBinvB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB
  have hBTinvBT : (B⁻¹)ᵀ * Bᵀ = 1 := by
    calc (B⁻¹)ᵀ * Bᵀ = (B * B⁻¹)ᵀ := (Matrix.transpose_mul B B⁻¹).symm
      _ = 1 := by rw [hBBinv, Matrix.transpose_one]
  have hPTP : Pᵀ * P = 1 := cyclicShiftReal_transpose_mul hN'
  have hZ_eq : Z = (2 : ℝ) • B⁻¹ - 1 := by
    have h1 : (1 : Matrix (Fin N) (Fin N) ℝ) + t • P = (2 : ℝ) • 1 - B := by
      ext i j
      simp [B, P]
      ring
    calc Z = ((1 : Matrix (Fin N) (Fin N) ℝ) + t • P) * B⁻¹ := rfl
      _ = ((2 : ℝ) • 1 - B) * B⁻¹ := by rw [h1]
      _ = (2 : ℝ) • B⁻¹ - 1 := by rw [sub_mul, smul_mul_assoc, one_mul, hBBinv]
  have hZT_eq : Zᵀ = (2 : ℝ) • (B⁻¹)ᵀ - 1 := by
    rw [hZ_eq, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
  have h1 : (B⁻¹)ᵀ * Bᵀ * B⁻¹ = B⁻¹ := by rw [hBTinvBT, one_mul]
  have h2 : (B⁻¹)ᵀ * B * B⁻¹ = (B⁻¹)ᵀ := by rw [Matrix.mul_assoc, hBBinv, mul_one]
  have h3 : (B⁻¹)ᵀ * (Bᵀ * B) * B⁻¹ = 1 := by
    rw [← Matrix.mul_assoc (B⁻¹)ᵀ Bᵀ B, hBTinvBT, one_mul, hBBinv]
  have hSym : realSymPart Z = (1 - t ^ 2) • ((B⁻¹)ᵀ * B⁻¹) := by
    have hBT : Bᵀ = 1 - t • Pᵀ := by simp [B, P]
    have hBTB : Bᵀ * B = 1 - t • P - t • Pᵀ + (t ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      rw [hBT]
      change (1 - t • Pᵀ) * (1 - t • P) = _
      simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
        hPTP]
      rw [smul_sub, smul_smul, ← sq]
      abel
    have hmid : Bᵀ + B - Bᵀ * B = (1 - t ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      rw [hBTB, hBT]
      change (1 - t • Pᵀ) + (1 - t • P) - (1 - t • P - t • Pᵀ + t ^ 2 • 1) = (1 - t ^ 2) • 1
      rw [sub_smul, one_smul]
      abel
    calc realSymPart Z
        = B⁻¹ + (B⁻¹)ᵀ - 1 := by ext i j; simp [realSymPart, hZ_eq]; ring
      _ = (B⁻¹)ᵀ * Bᵀ * B⁻¹ + (B⁻¹)ᵀ * B * B⁻¹ - (B⁻¹)ᵀ * (Bᵀ * B) * B⁻¹ := by
            rw [h1, h2, h3]
      _ = (B⁻¹)ᵀ * (Bᵀ + B - Bᵀ * B) * B⁻¹ := by
            simp only [mul_add, add_mul, mul_sub, sub_mul]
      _ = (B⁻¹)ᵀ * ((1 - t ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) * B⁻¹ := by rw [hmid]
      _ = (1 - t ^ 2) • ((B⁻¹)ᵀ * B⁻¹) := by rw [mul_smul_comm, smul_mul_assoc, mul_one]
  have hSkew : realSkewPart Z = t • ((B⁻¹)ᵀ * (P - Pᵀ) * B⁻¹) := by
    have hBsub : Bᵀ - B = t • (P - Pᵀ) := by
      have hBT : Bᵀ = 1 - t • Pᵀ := by simp [B, P]
      rw [hBT]
      change (1 - t • Pᵀ) - (1 - t • P) = t • (P - Pᵀ)
      rw [smul_sub]
      abel
    calc realSkewPart Z
        = B⁻¹ - (B⁻¹)ᵀ := by ext i j; simp [realSkewPart, hZ_eq]; ring
      _ = (B⁻¹)ᵀ * Bᵀ * B⁻¹ - (B⁻¹)ᵀ * B * B⁻¹ := by rw [h1, h2]
      _ = (B⁻¹)ᵀ * (Bᵀ - B) * B⁻¹ := by simp only [mul_sub, sub_mul]
      _ = (B⁻¹)ᵀ * (t • (P - Pᵀ)) * B⁻¹ := by rw [hBsub]
      _ = t • ((B⁻¹)ᵀ * (P - Pᵀ) * B⁻¹) := by rw [mul_smul_comm, smul_mul_assoc]
  have hsmul_mulVec : ∀ (c : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ),
      (c • M).mulVec w = c • (M.mulVec w) := fun c M w => by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hRu : ∀ u : Fin N → ℝ,
      dotProduct u ((realSymPart Z).mulVec u) =
        (1 - t ^ 2) * dotProduct (B⁻¹.mulVec u) (B⁻¹.mulVec u) := by
    intro u
    rw [hSym, hsmul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      dotProduct_transpose_mulVec]
  have hKuv : ∀ u v : Fin N → ℝ,
      dotProduct u ((realSkewPart Z).mulVec v) =
        t * dotProduct (B⁻¹.mulVec u) ((P - Pᵀ).mulVec (B⁻¹.mulVec v)) := by
    intro u v
    rw [hSkew, hsmul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec, ← Matrix.mulVec_mulVec]
  have hPosDef : (realSymPart Z).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨realSymPart_isHermitian Z, fun u hu => ?_⟩
    have hstar : star u = u := by ext i; simp
    rw [hstar, hRu u]
    have hx_ne : B⁻¹.mulVec u ≠ 0 := by
      intro h0
      apply hu
      have := congr_arg (B.mulVec) h0
      rw [Matrix.mulVec_mulVec, hBBinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    have hx_pos : 0 < dotProduct (B⁻¹.mulVec u) (B⁻¹.mulVec u) := by
      have ⟨i, hi⟩ : ∃ i : Fin N, B⁻¹.mulVec u i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx_ne (funext hall)
      have hterm : 0 < B⁻¹.mulVec u i * B⁻¹.mulVec u i := by
        nlinarith [sq_pos_of_ne_zero hi]
      have hle : B⁻¹.mulVec u i * B⁻¹.mulVec u i ≤
          ∑ j : Fin N, B⁻¹.mulVec u j * B⁻¹.mulVec u j :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (B⁻¹.mulVec u j)) (Finset.mem_univ i)
      exact lt_of_lt_of_le hterm hle
    exact mul_pos h1mt2_pos hx_pos
  have hΓ_eq : t * cN = Γ * (1 - t ^ 2) := by linarith
  refine ⟨⟨le_of_lt hΓ, hPosDef, fun u v => ?_⟩, ?_⟩
  · rw [hKuv u v, hRu u, hRu v]
    set x := B⁻¹.mulVec u
    set y := B⁻¹.mulVec v
    have hxx : 0 ≤ dotProduct x x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have hyy : 0 ≤ dotProduct y y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
    have hcs := abs_dotProduct_le x ((P - Pᵀ).mulVec y)
    have hnorm := skew_cyclicShift_norm_sq_le hN' y
    have hsqrt_norm : Real.sqrt (dotProduct ((P - Pᵀ).mulVec y) ((P - Pᵀ).mulVec y)) ≤
        cN * Real.sqrt (dotProduct y y) := by
      calc Real.sqrt (dotProduct ((P - Pᵀ).mulVec y) ((P - Pᵀ).mulVec y))
          ≤ Real.sqrt (cN ^ 2 * dotProduct y y) := Real.sqrt_le_sqrt hnorm
        _ = Real.sqrt (cN ^ 2) * Real.sqrt (dotProduct y y) := Real.sqrt_mul (sq_nonneg cN) _
        _ = cN * Real.sqrt (dotProduct y y) := by rw [Real.sqrt_sq (le_of_lt hcN_pos)]
    rw [abs_mul, abs_of_pos ht_pos, Real.sqrt_mul (le_of_lt h1mt2_pos),
      Real.sqrt_mul (le_of_lt h1mt2_pos)]
    calc t * |dotProduct x ((P - Pᵀ).mulVec y)|
        ≤ t * (Real.sqrt (dotProduct x x) *
            Real.sqrt (dotProduct ((P - Pᵀ).mulVec y) ((P - Pᵀ).mulVec y))) :=
          mul_le_mul_of_nonneg_left hcs (le_of_lt ht_pos)
      _ ≤ t * (Real.sqrt (dotProduct x x) * (cN * Real.sqrt (dotProduct y y))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsqrt_norm (Real.sqrt_nonneg _)) (le_of_lt ht_pos)
      _ = (t * cN) * (Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y)) := by ring
      _ = (Γ * (1 - t ^ 2)) * (Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y)) := by
          rw [hΓ_eq]
      _ = Γ * (Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) *
            (Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y)) := by
          rw [Real.mul_self_sqrt (le_of_lt h1mt2_pos)]
      _ = Γ * (Real.sqrt (1 - t ^ 2) * Real.sqrt (dotProduct x x)) *
            (Real.sqrt (1 - t ^ 2) * Real.sqrt (dotProduct y y)) := by ring
  · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, hN'⟩, Finset.mem_univ _⟩)
      (fun k : Fin N => |Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ))|)
    set θ : ℝ := 2 * Real.pi * (k.val : ℝ) / (N : ℝ)
    have hcN_eq : cN = 2 * |Real.sin θ| := by
      dsimp only [cN, circConst]
      rw [hk]
    have hsin_ne : Real.sin θ ≠ 0 := by
      intro h0
      rw [h0, abs_zero, mul_zero] at hcN_eq
      linarith
    let x : Fin N → ℝ := fun j => Real.cos ((j.val : ℝ) * θ)
    let y : Fin N → ℝ := fun j => Real.sin ((j.val : ℝ) * θ)
    have hsin_next : ∀ j : Fin N, y (cycNext hN' j) = Real.sin ((j.val : ℝ) * θ + θ) := by
      intro j
      have h := congr_arg Complex.im (cexp_cycNext hN' k j 1)
      rw [← Complex.exp_add] at h
      have hL : Complex.I * ((((1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) * ((cycNext hN' j).val : ℝ) / (N : ℝ)) : ℝ) : ℂ) =
          Complex.I * ((((cycNext hN' j).val : ℝ) * θ : ℝ) : ℂ) := by
        dsimp only [θ]; push_cast; ring
      have hR : Complex.I * ((((1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) +
          Complex.I * ((((1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) * (j.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) =
          Complex.I * (((j.val : ℝ) * θ + θ : ℝ) : ℂ) := by
        dsimp only [θ]; push_cast; ring
      rw [hL, hR, cexp_mul_I_real, cexp_mul_I_real] at h
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at h
      exact h
    have hsin_prev : ∀ j : Fin N, y ((cycNext hN').symm j) = Real.sin ((j.val : ℝ) * θ - θ) := by
      intro j
      have h := congr_arg Complex.im (cexp_cycPrev hN' k j 1)
      rw [← Complex.exp_add] at h
      have hL : Complex.I * ((((1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) * (((cycNext hN').symm j).val : ℝ) / (N : ℝ)) : ℝ) : ℂ) =
          Complex.I * (((((cycNext hN').symm j).val : ℝ) * θ : ℝ) : ℂ) := by
        dsimp only [θ]; push_cast; ring
      have hR : Complex.I * ((((-1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) +
          Complex.I * ((((1 : ℤ) : ℝ) * (2 * Real.pi * (k.val : ℝ) * (j.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) =
          Complex.I * (((j.val : ℝ) * θ - θ : ℝ) : ℂ) := by
        dsimp only [θ]; push_cast; ring
      rw [hL, hR, cexp_mul_I_real, cexp_mul_I_real] at h
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at h
      exact h
    have hPPty : (P - Pᵀ).mulVec y = (-2 * Real.sin θ) • x := by
      ext j
      rw [Matrix.sub_mulVec, Pi.sub_apply, cyclicShiftReal_mulVec hN',
        cyclicShiftReal_transpose_mulVec hN', hsin_prev j, hsin_next j,
        Real.sin_sub, Real.sin_add]
      simp only [Pi.smul_apply, smul_eq_mul, x]
      ring
    have hsum_cos2 : ∑ j : Fin N, Real.cos (2 * ((j.val : ℝ) * θ)) = 0 := by
      set q : ℂ := Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ))
      have hq1 : q ≠ 1 := by
        intro h1
        have hre := congr_arg Complex.re h1
        rw [show q = Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) from rfl, cexp_mul_I_real] at hre
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, Complex.one_re, mul_zero] at hre
        have hcos2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
          rw [Real.cos_two_mul]
          linarith [Real.sin_sq_add_cos_sq θ]
        have hsin0 : Real.sin θ = 0 := by
          have hsq : Real.sin θ ^ 2 = 0 := by linarith
          exact sq_eq_zero_iff.mp hsq
        exact hsin_ne hsin0
      have hqN : q ^ N = 1 := by
        dsimp only [q]
        rw [← Complex.exp_natCast_mul]
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have harg : (N : ℂ) * (Complex.I * ((2 * θ : ℝ) : ℂ)) =
            Complex.I * ((2 * Real.pi * ((2 * k.val : ℕ) : ℝ) : ℝ) : ℂ) := by
          dsimp only [θ]
          push_cast
          have hmul : (N : ℂ) * (2 * Real.pi * (k.val : ℂ) / (N : ℂ)) =
              2 * Real.pi * (k.val : ℂ) := mul_div_cancel₀ _ hN0
          linear_combination 2 * Complex.I * hmul
        rw [harg]
        exact cexp_I_two_pi_mul_nat (2 * k.val)
      have hsum_q := fin_geom_sum_eq_zero q hq1 hqN
      have hre := congr_arg Complex.re hsum_q
      rw [Complex.re_sum, Complex.zero_re] at hre
      have hterm : ∀ j : Fin N, (q ^ j.val).re = Real.cos (2 * ((j.val : ℝ) * θ)) := by
        intro j
        dsimp only [q]
        rw [← Complex.exp_natCast_mul]
        have harg : (j.val : ℂ) * (Complex.I * ((2 * θ : ℝ) : ℂ)) =
            Complex.I * ((2 * ((j.val : ℝ) * θ) : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg, cexp_mul_I_real]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
      simp_rw [hterm] at hre
      exact hre
    have hdiff_xy : dotProduct x x - dotProduct y y = 0 := by
      simp only [dotProduct, x, y, ← Finset.sum_sub_distrib]
      have hpt : ∀ j : Fin N,
          Real.cos ((j.val : ℝ) * θ) * Real.cos ((j.val : ℝ) * θ) -
            Real.sin ((j.val : ℝ) * θ) * Real.sin ((j.val : ℝ) * θ) =
          Real.cos (2 * ((j.val : ℝ) * θ)) := by
        intro j
        have h2 : 2 * ((j.val : ℝ) * θ) = (j.val : ℝ) * θ + (j.val : ℝ) * θ := by ring
        rw [h2, Real.cos_add]
      simp_rw [hpt]
      exact hsum_cos2
    have hadd_xy : dotProduct x x + dotProduct y y = (N : ℝ) := by
      simp only [dotProduct, x, y, ← Finset.sum_add_distrib]
      have hpt : ∀ j : Fin N,
          Real.cos ((j.val : ℝ) * θ) * Real.cos ((j.val : ℝ) * θ) +
            Real.sin ((j.val : ℝ) * θ) * Real.sin ((j.val : ℝ) * θ) = 1 := by
        intro j
        simpa [sq] using Real.cos_sq_add_sin_sq ((j.val : ℝ) * θ)
      simp_rw [hpt]
      simp
    have hxx : dotProduct x x = (N : ℝ) / 2 := by linarith
    have hyy : dotProduct y y = (N : ℝ) / 2 := by linarith
    let u := B.mulVec x
    let v := B.mulVec y
    have hBinv_u : B⁻¹.mulVec u = x := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, hBinvB, Matrix.one_mulVec]
    have hBinv_v : B⁻¹.mulVec v = y := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, hBinvB, Matrix.one_mulVec]
    refine ⟨u, v, ?_, ?_, ?_⟩
    · rw [hRu u, hBinv_u, hxx]; positivity
    · rw [hRu v, hBinv_v, hyy]; positivity
    · rw [hKuv u v, hRu u, hRu v, hBinv_u, hBinv_v, hPPty, dotProduct_smul, smul_eq_mul,
        hxx, hyy, mul_assoc Γ, Real.mul_self_sqrt (by positivity), abs_mul, abs_of_pos ht_pos,
        abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) / 2)]
      calc t * (2 * |Real.sin θ| * ((N : ℝ) / 2))
          = (t * cN) * ((N : ℝ) / 2) := by rw [hcN_eq]; ring
        _ = Γ * ((1 - t ^ 2) * ((N : ℝ) / 2)) := by rw [hΓ_eq]; ring

/-- Matched reciprocal-load termination of port 3 of a symmetric 3-port circulator `S = t P₃`
leaves the 2-port forward transmission identically `t`, trapped at the `c₃ = √3` floor. -/
theorem theorem1_terminated_3port_circulator (t : ℂ) (Γ : ℝ) (hΓ : 0 < Γ)
    (hS : HasBilinearNRBound (euclideanRealStructure 3)
      (t • matrixToCLM (cyclicShift 3)) Γ) :
    let S3 := t • cyclicShift 3
    let S2 : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j => S3 i.castSucc j.castSucc
    S2 = !![0, 0; t, 0] ∧
    1 - ‖S2 1 0‖ ^ 2 ≥
      Real.sqrt 3 * (Real.sqrt (4 * Γ ^ 2 + 3) - Real.sqrt 3) / (2 * Γ ^ 2) := by
  intro S3 S2
  have hS2 : S2 = !![0, 0; t, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S2, S3, cyclicShift]
  refine ⟨hS2, ?_⟩
  have h10 : S2 1 0 = t := by
    rw [hS2]
    rfl
  rw [h10]
  have hfloor := ((theorem1_circulator_floor 3 (by omega) t Γ hS).2 hΓ).2
  rw [theorem1_circulator_constants.1, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hfloor
  exact hfloor

end NonreciprocalMaxwell

end
