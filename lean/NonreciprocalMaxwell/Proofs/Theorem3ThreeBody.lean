-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NonreciprocalMaxwell.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 3 Part II (`thm:rht` (3) & `rem:loewner`, Remark 2): Green's-Operator Resolvent Identity,
Circular-Dichroism Loewner Sandwich, and 3-Body Persistent-Current Bound
-/

@[expose] public section

namespace NonreciprocalMaxwell

open scoped BigOperators Matrix ComplexOrder

/-! ### Private Algebraic, Quadratic-Form, Spectral, and Frobenius Helpers -/

private lemma re_mul_star_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg z), Complex.normSq_apply,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma re_self_mul_star (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, re_mul_star_self]

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [re_mul_star_self, Complex.ofReal_re]
  · rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    ring

private lemma abs_re_le_norm_complex (z : ℂ) : |z.re| ≤ ‖z‖ := by
  rw [← Real.sqrt_sq_eq_abs, Complex.norm_def]
  exact Real.sqrt_le_sqrt (by rw [Complex.normSq_apply]; nlinarith)

private lemma abs_im_le_norm_complex (z : ℂ) : |z.im| ≤ ‖z‖ := by
  rw [← Real.sqrt_sq_eq_abs, Complex.norm_def]
  exact Real.sqrt_le_sqrt (by rw [Complex.normSq_apply]; nlinarith)

private lemma imH_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    imH Mᵀ = (imH M)ᵀ := by
  ext i j
  simp [imH, Matrix.transpose_apply, Matrix.conjTranspose_apply]

private lemma imH_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    imH (A - B) = imH A - imH B := by
  ext i j
  simp only [imH, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    smul_eq_mul, star_sub]
  ring

private lemma dotProduct_star_conjTranspose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (u : Fin n → ℂ) (v : Fin m → ℂ) :
    dotProduct (star u) (Aᴴ *ᵥ v) = star (dotProduct (star v) (A *ᵥ u)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma dotProduct_star_mulVec_eq {m n : ℕ}
    (U : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) (w : Fin m → ℂ) :
    dotProduct (star (U *ᵥ v)) w = dotProduct (star v) (Uᴴ *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma star_mulVec_dotProduct_mulVec {m n : ℕ}
    (U : Matrix (Fin m) (Fin n) ℂ) (A : Matrix (Fin m) (Fin m) ℂ) (v : Fin n → ℂ) :
    dotProduct (star (U *ᵥ v)) (A *ᵥ (U *ᵥ v)) = dotProduct (star v) ((Uᴴ * A * U) *ᵥ v) := by
  rw [dotProduct_star_mulVec_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private lemma re_dotProduct_imH {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    Complex.re (dotProduct (star u) ((imH A).mulVec u)) =
      Complex.im (dotProduct (star u) (A.mulVec u)) := by
  have hsub : (imH A).mulVec u = (1 / (2 * Complex.I)) • (A *ᵥ u - Aᴴ *ᵥ u) := by
    ext i
    simp only [imH, Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.sub_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h1 : dotProduct (star u) ((imH A).mulVec u) =
      (1 / (2 * Complex.I)) *
        (dotProduct (star u) (A *ᵥ u) - star (dotProduct (star u) (A *ᵥ u))) := by
    rw [hsub, dotProduct_smul, dotProduct_sub, smul_eq_mul, dotProduct_star_conjTranspose]
  have h2 : (1 / (2 * Complex.I)) *
        (dotProduct (star u) (A *ᵥ u) - star (dotProduct (star u) (A *ᵥ u))) =
      ((Complex.im (dotProduct (star u) (A *ᵥ u)) : ℝ) : ℂ) := by
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by
      intro h
      have hi := congr_arg Complex.im h
      simp at hi
    rw [one_div, inv_mul_eq_iff_eq_mul₀ h2I]
    apply Complex.ext
    · simp
    · simp
      ring
  rw [h1, h2, Complex.ofReal_re]

private lemma dissipQuad_star {n : ℕ} (χ : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    dissipQuad χ (star u) = dissipQuad χᵀ u := by
  simp only [dissipQuad, imH_transpose]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma finsupp_quad_eq_dotProduct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) (fx : Fin n →₀ ℂ) (hfx : ∀ i, fx i = x i) :
    (fx.sum fun i xi => fx.sum fun j xj => star xi * M i j * xj) =
      dotProduct (star x) (M.mulVec x) := by
  simp only [Finsupp.sum]
  simp_rw [hfx]
  have h1 : ∀ i : Fin n, (∑ j ∈ fx.support, star (x i) * M i j * x j) =
      ∑ j : Fin n, star (x i) * M i j * x j := fun i => by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    have hj0 : x j = 0 := by
      rw [← hfx j]
      by_contra h
      exact hj ((fx.mem_support_toFun j).mpr h)
    simp [hj0]
  simp_rw [h1]
  have h2 : (∑ i ∈ fx.support, ∑ j : Fin n, star (x i) * M i j * x j) =
      ∑ i : Fin n, ∑ j : Fin n, star (x i) * M i j * x j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have hi0 : x i = 0 := by
      rw [← hfx i]
      by_contra h
      exact hi ((fx.mem_support_toFun i).mpr h)
    simp [hi0]
  rw [h2]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma posSemidef_re_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) (x : Fin n → ℂ) :
    0 ≤ Complex.re (dotProduct (star x) (M.mulVec x)) := by
  classical
  obtain ⟨_, hNonneg⟩ := hM
  let fx : Fin n →₀ ℂ := ⟨Finset.univ.filter (fun i => x i ≠ 0), x, fun i => by simp⟩
  have hle : (0 : ℂ) ≤ fx.sum fun i xi => fx.sum fun j xj => star xi * M i j * xj := hNonneg fx
  rw [finsupp_quad_eq_dotProduct M x fx (fun _ => rfl)] at hle
  simpa using (Complex.le_def.mp hle).1

private lemma posDef_re_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosDef) {x : Fin n → ℂ} (hx : x ≠ 0) :
    0 < Complex.re (dotProduct (star x) (M.mulVec x)) := by
  classical
  obtain ⟨_, hPos⟩ := hM
  let fx : Fin n →₀ ℂ := ⟨Finset.univ.filter (fun i => x i ≠ 0), x, fun i => by simp⟩
  have hfx_ne : fx ≠ 0 := by
    intro h
    apply hx
    funext i
    have hi : fx i = (0 : Fin n →₀ ℂ) i := congr_arg (fun f : Fin n →₀ ℂ => f i) h
    simpa [fx] using hi
  have hlt : (0 : ℂ) < fx.sum fun i xi => fx.sum fun j xj => star xi * M i j * xj := hPos hfx_ne
  rw [finsupp_quad_eq_dotProduct M x fx (fun _ => rfl)] at hlt
  simpa using (Complex.lt_def.mp hlt).1

private lemma sesq_smul_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (x y : Fin n → ℂ) :
    dotProduct (star (c • x)) (A *ᵥ y) = star c * dotProduct (star x) (A *ᵥ y) := by
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma sesq_smul_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (x y : Fin n → ℂ) :
    dotProduct (star x) (A *ᵥ (c • y)) = c * dotProduct (star x) (A *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma sesq_add_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (a b c d : ℂ) (x y : Fin n → ℂ) :
    dotProduct (star (a • x + b • y)) (A *ᵥ (c • x + d • y)) =
      star a * c * dotProduct (star x) (A *ᵥ x) +
      star a * d * dotProduct (star x) (A *ᵥ y) +
      star b * c * dotProduct (star y) (A *ᵥ x) +
      star b * d * dotProduct (star y) (A *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.star_apply, Pi.smul_apply,
    smul_eq_mul, star_add, star_mul', Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma sq_sum_mul_le {α : Type*} [Fintype α] (a b : α → ℝ) :
    (∑ i : α, a i * b i) ^ 2 ≤ (∑ i : α, a i ^ 2) * (∑ i : α, b i ^ 2) := by
  set A := ∑ i : α, a i ^ 2
  set B := ∑ i : α, b i ^ 2
  set C := ∑ i : α, a i * b i
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have ha : ∀ i : α, a i = 0 := by
      intro i
      have hle : a i ^ 2 ≤ A :=
        Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
      have hsq : a i ^ 2 = 0 := le_antisymm (hA0 ▸ hle) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq
    have hC0 : C = 0 := Finset.sum_eq_zero fun i _ => by simp [ha i]
    rw [hC0, ← hA0]
    simp
  · have h0 : 0 ≤ ∑ i : α, (A * b i - C * a i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp : ∑ i : α, (A * b i - C * a i) ^ 2 = A * (A * B - C ^ 2) := by
      have h1 : ∀ i : α, (A * b i - C * a i) ^ 2 =
          A ^ 2 * b i ^ 2 - (2 * A * C) * (a i * b i) + C ^ 2 * a i ^ 2 := fun i => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hexp] at h0
    nlinarith

private noncomputable def vecNormSq {m : ℕ} (x : Fin m → ℂ) : ℝ :=
  ∑ i : Fin m, ‖x i‖ ^ 2

private noncomputable def vecNorm {m : ℕ} (x : Fin m → ℂ) : ℝ :=
  Real.sqrt (vecNormSq x)

private lemma vecNormSq_nonneg {m : ℕ} (x : Fin m → ℂ) : 0 ≤ vecNormSq x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (‖x i‖)

private lemma vecNorm_nonneg {m : ℕ} (x : Fin m → ℂ) : 0 ≤ vecNorm x :=
  Real.sqrt_nonneg _

private lemma vecNorm_sq {m : ℕ} (x : Fin m → ℂ) : vecNorm x ^ 2 = vecNormSq x :=
  Real.sq_sqrt (vecNormSq_nonneg x)

private lemma vecNormSq_eq_re_dotProduct {m : ℕ} (x : Fin m → ℂ) :
    vecNormSq x = Complex.re (dotProduct (star x) x) := by
  simp only [vecNormSq, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => (re_mul_star_self (x i)).symm

private lemma vecNorm_star {m : ℕ} (x : Fin m → ℂ) : vecNorm (star x) = vecNorm x := by
  simp only [vecNorm, vecNormSq, Pi.star_apply, norm_star]

private lemma norm_dotProduct_le {m : ℕ} (x y : Fin m → ℂ) :
    ‖dotProduct x y‖ ≤ vecNorm x * vecNorm y := by
  have h1 : ‖dotProduct x y‖ ≤ ∑ i : Fin m, ‖x i‖ * ‖y i‖ := by
    calc ‖∑ i : Fin m, x i * y i‖
        ≤ ∑ i : Fin m, ‖x i * y i‖ := norm_sum_le _ _
      _ = ∑ i : Fin m, ‖x i‖ * ‖y i‖ := by simp only [norm_mul]
  have h2 : ∑ i : Fin m, ‖x i‖ * ‖y i‖ ≤ vecNorm x * vecNorm y := by
    have hnn : 0 ≤ ∑ i : Fin m, ‖x i‖ * ‖y i‖ :=
      Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [← Real.sqrt_sq hnn, vecNorm, vecNorm, ← Real.sqrt_mul (vecNormSq_nonneg x)]
    exact Real.sqrt_le_sqrt (sq_sum_mul_le (fun i => ‖x i‖) (fun i => ‖y i‖))
  exact le_trans h1 h2

private lemma norm_dotProduct_star_le {m : ℕ} (x y : Fin m → ℂ) :
    ‖dotProduct (star x) y‖ ≤ vecNorm x * vecNorm y := by
  simpa [vecNorm_star] using norm_dotProduct_le (star x) y

private noncomputable def frobSq {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℂ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin k, ‖X i j‖ ^ 2

private noncomputable def frobNorm {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℂ) : ℝ :=
  Real.sqrt (frobSq X)

private lemma frobSq_nonneg {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℂ) : 0 ≤ frobSq X :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (‖X i j‖)

private lemma frobNorm_nonneg {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℂ) : 0 ≤ frobNorm X :=
  Real.sqrt_nonneg _

private lemma frobNorm_sq {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℂ) :
    frobNorm X ^ 2 = frobSq X :=
  Real.sq_sqrt (frobSq_nonneg X)

private lemma frobSq_eq_re_trace {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℂ) :
    frobSq X = Complex.re (Matrix.trace (X * Xᴴ)) := by
  simp only [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (re_self_mul_star (X i j)).symm

private lemma frobSq_transpose {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℂ) :
    frobSq Xᵀ = frobSq X := by
  simp only [frobSq, Matrix.transpose_apply]
  exact Finset.sum_comm

private lemma frobNorm_transpose {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℂ) :
    frobNorm Xᵀ = frobNorm X := by
  simp only [frobNorm, frobSq_transpose]

private lemma frobSq_conjTranspose {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℂ) :
    frobSq Xᴴ = frobSq X := by
  simp only [frobSq, Matrix.conjTranspose_apply, norm_star]
  exact Finset.sum_comm

private lemma frobNorm_conjTranspose {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℂ) :
    frobNorm Xᴴ = frobNorm X := by
  simp only [frobNorm, frobSq_conjTranspose]

private lemma frobNorm_neg {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℂ) :
    frobNorm (-X) = frobNorm X := by
  simp only [frobNorm, frobSq, Matrix.neg_apply, norm_neg]

private lemma frobNorm_add_le {m k : ℕ} (X Y : Matrix (Fin m) (Fin k) ℂ) :
    frobNorm (X + Y) ≤ frobNorm X + frobNorm Y := by
  have hcs := sq_sum_mul_le (fun p : Fin m × Fin k => ‖X p.1 p.2‖)
    (fun p : Fin m × Fin k => ‖Y p.1 p.2‖)
  have hX : ∑ p : Fin m × Fin k, ‖X p.1 p.2‖ ^ 2 = frobSq X := Fintype.sum_prod_type _
  have hY : ∑ p : Fin m × Fin k, ‖Y p.1 p.2‖ ^ 2 = frobSq Y := Fintype.sum_prod_type _
  have hXY_nonneg : 0 ≤ ∑ p : Fin m × Fin k, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ :=
    Finset.sum_nonneg fun p _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hXY : ∑ p : Fin m × Fin k, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ ≤ frobNorm X * frobNorm Y := by
    rw [← Real.sqrt_sq hXY_nonneg, frobNorm, frobNorm, ← Real.sqrt_mul (frobSq_nonneg X)]
    rw [hX, hY] at hcs
    exact Real.sqrt_le_sqrt hcs
  have hsq : frobSq (X + Y) ≤ (frobNorm X + frobNorm Y) ^ 2 := by
    have h1 : frobSq (X + Y) ≤ ∑ i : Fin m, ∑ j : Fin k, (‖X i j‖ + ‖Y i j‖) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have htri : ‖(X + Y) i j‖ ≤ ‖X i j‖ + ‖Y i j‖ := norm_add_le (X i j) (Y i j)
      nlinarith [norm_nonneg ((X + Y) i j)]
    have h2 : ∑ i : Fin m, ∑ j : Fin k, (‖X i j‖ + ‖Y i j‖) ^ 2 =
        frobSq X + 2 * (∑ p : Fin m × Fin k, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖) + frobSq Y := by
      rw [Fintype.sum_prod_type]
      have hpt : ∀ i j, (‖X i j‖ + ‖Y i j‖) ^ 2 =
          ‖X i j‖ ^ 2 + 2 * (‖X i j‖ * ‖Y i j‖) + ‖Y i j‖ ^ 2 := fun i j => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [frobSq]
    rw [h2] at h1
    have hfx : frobNorm X ^ 2 = frobSq X := frobNorm_sq X
    have hfy : frobNorm Y ^ 2 = frobSq Y := frobNorm_sq Y
    nlinarith
  rw [frobNorm]
  calc Real.sqrt (frobSq (X + Y))
      ≤ Real.sqrt ((frobNorm X + frobNorm Y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = frobNorm X + frobNorm Y :=
        Real.sqrt_sq (add_nonneg (frobNorm_nonneg X) (frobNorm_nonneg Y))

private lemma abs_frobNorm_sub_le {m k : ℕ} (X Y : Matrix (Fin m) (Fin k) ℂ) :
    |frobNorm X - frobNorm Y| ≤ frobNorm (X - Y) := by
  have h1 : frobNorm X ≤ frobNorm (X - Y) + frobNorm Y := by
    simpa [sub_add_cancel] using frobNorm_add_le (X - Y) Y
  have h2 : frobNorm Y ≤ frobNorm (X - Y) + frobNorm X := by
    have h := frobNorm_add_le (Y - X) X
    rw [sub_add_cancel, show Y - X = -(X - Y) by abel, frobNorm_neg] at h
    exact h
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma opBound_conjTranspose {m k : ℕ} {A : Matrix (Fin m) (Fin k) ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ y : Fin k → ℂ, vecNorm (A *ᵥ y) ≤ C * vecNorm y) :
    ∀ x : Fin m → ℂ, vecNorm (Aᴴ *ᵥ x) ≤ C * vecNorm x := by
  intro x
  let y := Aᴴ *ᵥ x
  have hsq : vecNorm y ^ 2 ≤ C * vecNorm x * vecNorm y := by
    calc vecNorm y ^ 2
        = vecNormSq y := vecNorm_sq y
      _ = Complex.re (dotProduct (star y) (Aᴴ *ᵥ x)) := vecNormSq_eq_re_dotProduct y
      _ = Complex.re (dotProduct (star (A *ᵥ y)) x) := by
            rw [dotProduct_star_mulVec_eq A y x]
      _ ≤ ‖dotProduct (star (A *ᵥ y)) x‖ :=
            le_trans (le_abs_self _) (abs_re_le_norm_complex _)
      _ ≤ vecNorm (A *ᵥ y) * vecNorm x := norm_dotProduct_star_le (A *ᵥ y) x
      _ ≤ (C * vecNorm y) * vecNorm x :=
            mul_le_mul_of_nonneg_right (hA y) (vecNorm_nonneg x)
      _ = C * vecNorm x * vecNorm y := by ring
  rcases eq_or_lt_of_le (vecNorm_nonneg y) with hy0 | hypos
  · rw [← hy0]
    exact mul_nonneg hC (vecNorm_nonneg x)
  · nlinarith

private lemma opBound_transpose {m k : ℕ} {A : Matrix (Fin m) (Fin k) ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ y : Fin k → ℂ, vecNorm (A *ᵥ y) ≤ C * vecNorm y) :
    ∀ x : Fin m → ℂ, vecNorm (Aᵀ *ᵥ x) ≤ C * vecNorm x := by
  have hAH := opBound_conjTranspose hC hA
  intro x
  have hstar : Aᵀ *ᵥ x = star (Aᴴ *ᵥ star x) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul', star_star]
  rw [hstar, vecNorm_star]
  simpa [vecNorm_star] using hAH (star x)

private lemma frobNorm_mul_le_of_opBound {m k p : ℕ}
    {A : Matrix (Fin m) (Fin k) ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ x : Fin k → ℂ, vecNorm (A *ᵥ x) ≤ C * vecNorm x)
    (B : Matrix (Fin k) (Fin p) ℂ) :
    frobNorm (A * B) ≤ C * frobNorm B := by
  have hsq : frobSq (A * B) ≤ (C * frobNorm B) ^ 2 := by
    have hcol : frobSq (A * B) = ∑ j : Fin p, vecNormSq (A *ᵥ fun r => B r j) := by
      rw [frobSq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [vecNormSq, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hBcol : frobSq B = ∑ j : Fin p, vecNormSq (fun r => B r j) := by
      rw [frobSq, Finset.sum_comm]
      rfl
    rw [hcol]
    calc ∑ j : Fin p, vecNormSq (A *ᵥ fun r => B r j)
        ≤ ∑ j : Fin p, C ^ 2 * vecNormSq (fun r => B r j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj := hA (fun r => B r j)
          have h1 : vecNorm (A *ᵥ fun r => B r j) ^ 2 ≤ (C * vecNorm (fun r => B r j)) ^ 2 := by
            nlinarith [vecNorm_nonneg (A *ᵥ fun r => B r j), vecNorm_nonneg (fun r => B r j)]
          rw [vecNorm_sq, mul_pow, vecNorm_sq] at h1
          exact h1
      _ = C ^ 2 * frobSq B := by rw [← Finset.mul_sum, hBcol]
      _ = (C * frobNorm B) ^ 2 := by rw [mul_pow, frobNorm_sq]
  rw [frobNorm]
  calc Real.sqrt (frobSq (A * B))
      ≤ Real.sqrt ((C * frobNorm B) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = C * frobNorm B := Real.sqrt_sq (mul_nonneg hC (frobNorm_nonneg B))

private lemma frobNorm_mul_le_of_opBound_right {m k p : ℕ}
    {B : Matrix (Fin k) (Fin p) ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hB : ∀ x : Fin p → ℂ, vecNorm (B *ᵥ x) ≤ C * vecNorm x)
    (A : Matrix (Fin m) (Fin k) ℂ) :
    frobNorm (A * B) ≤ frobNorm A * C := by
  have hBH := opBound_conjTranspose hC hB
  calc frobNorm (A * B)
      = frobNorm ((A * B)ᴴ) := (frobNorm_conjTranspose _).symm
    _ = frobNorm (Bᴴ * Aᴴ) := by rw [Matrix.conjTranspose_mul]
    _ ≤ C * frobNorm Aᴴ := frobNorm_mul_le_of_opBound hC hBH Aᴴ
    _ = frobNorm A * C := by rw [frobNorm_conjTranspose, mul_comm]

private lemma frobNorm_mul_le_frobNorm {m k p : ℕ}
    (A : Matrix (Fin m) (Fin k) ℂ) (B : Matrix (Fin k) (Fin p) ℂ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  refine frobNorm_mul_le_of_opBound (frobNorm_nonneg A) (fun x => ?_) B
  have hsq : vecNormSq (A *ᵥ x) ≤ (frobNorm A * vecNorm x) ^ 2 := by
    calc vecNormSq (A *ᵥ x)
        = ∑ i : Fin m, ‖dotProduct (A i) x‖ ^ 2 := rfl
      _ ≤ ∑ i : Fin m, (vecNorm (A i) * vecNorm x) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi := norm_dotProduct_le (A i) x
          nlinarith [norm_nonneg (dotProduct (A i) x), vecNorm_nonneg (A i), vecNorm_nonneg x]
      _ = (∑ i : Fin m, vecNormSq (A i)) * vecNormSq x := by
          simp_rw [mul_pow, vecNorm_sq, ← Finset.sum_mul]
      _ = (frobNorm A * vecNorm x) ^ 2 := by
          rw [mul_pow, frobNorm_sq, vecNorm_sq]; rfl
  rw [vecNorm]
  calc Real.sqrt (vecNormSq (A *ᵥ x))
      ≤ Real.sqrt ((frobNorm A * vecNorm x) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = frobNorm A * vecNorm x :=
        Real.sqrt_sq (mul_nonneg (frobNorm_nonneg A) (vecNorm_nonneg x))

private lemma frobSq_sandwich {m k : ℕ}
    {VA SA : Matrix (Fin m) (Fin m) ℂ} {VB SB : Matrix (Fin k) (Fin k) ℂ}
    (hSA_herm : SAᴴ = SA) (hSA_sq : SA * SA = VA)
    (hSB_herm : SBᴴ = SB) (hSB_sq : SB * SB = VB)
    (X : Matrix (Fin m) (Fin k) ℂ) :
    frobSq (SA * X * SB) = Complex.re (Matrix.trace (VA * X * VB * Xᴴ)) := by
  rw [frobSq_eq_re_trace]
  congr 1
  have h1 : (SA * X * SB) * (SA * X * SB)ᴴ = (SA * (X * VB * Xᴴ)) * SA := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSA_herm, hSB_herm]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc SB SB, hSB_sq]
  rw [h1, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc SA SA, hSA_sq]

/-! ### Positive-Definite Matrix Square Root & Inverse Square Root -/

private lemma posDef_spectral {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (hV : V.PosDef) :
    V = (hV.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ hV.isHermitian.eigenvalues) *
        (hV.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  have h := hV.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
  exact h

private lemma posDef_eigenvalues_pos {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V.PosDef) (i : Fin n) : 0 < hV.isHermitian.eigenvalues i := by
  let u := hV.isHermitian.eigenvectorUnitary
  let U : Matrix (Fin n) (Fin n) ℂ := u
  have hU1 : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using u.2.1
  have hspec : V = U * Matrix.diagonal (RCLike.ofReal ∘ hV.isHermitian.eigenvalues) * Uᴴ :=
    posDef_spectral hV
  let ei : Fin n → ℂ := fun k => if k = i then 1 else 0
  let x : Fin n → ℂ := U *ᵥ ei
  have hx : x ≠ 0 := by
    intro hx0
    have h1 : ei = 0 := by
      calc ei = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ ei := (Matrix.one_mulVec ei).symm
        _ = (Uᴴ * U) *ᵥ ei := by rw [hU1]
        _ = Uᴴ *ᵥ (U *ᵥ ei) := (Matrix.mulVec_mulVec ei Uᴴ U).symm
        _ = Uᴴ *ᵥ 0 := by rw [show U *ᵥ ei = 0 from hx0]
        _ = 0 := Matrix.mulVec_zero Uᴴ
    have h2 := congr_fun h1 i
    simp [ei] at h2
  have hquad : dotProduct (star x) (V *ᵥ x) = (hV.isHermitian.eigenvalues i : ℂ) := by
    have hUVU : Uᴴ * V * U = Matrix.diagonal (RCLike.ofReal ∘ hV.isHermitian.eigenvalues) := by
      calc Uᴴ * V * U
          = Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ hV.isHermitian.eigenvalues) * Uᴴ) * U :=
              congr_arg (fun M => Uᴴ * M * U) hspec
        _ = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ hV.isHermitian.eigenvalues) * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (RCLike.ofReal ∘ hV.isHermitian.eigenvalues) := by
              rw [hU1, Matrix.one_mul, Matrix.mul_one]
    calc dotProduct (star x) (V *ᵥ x)
        = dotProduct (star ei) ((Uᴴ * V * U) *ᵥ ei) := star_mulVec_dotProduct_mulVec U V ei
      _ = dotProduct (star ei)
            (Matrix.diagonal (RCLike.ofReal ∘ hV.isHermitian.eigenvalues) *ᵥ ei) := by
            rw [hUVU]
      _ = (hV.isHermitian.eigenvalues i : ℂ) := by
            simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
            rw [Finset.sum_eq_single i]
            · change star (ei i) * (RCLike.ofReal (hV.isHermitian.eigenvalues i) * ei i) =
                (hV.isHermitian.eigenvalues i : ℂ)
              have hei : ei i = 1 := by simp [ei]
              rw [hei, star_one, one_mul, mul_one]
              rfl
            · intro k _ hki
              simp [ei, hki]
            · intro hi
              exact absurd (Finset.mem_univ i) hi
  have hre := posDef_re_pos hV hx
  rw [hquad, Complex.ofReal_re] at hre
  exact hre

private noncomputable def posDefSqrt {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V.PosDef) : Matrix (Fin n) (Fin n) ℂ :=
  (hV.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
    Matrix.diagonal (fun i => ((Real.sqrt (hV.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
    (hV.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ

private noncomputable def posDefInvSqrt {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V.PosDef) : Matrix (Fin n) (Fin n) ℂ :=
  (hV.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
    Matrix.diagonal (fun i => (((Real.sqrt (hV.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
    (hV.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ

private lemma diagonal_ofReal_conjTranspose {n : ℕ} (d : Fin n → ℝ) :
    (Matrix.diagonal (fun i => (d i : ℂ)))ᴴ = Matrix.diagonal (fun i => (d i : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.conjTranspose_apply]
  · have h' : j ≠ i := Ne.symm h
    simp [Matrix.conjTranspose_apply, h, h']

private lemma posDefSqrt_conjTranspose {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V.PosDef) : (posDefSqrt hV)ᴴ = posDefSqrt hV := by
  simp only [posDefSqrt, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    diagonal_ofReal_conjTranspose, Matrix.mul_assoc]

private lemma posDefInvSqrt_conjTranspose {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V.PosDef) : (posDefInvSqrt hV)ᴴ = posDefInvSqrt hV := by
  simp only [posDefInvSqrt, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    diagonal_ofReal_conjTranspose, Matrix.mul_assoc]

private lemma posDefSqrt_mul_self {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V.PosDef) : posDefSqrt hV * posDefSqrt hV = V := by
  let u := hV.isHermitian.eigenvectorUnitary
  let U : Matrix (Fin n) (Fin n) ℂ := u
  have hU1 : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using u.2.1
  let D := Matrix.diagonal (fun i => ((Real.sqrt (hV.isHermitian.eigenvalues i) : ℝ) : ℂ))
  calc posDefSqrt hV * posDefSqrt hV
      = (U * D * Uᴴ) * (U * D * Uᴴ) := rfl
    _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (D * D) * Uᴴ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (RCLike.ofReal ∘ hV.isHermitian.eigenvalues) * Uᴴ := by
        congr 2
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        change ((Real.sqrt (hV.isHermitian.eigenvalues i) : ℂ) *
          (Real.sqrt (hV.isHermitian.eigenvalues i) : ℂ)) =
          (hV.isHermitian.eigenvalues i : ℂ)
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (posDef_eigenvalues_pos hV i))]
    _ = V := (posDef_spectral hV).symm

private lemma posDefSqrt_mul_invSqrt {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V.PosDef) : posDefSqrt hV * posDefInvSqrt hV = 1 := by
  let u := hV.isHermitian.eigenvectorUnitary
  let U : Matrix (Fin n) (Fin n) ℂ := u
  have hU1 : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using u.2.1
  have hU2 : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using u.2.2
  let D := Matrix.diagonal (fun i => ((Real.sqrt (hV.isHermitian.eigenvalues i) : ℝ) : ℂ))
  let Dinv := Matrix.diagonal (fun i => (((Real.sqrt (hV.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ))
  have hDD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      have hs : Real.sqrt (hV.isHermitian.eigenvalues i) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (posDef_eigenvalues_pos hV i))
      simp only [Matrix.diagonal_apply, Matrix.one_apply, ↓reduceIte, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hs, Complex.ofReal_one]
    · simp [h]
  calc posDefSqrt hV * posDefInvSqrt hV
      = (U * D * Uᴴ) * (U * Dinv * Uᴴ) := rfl
    _ = U * D * (Uᴴ * U) * Dinv * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (D * Dinv) * Uᴴ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hDD, Matrix.mul_one, hU2]

private lemma posDefInvSqrt_mul_sqrt {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V.PosDef) : posDefInvSqrt hV * posDefSqrt hV = 1 := by
  have h := congr_arg Matrix.conjTranspose (posDefSqrt_mul_invSqrt hV)
  simpa [Matrix.conjTranspose_mul, posDefSqrt_conjTranspose, posDefInvSqrt_conjTranspose] using h

private lemma cancel_left_inv {m k : ℕ} {P Q : Matrix (Fin m) (Fin m) ℂ} (hPQ : P * Q = 1)
    (X : Matrix (Fin m) (Fin k) ℂ) : P * (Q * X) = X := by
  rw [← Matrix.mul_assoc, hPQ, Matrix.one_mul]

/-! ## Theorem 3(3) & Remark 1: 3-Body Persistent-Current Bound & Loewner Sandwich -/

/-- Exact Green's-operator resolvent identity `G - Gᵀ = G (χ - χᵀ) Gᵀ` (without inverting `G₀`)
for any symmetric background `G₀ = G₀ᵀ`. -/
theorem theorem3_resolvent_identity {n : ℕ}
    (G₀ χ G : Matrix (Fin n) (Fin n) ℂ)
    (hG₀ : G₀ᵀ = G₀)
    (hL : (1 - G₀ * χ) * G = G₀)
    (hR : Gᵀ * (1 - χᵀ * G₀) = G₀) :
    G - Gᵀ = G * (χ - χᵀ) * Gᵀ := by
  let B : Matrix (Fin n) (Fin n) ℂ := 1 - χᵀ * G₀
  have hker : ∀ v : Fin n → ℂ, B *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hG₀v : G₀ *ᵥ v = 0 := by
      calc G₀ *ᵥ v = (Gᵀ * B) *ᵥ v := by rw [hR]
        _ = Gᵀ *ᵥ (B *ᵥ v) := (Matrix.mulVec_mulVec v Gᵀ B).symm
        _ = Gᵀ *ᵥ 0 := by rw [hv]
        _ = 0 := Matrix.mulVec_zero Gᵀ
    have hBadd : B + χᵀ * G₀ = 1 := sub_add_cancel 1 (χᵀ * G₀)
    calc v = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (B + χᵀ * G₀) *ᵥ v := by rw [hBadd]
      _ = B *ᵥ v + (χᵀ * G₀) *ᵥ v := Matrix.add_mulVec B (χᵀ * G₀) v
      _ = 0 + χᵀ *ᵥ (G₀ *ᵥ v) := by rw [hv, ← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hG₀v, Matrix.mulVec_zero, add_zero]
  have hf_inj : Function.Injective (Matrix.mulVecLin B) := by
    intro v₁ v₂ h
    have hsub : B *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr h
    exact sub_eq_zero.mp (hker (v₁ - v₂) hsub)
  have hf_surj : Function.Surjective (Matrix.mulVecLin B) :=
    LinearMap.injective_iff_surjective.mp hf_inj
  choose c hc using fun j : Fin n => hf_surj (fun k => if k = j then (1 : ℂ) else 0)
  let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun i j => c j i)
  have hBC : B * C = 1 := by
    ext i j
    have h := congr_fun (hc j) i
    simpa [C, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.one_apply] using h
  have hCT_A : Cᵀ * (1 - G₀ * χ) = 1 := by
    have hBT : Bᵀ = 1 - G₀ * χ := by
      simp [B, Matrix.transpose_sub, Matrix.transpose_mul, hG₀]
    have hT := congr_arg Matrix.transpose hBC
    simpa [Matrix.transpose_mul, hBT] using hT
  have hGT_eq : Gᵀ = G₀ * C := by
    calc Gᵀ = Gᵀ * 1 := (Matrix.mul_one _).symm
      _ = Gᵀ * (B * C) := by rw [hBC]
      _ = (Gᵀ * B) * C := (Matrix.mul_assoc _ _ _).symm
      _ = G₀ * C := by rw [hR]
  have hG_eq : G = Cᵀ * G₀ := by
    calc G = 1 * G := (Matrix.one_mul _).symm
      _ = (Cᵀ * (1 - G₀ * χ)) * G := by rw [hCT_A]
      _ = Cᵀ * ((1 - G₀ * χ) * G) := Matrix.mul_assoc _ _ _
      _ = Cᵀ * G₀ := by rw [hL]
  have h1 : (1 - G₀ * χᵀ) * Gᵀ = G₀ := by
    calc (1 - G₀ * χᵀ) * Gᵀ
        = (1 - G₀ * χᵀ) * (G₀ * C) := by rw [hGT_eq]
      _ = ((1 - G₀ * χᵀ) * G₀) * C := (Matrix.mul_assoc _ _ _).symm
      _ = (G₀ * B) * C := by
            simp only [B, sub_mul, mul_sub, one_mul, mul_one, Matrix.mul_assoc]
      _ = G₀ * (B * C) := Matrix.mul_assoc _ _ _
      _ = G₀ := by rw [hBC, Matrix.mul_one]
  have h2 : G * (1 - χ * G₀) = G₀ := by
    calc G * (1 - χ * G₀)
        = (Cᵀ * G₀) * (1 - χ * G₀) := by rw [hG_eq]
      _ = Cᵀ * (G₀ * (1 - χ * G₀)) := Matrix.mul_assoc _ _ _
      _ = Cᵀ * ((1 - G₀ * χ) * G₀) := by
            simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.mul_assoc]
      _ = (Cᵀ * (1 - G₀ * χ)) * G₀ := (Matrix.mul_assoc _ _ _).symm
      _ = G₀ := by rw [hCT_A, Matrix.one_mul]
  have hGT_add : G₀ * (1 + χᵀ * Gᵀ) = Gᵀ := by
    have h1' : Gᵀ - (G₀ * χᵀ) * Gᵀ = G₀ := by
      simpa [sub_mul, one_mul] using h1
    calc G₀ * (1 + χᵀ * Gᵀ)
        = G₀ + (G₀ * χᵀ) * Gᵀ := by rw [mul_add, mul_one, Matrix.mul_assoc]
      _ = (Gᵀ - (G₀ * χᵀ) * Gᵀ) + (G₀ * χᵀ) * Gᵀ := by rw [h1']
      _ = Gᵀ := sub_add_cancel _ _
  have hG_add : (1 + G * χ) * G₀ = G := by
    have h2' : G - G * (χ * G₀) = G₀ := by
      simpa [mul_sub, mul_one] using h2
    calc (1 + G * χ) * G₀
        = G₀ + G * (χ * G₀) := by rw [add_mul, one_mul, Matrix.mul_assoc]
      _ = (G - G * (χ * G₀)) + G * (χ * G₀) := by rw [h2']
      _ = G := sub_add_cancel _ _
  have hEq : G + G * (χᵀ * Gᵀ) = G * (χ * Gᵀ) + Gᵀ := by
    calc G + G * (χᵀ * Gᵀ)
        = G * (1 + χᵀ * Gᵀ) := by rw [mul_add, mul_one]
      _ = ((1 + G * χ) * G₀) * (1 + χᵀ * Gᵀ) := by rw [hG_add]
      _ = (1 + G * χ) * (G₀ * (1 + χᵀ * Gᵀ)) := Matrix.mul_assoc _ _ _
      _ = (1 + G * χ) * Gᵀ := by rw [hGT_add]
      _ = Gᵀ + G * (χ * Gᵀ) := by rw [add_mul, one_mul, Matrix.mul_assoc]
      _ = G * (χ * Gᵀ) + Gᵀ := add_comm _ _
  have hsub : G - Gᵀ = G * (χ * Gᵀ) - G * (χᵀ * Gᵀ) :=
    sub_eq_sub_iff_add_eq_add.mpr hEq
  rw [hsub, ← mul_sub, ← sub_mul, ← Matrix.mul_assoc]

/-- Remark 2 (`rem:loewner`): Universal Loewner sandwich
`λ(Γ)⁻² (u† Vᵀ u) ≤ u† V u ≤ λ(Γ)² (u† Vᵀ u)` for any strictly passive susceptibility `χ`
with pointwise nonreciprocity bound `Γ ≥ 0`, where `λ(Γ) = √(1 + Γ²) + Γ`. -/
theorem remark2_loewner_sandwich {n : ℕ}
    (χ : Matrix (Fin n) (Fin n) ℂ) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hV : (imH χ).PosSemidef)
    (hNR : ∀ u v : Fin n → ℂ,
      ‖dotProduct u ((χ - χᵀ).mulVec v)‖ ≤
        2 * Γ * Real.sqrt (dissipQuad χ u) * Real.sqrt (dissipQuad χ v)) :
    ∀ u : Fin n → ℂ,
      let qV := dissipQuad χ u
      let qVT := dissipQuad χᵀ u
      (loewnerLambda Γ)⁻¹ ^ 2 * qVT ≤ qV ∧ qV ≤ (loewnerLambda Γ) ^ 2 * qVT := by
  intro u qV qVT
  have hqV : 0 ≤ qV := posSemidef_re_nonneg hV u
  have hqVT : 0 ≤ qVT := by
    have h : 0 ≤ dissipQuad χ (star u) := posSemidef_re_nonneg hV (star u)
    rw [dissipQuad_star] at h
    exact h
  have hdiff : qV - qVT = Complex.im (dotProduct (star u) ((χ - χᵀ).mulVec u)) := by
    have h1 : qV - qVT = Complex.re (dotProduct (star u) ((imH (χ - χᵀ)).mulVec u)) := by
      have hvec : (imH (χ - χᵀ)).mulVec u = (imH χ).mulVec u - (imH χᵀ).mulVec u := by
        ext i
        simp only [imH_sub, Matrix.mulVec, dotProduct, Matrix.sub_apply, Pi.sub_apply,
          sub_mul, Finset.sum_sub_distrib]
      rw [hvec, dotProduct_sub, Complex.sub_re]
      rfl
    rw [h1, re_dotProduct_imH]
  have habs : |qV - qVT| ≤ 2 * Γ * Real.sqrt qVT * Real.sqrt qV := by
    calc |qV - qVT|
        = |Complex.im (dotProduct (star u) ((χ - χᵀ).mulVec u))| := by rw [hdiff]
      _ ≤ ‖dotProduct (star u) ((χ - χᵀ).mulVec u)‖ := abs_im_le_norm_complex _
      _ ≤ 2 * Γ * Real.sqrt (dissipQuad χ (star u)) * Real.sqrt (dissipQuad χ u) :=
            hNR (star u) u
      _ = 2 * Γ * Real.sqrt qVT * Real.sqrt qV := by rw [dissipQuad_star]
  set x := Real.sqrt qV
  set y := Real.sqrt qVT
  set s := Real.sqrt (1 + Γ ^ 2)
  set lam := loewnerLambda Γ
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = qV := Real.sq_sqrt hqV
  have hy2 : y ^ 2 = qVT := Real.sq_sqrt hqVT
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 + Γ ^ 2 := Real.sq_sqrt (by positivity)
  have hlam_eq : lam = s + Γ := rfl
  have hs_gt : Γ < s := by nlinarith
  have hlam_pos : 0 < lam := by nlinarith
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  have hbounds := abs_le.mp habs
  have hupper_x : x ≤ lam * y := by
    by_contra hlt
    push Not at hlt
    have hprod : (x - lam * y) * (x + (s - Γ) * y) = x ^ 2 - 2 * Γ * x * y - y ^ 2 := by
      rw [hlam_eq]
      nlinarith [hs2]
    have hpos1 : 0 < x - lam * y := by linarith
    have hpos2 : 0 < x + (s - Γ) * y := by nlinarith
    have hpos3 : 0 < (x - lam * y) * (x + (s - Γ) * y) := mul_pos hpos1 hpos2
    linarith [hbounds.2, hx2, hy2, hprod, hpos3]
  have hupper_y : y ≤ lam * x := by
    by_contra hlt
    push Not at hlt
    have hprod : (y - lam * x) * (y + (s - Γ) * x) = y ^ 2 - 2 * Γ * x * y - x ^ 2 := by
      rw [hlam_eq]
      nlinarith [hs2]
    have hpos1 : 0 < y - lam * x := by linarith
    have hpos2 : 0 < y + (s - Γ) * x := by nlinarith
    have hpos3 : 0 < (y - lam * x) * (y + (s - Γ) * x) := mul_pos hpos1 hpos2
    linarith [hbounds.1, hx2, hy2, hprod, hpos3]
  have hqV_le : qV ≤ lam ^ 2 * qVT := by
    have hsq : x ^ 2 ≤ (lam * y) ^ 2 := by nlinarith
    rw [hx2, mul_pow, hy2] at hsq
    exact hsq
  have hqVT_le : qVT ≤ lam ^ 2 * qV := by
    have hsq : y ^ 2 ≤ (lam * x) ^ 2 := by nlinarith
    rw [hy2, mul_pow, hx2] at hsq
    exact hsq
  refine ⟨?_, hqV_le⟩
  calc lam⁻¹ ^ 2 * qVT
      ≤ lam⁻¹ ^ 2 * (lam ^ 2 * qV) := mul_le_mul_of_nonneg_left hqVT_le (sq_nonneg _)
    _ = (lam⁻¹ * lam) ^ 2 * qV := by ring
    _ = qV := by rw [inv_mul_cancel₀ hlam_ne, one_pow, one_mul]

/-! ### Private Operator-Norm Bounds for Theorem 3(3) -/

private lemma opBound_passive_contraction {n : ℕ}
    (V G : Matrix (Fin n) (Fin n) ℂ) (hV : V.PosDef)
    (hPass : (imH G - G * V * Gᴴ).PosSemidef) :
    ∀ x : Fin n → ℂ, vecNorm ((posDefSqrt hV * G * posDefSqrt hV) *ᵥ x) ≤ 1 * vecNorm x := by
  let S := posDefSqrt hV
  have hS_herm : Sᴴ = S := posDefSqrt_conjTranspose hV
  have hS_sq : S * S = V := posDefSqrt_mul_self hV
  let M := S * G * S
  have hMH_bound : ∀ x : Fin n → ℂ, vecNorm (Mᴴ *ᵥ x) ≤ 1 * vecNorm x := by
    intro x
    have hM_imH : S * imH G * S = imH M := by
      have hMH : Mᴴ = S * Gᴴ * S := by
        simp only [M, Matrix.conjTranspose_mul, hS_herm, Matrix.mul_assoc]
      ext i j
      simp only [imH, hMH, M, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    have hM_quad : S * (G * V * Gᴴ) * S = M * Mᴴ := by
      have hMH : Mᴴ = S * Gᴴ * S := by
        simp only [M, Matrix.conjTranspose_mul, hS_herm, Matrix.mul_assoc]
      rw [hMH, ← hS_sq]
      simp only [M, Matrix.mul_assoc]
    have hcong : Sᴴ * (imH G - G * V * Gᴴ) * S = imH M - M * Mᴴ := by
      rw [hS_herm, Matrix.mul_sub, Matrix.sub_mul, hM_imH, hM_quad]
    have hnonneg : 0 ≤ Complex.re (dotProduct (star x) ((imH M - M * Mᴴ) *ᵥ x)) := by
      have h := posSemidef_re_nonneg hPass (S *ᵥ x)
      rw [star_mulVec_dotProduct_mulVec, hcong] at h
      exact h
    have hsplit : Complex.re (dotProduct (star x) ((imH M - M * Mᴴ) *ᵥ x)) =
        Complex.im (dotProduct (star x) (M *ᵥ x)) - vecNormSq (Mᴴ *ᵥ x) := by
      have hsub : (imH M - M * Mᴴ) *ᵥ x = (imH M) *ᵥ x - (M * Mᴴ) *ᵥ x := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Pi.sub_apply, sub_mul,
          Finset.sum_sub_distrib]
      rw [hsub, dotProduct_sub, Complex.sub_re, re_dotProduct_imH]
      congr 1
      rw [vecNormSq_eq_re_dotProduct, dotProduct_star_mulVec_eq, Matrix.conjTranspose_conjTranspose,
        Matrix.mulVec_mulVec]
    have him_le : Complex.im (dotProduct (star x) (M *ᵥ x)) ≤ vecNorm (Mᴴ *ᵥ x) * vecNorm x := by
      have hdot : dotProduct (star x) (M *ᵥ x) = dotProduct (star (Mᴴ *ᵥ x)) x := by
        rw [dotProduct_star_mulVec_eq, Matrix.conjTranspose_conjTranspose]
      rw [hdot]
      exact le_trans (le_trans (le_abs_self _) (abs_im_le_norm_complex _))
        (norm_dotProduct_star_le (Mᴴ *ᵥ x) x)
    have hsq : vecNorm (Mᴴ *ᵥ x) ^ 2 ≤ vecNorm (Mᴴ *ᵥ x) * vecNorm x := by
      rw [vecNorm_sq]
      linarith
    rcases eq_or_lt_of_le (vecNorm_nonneg (Mᴴ *ᵥ x)) with h0 | hpos
    · rw [← h0, one_mul]
      exact vecNorm_nonneg x
    · nlinarith
  have hM_bound := opBound_conjTranspose zero_le_one hMH_bound
  intro x
  simpa [Matrix.conjTranspose_conjTranspose] using hM_bound x

private lemma opBound_nonrec_left {n : ℕ}
    (χ V : Matrix (Fin n) (Fin n) ℂ) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hV : V.PosDef) (hV_eq : V = imH χ)
    (hNR : ∀ u v : Fin n → ℂ,
      ‖dotProduct u ((χ - χᵀ).mulVec v)‖ ≤
        2 * Γ * Real.sqrt (dissipQuad χ u) * Real.sqrt (dissipQuad χ v)) :
    ∀ x : Fin n → ℂ,
      vecNorm ((posDefInvSqrt hV * (χ - χᵀ) * (posDefInvSqrt hV)ᵀ) *ᵥ x) ≤
        (2 * Γ) * vecNorm x := by
  let Sinv := posDefInvSqrt hV
  let N := χ - χᵀ
  have hSinv_herm : Sinvᴴ = Sinv := posDefInvSqrt_conjTranspose hV
  have hSinvT_herm : (Sinvᵀ)ᴴ = Sinvᵀ := by
    ext i j
    have h := congr_fun (congr_fun hSinv_herm j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
  have hSinv_V_Sinv : Sinv * V * Sinv = 1 := by
    have hS_sq := posDefSqrt_mul_self hV
    have h1 := posDefInvSqrt_mul_sqrt hV
    have h2 := posDefSqrt_mul_invSqrt hV
    calc Sinv * V * Sinv
        = Sinv * (posDefSqrt hV * posDefSqrt hV) * Sinv := by rw [hS_sq]
      _ = (Sinv * posDefSqrt hV) * (posDefSqrt hV * Sinv) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, h2, Matrix.mul_one]
  have hSinvT_VT_SinvT : Sinvᵀ * Vᵀ * Sinvᵀ = 1 := by
    have h := congr_arg Matrix.transpose hSinv_V_Sinv
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using h
  rcases eq_or_lt_of_le hΓ with hΓ0 | hΓpos
  · subst hΓ0
    have hN0 : N = 0 := by
      ext i j
      let ei : Fin n → ℂ := fun k => if k = i then 1 else 0
      let ej : Fin n → ℂ := fun k => if k = j then 1 else 0
      have h0 : ‖dotProduct ei (N *ᵥ ej)‖ ≤ 0 := by
        simpa [N] using hNR ei ej
      have h1 : dotProduct ei (N *ᵥ ej) = 0 := norm_le_zero_iff.mp h0
      have h2 : dotProduct ei (N *ᵥ ej) = N i j := by
        simp only [dotProduct, Matrix.mulVec]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp [ei, ej]
          · intro k _ hkj; simp [ej, hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro k _ hki; simp [ei, hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [← h2, h1]
      rfl
    intro x
    simp [N, hN0, vecNorm, vecNormSq]
  · have hVherm : Vᴴ = V := hV.isHermitian
    have hVTherm : (Vᵀ)ᴴ = Vᵀ := by
      ext i j
      have h := congr_fun (congr_fun hVherm j) i
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
    have hNH_eq : Nᴴ = N - (2 * Complex.I) • (V - Vᵀ) := by
      ext i j
      have hVij : V i j = (1 / (2 * Complex.I)) * (χ i j - star (χ j i)) := by
        have h := congr_fun (congr_fun hV_eq i) j
        simpa [imH, Matrix.conjTranspose_apply] using h
      have hVji : V j i = (1 / (2 * Complex.I)) * (χ j i - star (χ i j)) := by
        have h := congr_fun (congr_fun hV_eq j) i
        simpa [imH, Matrix.conjTranspose_apply] using h
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := by
        intro h
        have hi := congr_arg Complex.im h
        simp at hi
      simp only [N, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.transpose_apply,
        Matrix.smul_apply, smul_eq_mul, star_sub, hVij, hVji]
      field_simp [h2I]
      ring
    have hquad_pos : ∀ x y : Fin n → ℂ,
        0 ≤ 4 * Γ ^ 2 * Complex.re (dotProduct (star x) (V *ᵥ x)) +
          2 * Complex.re (dotProduct (star x) (N *ᵥ y)) +
          Complex.re (dotProduct (star y) (Vᵀ *ᵥ y)) := by
      intro x y
      let a : ℂ := ((2 * Γ ^ 2 : ℝ) : ℂ)
      let b : ℂ := Complex.I
      let c : ℂ := ((4 * Γ ^ 2 : ℝ) : ℂ) * Complex.I
      let d : ℂ := ((2 * Γ ^ 2 : ℝ) : ℂ)
      let u : Fin n → ℂ := a • x + b • y
      let v : Fin n → ℂ := c • x + d • y
      have hQ1_nonneg : 0 ≤ 4 * Γ ^ 2 * Complex.re (dotProduct (star u) (V *ᵥ u)) +
          2 * Complex.re (dotProduct (star u) (Nᴴ *ᵥ v)) +
          Complex.re (dotProduct (star v) (Vᵀ *ᵥ v)) := by
        have hdu : dissipQuad χ u = Complex.re (dotProduct (star u) (V *ᵥ u)) := by
          simp [dissipQuad, hV_eq]
        have hdv : dissipQuad χ (star v) = Complex.re (dotProduct (star v) (Vᵀ *ᵥ v)) := by
          rw [dissipQuad_star]
          simp [dissipQuad, imH_transpose, hV_eq]
        have hu_nn : 0 ≤ dissipQuad χ u := by
          rw [hdu]; exact posSemidef_re_nonneg hV.posSemidef u
        have hv_nn : 0 ≤ dissipQuad χ (star v) := by
          have h := posSemidef_re_nonneg hV.posSemidef (star v)
          simpa [dissipQuad, hV_eq] using h
        have hcross : -Complex.re (dotProduct (star u) (Nᴴ *ᵥ v)) ≤
            2 * Γ * Real.sqrt (dissipQuad χ (star v)) * Real.sqrt (dissipQuad χ u) := by
          have hre_eq : Complex.re (dotProduct (star u) (Nᴴ *ᵥ v)) =
              Complex.re (dotProduct (star v) (N *ᵥ u)) := by
            rw [dotProduct_star_conjTranspose, Complex.star_def, Complex.conj_re]
          rw [hre_eq]
          calc -Complex.re (dotProduct (star v) (N *ᵥ u))
              ≤ |Complex.re (dotProduct (star v) (N *ᵥ u))| := neg_le_abs _
            _ ≤ ‖dotProduct (star v) (N *ᵥ u)‖ := abs_re_le_norm_complex _
            _ ≤ 2 * Γ * Real.sqrt (dissipQuad χ (star v)) * Real.sqrt (dissipQuad χ u) :=
                  hNR (star v) u
        set p := Real.sqrt (dissipQuad χ u)
        set q := Real.sqrt (dissipQuad χ (star v))
        have hp2 : p ^ 2 = Complex.re (dotProduct (star u) (V *ᵥ u)) := by
          rw [← hdu]; exact Real.sq_sqrt hu_nn
        have hq2 : q ^ 2 = Complex.re (dotProduct (star v) (Vᵀ *ᵥ v)) := by
          rw [← hdv]; exact Real.sq_sqrt hv_nn
        nlinarith [sq_nonneg (2 * Γ * p - q)]
      have h_im_diag : ∀ w : Fin n → ℂ,
          Complex.im (dotProduct (star w) (Nᴴ *ᵥ w)) =
            Complex.re (dotProduct (star w) (Vᵀ *ᵥ w)) -
              Complex.re (dotProduct (star w) (V *ᵥ w)) := by
        intro w
        have h1 : dotProduct (star w) (Nᴴ *ᵥ w) =
            dotProduct (star w) (N *ᵥ w) -
              (2 * Complex.I) * (dotProduct (star w) (V *ᵥ w) - dotProduct (star w) (Vᵀ *ᵥ w)) := by
          have hw : Nᴴ *ᵥ w = N *ᵥ w - (2 * Complex.I) • (V *ᵥ w - Vᵀ *ᵥ w) := by
            ext i
            simp only [hNH_eq, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
              Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
          rw [hw, dotProduct_sub, dotProduct_smul, dotProduct_sub, smul_eq_mul]
        have hconj : dotProduct (star w) (N *ᵥ w) = star (dotProduct (star w) (Nᴴ *ᵥ w)) := by
          simpa [Matrix.conjTranspose_conjTranspose] using
            dotProduct_star_conjTranspose Nᴴ w w
        have hV_im : (dotProduct (star w) (V *ᵥ w)).im = 0 := by
          have hs := dotProduct_star_conjTranspose V w w
          rw [hVherm] at hs
          have him := congr_arg Complex.im hs
          simp only [Complex.star_def, Complex.conj_im] at him
          linarith
        have hVT_im : (dotProduct (star w) (Vᵀ *ᵥ w)).im = 0 := by
          have hs := dotProduct_star_conjTranspose Vᵀ w w
          rw [hVTherm] at hs
          have him := congr_arg Complex.im hs
          simp only [Complex.star_def, Complex.conj_im] at him
          linarith
        rw [hconj] at h1
        have him := congr_arg Complex.im h1
        simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.star_def, Complex.conj_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
          Complex.mul_re, hV_im, hVT_im] at him
        linarith
      have hV_yx : dotProduct (star y) (V *ᵥ x) = star (dotProduct (star x) (V *ᵥ y)) := by
        simpa [hVherm] using dotProduct_star_conjTranspose V y x
      have hVT_yx : dotProduct (star y) (Vᵀ *ᵥ x) = star (dotProduct (star x) (Vᵀ *ᵥ y)) := by
        simpa [hVTherm] using dotProduct_star_conjTranspose Vᵀ y x
      have hNH_yx : dotProduct (star y) (Nᴴ *ᵥ x) = star (dotProduct (star x) (N *ᵥ y)) :=
        dotProduct_star_conjTranspose N y x
      have hNH_xy : dotProduct (star x) (Nᴴ *ᵥ y) =
          dotProduct (star x) (N *ᵥ y) -
            (2 * Complex.I) * (dotProduct (star x) (V *ᵥ y) - dotProduct (star x) (Vᵀ *ᵥ y)) := by
        have hy : Nᴴ *ᵥ y = N *ᵥ y - (2 * Complex.I) • (V *ᵥ y - Vᵀ *ᵥ y) := by
          ext i
          simp only [hNH_eq, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [hy, dotProduct_sub, dotProduct_smul, dotProduct_sub, smul_eq_mul]
      have hQ_ident :
          4 * Γ ^ 2 * Complex.re (dotProduct (star u) (V *ᵥ u)) +
            2 * Complex.re (dotProduct (star u) (Nᴴ *ᵥ v)) +
            Complex.re (dotProduct (star v) (Vᵀ *ᵥ v)) =
          4 * Γ ^ 2 * (Γ ^ 2 + 1) *
            (4 * Γ ^ 2 * Complex.re (dotProduct (star x) (V *ᵥ x)) +
              2 * Complex.re (dotProduct (star x) (N *ᵥ y)) +
              Complex.re (dotProduct (star y) (Vᵀ *ᵥ y))) := by
        have huVu := sesq_add_smul V a b a b x y
        have hvVTv := sesq_add_smul Vᵀ c d c d x y
        have huNHv := sesq_add_smul Nᴴ a b c d x y
        have hVx_im : (dotProduct (star x) (V *ᵥ x)).im = 0 := by
          have hs := dotProduct_star_conjTranspose V x x
          rw [hVherm] at hs
          have him := congr_arg Complex.im hs
          simp only [Complex.star_def, Complex.conj_im] at him
          linarith
        have hVy_im : (dotProduct (star y) (V *ᵥ y)).im = 0 := by
          have hs := dotProduct_star_conjTranspose V y y
          rw [hVherm] at hs
          have him := congr_arg Complex.im hs
          simp only [Complex.star_def, Complex.conj_im] at him
          linarith
        have hVTx_im : (dotProduct (star x) (Vᵀ *ᵥ x)).im = 0 := by
          have hs := dotProduct_star_conjTranspose Vᵀ x x
          rw [hVTherm] at hs
          have him := congr_arg Complex.im hs
          simp only [Complex.star_def, Complex.conj_im] at him
          linarith
        have hVTy_im : (dotProduct (star y) (Vᵀ *ᵥ y)).im = 0 := by
          have hs := dotProduct_star_conjTranspose Vᵀ y y
          rw [hVTherm] at hs
          have him := congr_arg Complex.im hs
          simp only [Complex.star_def, Complex.conj_im] at him
          linarith
        have hNHx_im := h_im_diag x
        have hNHy_im := h_im_diag y
        rw [huVu, hvVTv, huNHv, hV_yx, hVT_yx, hNH_yx, hNH_xy]
        simp only [a, b, c, d, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
          Complex.mul_im, Complex.sub_im, Complex.neg_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, map_mul, Complex.conj_ofReal,
          Complex.conj_I, hVx_im, hVy_im, hVTx_im, hVTy_im, hNHx_im, hNHy_im]
        ring
      rw [hQ_ident] at hQ1_nonneg
      have hfac : 0 < 4 * Γ ^ 2 * (Γ ^ 2 + 1) := by positivity
      nlinarith
    have hbilin : ∀ x y : Fin n → ℂ,
        ‖dotProduct (star x) (N *ᵥ y)‖ ≤
          2 * Γ * Real.sqrt (Complex.re (dotProduct (star x) (V *ᵥ x))) *
            Real.sqrt (Complex.re (dotProduct (star y) (Vᵀ *ᵥ y))) := by
      intro x y
      set z := dotProduct (star x) (N *ᵥ y)
      set a := Complex.re (dotProduct (star x) (V *ᵥ x))
      set b := Complex.re (dotProduct (star y) (Vᵀ *ᵥ y))
      have ha_nn : 0 ≤ a := posSemidef_re_nonneg hV.posSemidef x
      have hb_nn : 0 ≤ b := by
        have h := posSemidef_re_nonneg hV.posSemidef (star y)
        have heq : dotProduct (star (star y)) (V *ᵥ star y) = dotProduct (star y) (Vᵀ *ᵥ y) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [heq] at h
        exact h
      by_cases hz : z = 0
      · rw [hz, norm_zero]
        positivity
      · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have hx0 : x ≠ 0 := by
          intro h
          apply hz
          simp [z, h]
        have ha_pos : 0 < a := posDef_re_pos hV hx0
        set t : ℝ := ‖z‖ / (4 * Γ ^ 2 * a)
        set c : ℂ := -(((t / ‖z‖ : ℝ) : ℂ) * z)
        have hc_sq : star c * c = ((t ^ 2 : ℝ) : ℂ) := by
          have h1 : star c * c = (((t / ‖z‖ : ℝ) : ℂ) * ((t / ‖z‖ : ℝ) : ℂ)) * (star z * z) := by
            simp only [c, star_neg, star_mul', neg_mul, mul_neg, neg_neg, Complex.star_def,
              Complex.conj_ofReal]
            ring
          rw [h1, star_mul_self_eq_norm_sq, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1
          have hnz : ‖z‖ ≠ 0 := ne_of_gt hzn
          field_simp [hnz]
        have hcz : star c * z = -((t * ‖z‖ : ℝ) : ℂ) := by
          have h1 : star c * z = -(((t / ‖z‖ : ℝ) : ℂ) * (star z * z)) := by
            simp only [c, star_neg, star_mul', neg_mul, Complex.star_def, Complex.conj_ofReal]
            ring
          rw [h1, star_mul_self_eq_norm_sq, ← Complex.ofReal_mul]
          congr 2
          have hnz : ‖z‖ ≠ 0 := ne_of_gt hzn
          field_simp [hnz]
        have hineq := hquad_pos (c • x) y
        rw [sesq_smul_left, sesq_smul_right, sesq_smul_left, ← mul_assoc, hc_sq, hcz] at hineq
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
          zero_mul, sub_zero] at hineq
        have h4pos : 0 < 4 * Γ ^ 2 * a := by positivity
        have htn : (4 * Γ ^ 2 * a) * t = ‖z‖ := mul_div_cancel₀ ‖z‖ (ne_of_gt h4pos)
        have hpoly : ‖z‖ ^ 2 ≤ 4 * Γ ^ 2 * a * b := by
          have hmul : 0 ≤ (4 * Γ ^ 2 * a) * (4 * Γ ^ 2 * (t ^ 2 * a) + 2 * -(t * ‖z‖) + b) :=
            mul_nonneg (le_of_lt h4pos) hineq
          have hid : (4 * Γ ^ 2 * a) * (4 * Γ ^ 2 * (t ^ 2 * a) + 2 * -(t * ‖z‖) + b) =
              ((4 * Γ ^ 2 * a) * t) ^ 2 - 2 * ((4 * Γ ^ 2 * a) * t) * ‖z‖ + 4 * Γ ^ 2 * a * b := by
            ring
          rw [hid, htn] at hmul
          linarith
        have hrhs : (2 * Γ * Real.sqrt a * Real.sqrt b) ^ 2 = 4 * Γ ^ 2 * a * b := by
          calc (2 * Γ * Real.sqrt a * Real.sqrt b) ^ 2
              = 4 * Γ ^ 2 * (Real.sqrt a ^ 2) * (Real.sqrt b ^ 2) := by ring
            _ = 4 * Γ ^ 2 * a * b := by rw [Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
        rw [← hrhs] at hpoly
        calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
          _ ≤ Real.sqrt ((2 * Γ * Real.sqrt a * Real.sqrt b) ^ 2) := Real.sqrt_le_sqrt hpoly
          _ = 2 * Γ * Real.sqrt a * Real.sqrt b := Real.sqrt_sq (by positivity)
    intro x
    let K := Sinv * N * Sinvᵀ
    let y := K *ᵥ x
    have hK_bilin : ‖dotProduct (star y) (K *ᵥ x)‖ ≤ 2 * Γ * vecNorm y * vecNorm x := by
      have hdot : dotProduct (star y) (K *ᵥ x) =
          dotProduct (star (Sinv *ᵥ y)) (N *ᵥ (Sinvᵀ *ᵥ x)) := by
        rw [dotProduct_star_mulVec_eq Sinv y (N *ᵥ (Sinvᵀ *ᵥ x)), hSinv_herm]
        simp only [K, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hnorm1 : Complex.re (dotProduct (star (Sinv *ᵥ y)) (V *ᵥ (Sinv *ᵥ y))) = vecNormSq y := by
        rw [star_mulVec_dotProduct_mulVec, hSinv_herm, hSinv_V_Sinv, Matrix.one_mulVec,
          ← vecNormSq_eq_re_dotProduct]
      have hnorm2 : Complex.re (dotProduct (star (Sinvᵀ *ᵥ x)) (Vᵀ *ᵥ (Sinvᵀ *ᵥ x))) = vecNormSq x := by
        rw [star_mulVec_dotProduct_mulVec, hSinvT_herm, hSinvT_VT_SinvT, Matrix.one_mulVec,
          ← vecNormSq_eq_re_dotProduct]
      have hb := hbilin (Sinv *ᵥ y) (Sinvᵀ *ᵥ x)
      rw [hnorm1, hnorm2] at hb
      rw [hdot]
      exact hb
    have hsq : vecNorm y ^ 2 ≤ (2 * Γ) * vecNorm x * vecNorm y := by
      calc vecNorm y ^ 2
          = vecNormSq y := vecNorm_sq y
        _ = Complex.re (dotProduct (star y) (K *ᵥ x)) := vecNormSq_eq_re_dotProduct y
        _ ≤ ‖dotProduct (star y) (K *ᵥ x)‖ :=
              le_trans (le_abs_self _) (abs_re_le_norm_complex _)
        _ ≤ 2 * Γ * vecNorm y * vecNorm x := hK_bilin
        _ = (2 * Γ) * vecNorm x * vecNorm y := by ring
    rcases eq_or_lt_of_le (vecNorm_nonneg y) with hy0 | hypos
    · rw [← hy0]
      exact mul_nonneg (by positivity) (vecNorm_nonneg x)
    · nlinarith

private lemma opBound_loewner_left {n : ℕ}
    (χ V : Matrix (Fin n) (Fin n) ℂ) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hV : V.PosDef) (hV_eq : V = imH χ)
    (hNR : ∀ u v : Fin n → ℂ,
      ‖dotProduct u ((χ - χᵀ).mulVec v)‖ ≤
        2 * Γ * Real.sqrt (dissipQuad χ u) * Real.sqrt (dissipQuad χ v)) :
    ∀ x : Fin n → ℂ,
      vecNorm ((posDefSqrt hV * (posDefInvSqrt hV)ᵀ) *ᵥ x) ≤ loewnerLambda Γ * vecNorm x := by
  let S := posDefSqrt hV
  let Sinv := posDefInvSqrt hV
  have hS_herm : Sᴴ = S := posDefSqrt_conjTranspose hV
  have hS_sq : S * S = V := posDefSqrt_mul_self hV
  have hST_herm : (Sᵀ)ᴴ = Sᵀ := by
    ext i j
    have h := congr_fun (congr_fun hS_herm j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
  have hST_sq : Sᵀ * Sᵀ = Vᵀ := by
    rw [← Matrix.transpose_mul, hS_sq]
  have hST_mul_invT : Sᵀ * Sinvᵀ = 1 := by
    rw [← Matrix.transpose_mul, posDefInvSqrt_mul_sqrt hV, Matrix.transpose_one]
  have hlam_nn : 0 ≤ loewnerLambda Γ := by
    dsimp [loewnerLambda]
    linarith [Real.sqrt_nonneg (1 + Γ ^ 2)]
  intro x
  let w := Sinvᵀ *ᵥ x
  have hsand := (remark2_loewner_sandwich χ Γ hΓ (hV_eq ▸ hV.posSemidef) hNR w).2
  have hqV : dissipQuad χ w = vecNormSq ((S * Sinvᵀ) *ᵥ x) := by
    rw [vecNormSq_eq_re_dotProduct, dotProduct_star_mulVec_eq, Matrix.mulVec_mulVec]
    have h1 : (S * Sinvᵀ)ᴴ * (S * Sinvᵀ) = (Sinvᵀ)ᴴ * V * Sinvᵀ := by
      rw [Matrix.conjTranspose_mul, hS_herm]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S S, hS_sq]
    rw [h1, ← star_mulVec_dotProduct_mulVec]
    simp only [dissipQuad, ← hV_eq, w]
  have hqVT : dissipQuad χᵀ w = vecNormSq x := by
    have hSw : Sᵀ *ᵥ w = x := by
      rw [show w = Sinvᵀ *ᵥ x from rfl, Matrix.mulVec_mulVec, hST_mul_invT, Matrix.one_mulVec]
    calc dissipQuad χᵀ w
        = Complex.re (dotProduct (star w) (Vᵀ *ᵥ w)) := by
            simp only [dissipQuad, imH_transpose, ← hV_eq]
      _ = Complex.re (dotProduct (star w) (((Sᵀ)ᴴ * Sᵀ) *ᵥ w)) := by
            rw [hST_herm, hST_sq]
      _ = Complex.re (dotProduct (star (Sᵀ *ᵥ w)) (Sᵀ *ᵥ w)) := by
            rw [dotProduct_star_mulVec_eq Sᵀ w (Sᵀ *ᵥ w)]
            exact congr_arg Complex.re
              (congr_arg (dotProduct (star w)) (Matrix.mulVec_mulVec w (Sᵀ)ᴴ Sᵀ).symm)
      _ = vecNormSq x := by rw [hSw, ← vecNormSq_eq_re_dotProduct]
  rw [hqV, hqVT] at hsand
  rw [vecNorm, vecNorm]
  calc Real.sqrt (vecNormSq ((S * Sinvᵀ) *ᵥ x))
      ≤ Real.sqrt (loewnerLambda Γ ^ 2 * vecNormSq x) := Real.sqrt_le_sqrt hsand
    _ = Real.sqrt (loewnerLambda Γ ^ 2) * Real.sqrt (vecNormSq x) :=
          Real.sqrt_mul (sq_nonneg _) _
    _ = loewnerLambda Γ * Real.sqrt (vecNormSq x) := by rw [Real.sqrt_sq hlam_nn]

private lemma opBound_loewner_right {n : ℕ}
    (χ V : Matrix (Fin n) (Fin n) ℂ) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hV : V.PosDef) (hV_eq : V = imH χ)
    (hNR : ∀ u v : Fin n → ℂ,
      ‖dotProduct u ((χ - χᵀ).mulVec v)‖ ≤
        2 * Γ * Real.sqrt (dissipQuad χ u) * Real.sqrt (dissipQuad χ v)) :
    ∀ x : Fin n → ℂ,
      vecNorm (((posDefInvSqrt hV)ᵀ * posDefSqrt hV) *ᵥ x) ≤ loewnerLambda Γ * vecNorm x := by
  have hlam_nn : 0 ≤ loewnerLambda Γ := by
    dsimp [loewnerLambda]
    linarith [Real.sqrt_nonneg (1 + Γ ^ 2)]
  have hL := opBound_loewner_left χ V Γ hΓ hV hV_eq hNR
  have hH := opBound_conjTranspose hlam_nn hL
  have hS_herm := posDefSqrt_conjTranspose hV
  have hSinvT_herm : ((posDefInvSqrt hV)ᵀ)ᴴ = (posDefInvSqrt hV)ᵀ := by
    ext i j
    have h := congr_fun (congr_fun (posDefInvSqrt_conjTranspose hV) j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
  have hconj : (posDefSqrt hV * (posDefInvSqrt hV)ᵀ)ᴴ = (posDefInvSqrt hV)ᵀ * posDefSqrt hV := by
    rw [Matrix.conjTranspose_mul, hS_herm, hSinvT_herm]
  intro x
  simpa [hconj] using hH x

private lemma opBound_unitary_of_symm {n : ℕ}
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : V.PosDef) (hV_sym : Vᵀ = V) :
    ∀ x : Fin n → ℂ,
      vecNorm (((posDefInvSqrt hV)ᵀ * posDefSqrt hV) *ᵥ x) ≤ 1 * vecNorm x := by
  let S := posDefSqrt hV
  let Sinv := posDefInvSqrt hV
  have hS_herm : Sᴴ = S := posDefSqrt_conjTranspose hV
  have hS_sq : S * S = V := posDefSqrt_mul_self hV
  have hS_mul_inv : S * Sinv = 1 := posDefSqrt_mul_invSqrt hV
  have hSinv_mul : Sinv * S = 1 := posDefInvSqrt_mul_sqrt hV
  have hSinvT_herm : (Sinvᵀ)ᴴ = Sinvᵀ := by
    ext i j
    have h := congr_fun (congr_fun (posDefInvSqrt_conjTranspose hV) j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
  have hSinvT_mul_T : Sinvᵀ * Sᵀ = 1 := by
    rw [← Matrix.transpose_mul, hS_mul_inv, Matrix.transpose_one]
  have hSinv_sq : Sinvᵀ * Sinvᵀ = Sinv * Sinv := by
    have hV_eq_T : Sᵀ * Sᵀ = S * S := by
      rw [← Matrix.transpose_mul, hS_sq, hV_sym]
    have hSS_inv : (S * S) * (Sinv * Sinv) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc S Sinv, hS_mul_inv, Matrix.one_mul, hS_mul_inv]
    have hSST_inv : (Sinvᵀ * Sinvᵀ) * (Sᵀ * Sᵀ) = 1 := by
      rw [Matrix.mul_assoc Sinvᵀ, ← Matrix.mul_assoc Sinvᵀ Sᵀ, hSinvT_mul_T, Matrix.one_mul,
        hSinvT_mul_T]
    calc Sinvᵀ * Sinvᵀ
        = (Sinvᵀ * Sinvᵀ) * 1 := (Matrix.mul_one _).symm
      _ = (Sinvᵀ * Sinvᵀ) * ((S * S) * (Sinv * Sinv)) := by rw [hSS_inv]
      _ = ((Sinvᵀ * Sinvᵀ) * (Sᵀ * Sᵀ)) * (Sinv * Sinv) := by
            rw [← hV_eq_T, Matrix.mul_assoc (Sinvᵀ * Sinvᵀ) (Sᵀ * Sᵀ) (Sinv * Sinv)]
      _ = Sinv * Sinv := by rw [hSST_inv, Matrix.one_mul]
  have hUnit : (Sinvᵀ * S)ᴴ * (Sinvᵀ * S) = 1 := by
    calc (Sinvᵀ * S)ᴴ * (Sinvᵀ * S)
        = (Sᴴ * (Sinvᵀ)ᴴ) * (Sinvᵀ * S) := by rw [Matrix.conjTranspose_mul]
      _ = (S * Sinvᵀ) * (Sinvᵀ * S) := by rw [hS_herm, hSinvT_herm]
      _ = S * ((Sinvᵀ * Sinvᵀ) * S) := by simp only [Matrix.mul_assoc]
      _ = S * ((Sinv * Sinv) * S) := by rw [hSinv_sq]
      _ = (S * Sinv) * (Sinv * S) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS_mul_inv, hSinv_mul, Matrix.mul_one]
  intro x
  have hsq : vecNormSq ((Sinvᵀ * S) *ᵥ x) = vecNormSq x := by
    rw [vecNormSq_eq_re_dotProduct, dotProduct_star_mulVec_eq, Matrix.mulVec_mulVec, hUnit,
      Matrix.one_mulVec, ← vecNormSq_eq_re_dotProduct]
  rw [one_mul, vecNorm, hsq]
  exact le_rfl

/-- Theorem 3(3) (Eqs. (5.5)–(5.6)) & Remark 2 (`rem:loewner`): Three-body persistent-current
bound in finite-dimensional block-matrix Frobenius form (see `theorem3_hilbert_three_body_and_remark2`
for the infinite-dimensional Hilbert-space theorem). -/
theorem theorem3_three_body_and_remark2
    {nA nB nC : ℕ}
    (VA : Matrix (Fin nA) (Fin nA) ℂ)
    (VB : Matrix (Fin nB) (Fin nB) ℂ)
    (VC : Matrix (Fin nC) (Fin nC) ℂ)
    (GAA : Matrix (Fin nA) (Fin nA) ℂ)
    (GAB : Matrix (Fin nA) (Fin nB) ℂ)
    (GAC : Matrix (Fin nA) (Fin nC) ℂ)
    (GBA : Matrix (Fin nB) (Fin nA) ℂ)
    (GBB : Matrix (Fin nB) (Fin nB) ℂ)
    (GBC : Matrix (Fin nB) (Fin nC) ℂ)
    (χA : Matrix (Fin nA) (Fin nA) ℂ)
    (χB : Matrix (Fin nB) (Fin nB) ℂ)
    (χC : Matrix (Fin nC) (Fin nC) ℂ)
    (ΓA ΓB ΓC : ℝ) (hΓA : 0 ≤ ΓA) (hΓB : 0 ≤ ΓB) (hΓC : 0 ≤ ΓC)
    (hVA : VA.PosDef) (hVB : VB.PosDef) (hVC : VC.PosDef)
    (hVA_eq : VA = imH χA) (hVB_eq : VB = imH χB) (hVC_eq : VC = imH χC)
    (hBlock : GAB - GBAᵀ =
      GAA * (χA - χAᵀ) * GBAᵀ + GAB * (χB - χBᵀ) * GBBᵀ + GAC * (χC - χCᵀ) * GBCᵀ)
    (hNRA : ∀ u v : Fin nA → ℂ,
      ‖dotProduct u ((χA - χAᵀ).mulVec v)‖ ≤
        2 * ΓA * Real.sqrt (dissipQuad χA u) * Real.sqrt (dissipQuad χA v))
    (hNRB : ∀ u v : Fin nB → ℂ,
      ‖dotProduct u ((χB - χBᵀ).mulVec v)‖ ≤
        2 * ΓB * Real.sqrt (dissipQuad χB u) * Real.sqrt (dissipQuad χB v))
    (hNRC : ∀ u v : Fin nC → ℂ,
      ‖dotProduct u ((χC - χCᵀ).mulVec v)‖ ≤
        2 * ΓC * Real.sqrt (dissipQuad χC u) * Real.sqrt (dissipQuad χC v))
    (hPassA : (imH GAA - GAA * VA * GAAᴴ).PosSemidef)
    (hPassB : (imH GBB - GBB * VB * GBBᴴ).PosSemidef) :
    let τBA := 4 * Complex.re (Matrix.trace (VA * GAB * VB * GABᴴ))
    let τAB := 4 * Complex.re (Matrix.trace (VB * GBA * VA * GBAᴴ))
    let τCA := 4 * Complex.re (Matrix.trace (VA * GAC * VC * GACᴴ))
    let τCB := 4 * Complex.re (Matrix.trace (VB * GBC * VC * GBCᴴ))
    let lamA := loewnerLambda ΓA
    let lamB := loewnerLambda ΓB
    0 ≤ τBA ∧ 0 ≤ τAB ∧ 0 ≤ τCA ∧ 0 ≤ τCB ∧
    (Real.sqrt τBA - lamA * lamB * Real.sqrt τAB ≤
      2 * ΓA * lamB * Real.sqrt τAB + 2 * ΓB * lamB * Real.sqrt τBA +
        lamB * ΓC * Real.sqrt (τCA * τCB)) ∧
    (VAᵀ = VA → VBᵀ = VB →
      |Real.sqrt τBA - Real.sqrt τAB| ≤
        2 * ΓA * Real.sqrt τAB + 2 * ΓB * Real.sqrt τBA +
          ΓC * Real.sqrt (τCA * τCB)) ∧
    (ΓA = 0 → ΓB = 0 → VAᵀ = VA → VBᵀ = VB →
      |Real.sqrt τBA - Real.sqrt τAB| ≤ ΓC * Real.sqrt (τCA * τCB)) := by
  intro τBA τAB τCA τCB lamA lamB
  let SA := posDefSqrt hVA
  let SAinv := posDefInvSqrt hVA
  let SB := posDefSqrt hVB
  let SBinv := posDefInvSqrt hVB
  let SC := posDefSqrt hVC
  let SCinv := posDefInvSqrt hVC
  have hSA_herm : SAᴴ = SA := posDefSqrt_conjTranspose hVA
  have hSB_herm : SBᴴ = SB := posDefSqrt_conjTranspose hVB
  have hSC_herm : SCᴴ = SC := posDefSqrt_conjTranspose hVC
  have hSA_sq : SA * SA = VA := posDefSqrt_mul_self hVA
  have hSB_sq : SB * SB = VB := posDefSqrt_mul_self hVB
  have hSC_sq : SC * SC = VC := posDefSqrt_mul_self hVC
  have hSA_mul_inv : SA * SAinv = 1 := posDefSqrt_mul_invSqrt hVA
  have hSB_mul_inv : SB * SBinv = 1 := posDefSqrt_mul_invSqrt hVB
  have hSC_mul_inv : SC * SCinv = 1 := posDefSqrt_mul_invSqrt hVC
  have hSBinv_mul : SBinv * SB = 1 := posDefInvSqrt_mul_sqrt hVB
  have hSAinvT_mul_T : SAinvᵀ * SAᵀ = 1 := by
    rw [← Matrix.transpose_mul, hSA_mul_inv, Matrix.transpose_one]
  have hSBinvT_mul_T : SBinvᵀ * SBᵀ = 1 := by
    rw [← Matrix.transpose_mul, hSB_mul_inv, Matrix.transpose_one]
  have hSCinvT_mul_T : SCinvᵀ * SCᵀ = 1 := by
    rw [← Matrix.transpose_mul, hSC_mul_inv, Matrix.transpose_one]
  have hSBT_mul_invT : SBᵀ * SBinvᵀ = 1 := by
    rw [← Matrix.transpose_mul, hSBinv_mul, Matrix.transpose_one]
  -- Express τBA, τAB, τCA, τCB via Frobenius norms
  have hτBA_eq : τBA = (2 * frobNorm (SA * GAB * SB)) ^ 2 := by
    dsimp [τBA]
    rw [← frobSq_sandwich hSA_herm hSA_sq hSB_herm hSB_sq GAB, mul_pow, frobNorm_sq]
    ring
  have hτAB_eq : τAB = (2 * frobNorm (SAᵀ * GBAᵀ * SBᵀ)) ^ 2 := by
    dsimp [τAB]
    rw [← frobSq_sandwich hSB_herm hSB_sq hSA_herm hSA_sq GBA, mul_pow, frobNorm_sq]
    have hT : (SAᵀ * GBAᵀ * SBᵀ)ᵀ = SB * GBA * SA := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← frobSq_transpose (SAᵀ * GBAᵀ * SBᵀ), hT]
    ring
  have hτCA_eq : τCA = (2 * frobNorm (SA * GAC * SC)) ^ 2 := by
    dsimp [τCA]
    rw [← frobSq_sandwich hSA_herm hSA_sq hSC_herm hSC_sq GAC, mul_pow, frobNorm_sq]
    ring
  have hτCB_eq : τCB = (2 * frobNorm (SCᵀ * GBCᵀ * SBᵀ)) ^ 2 := by
    dsimp [τCB]
    rw [← frobSq_sandwich hSB_herm hSB_sq hSC_herm hSC_sq GBC, mul_pow, frobNorm_sq]
    have hT : (SCᵀ * GBCᵀ * SBᵀ)ᵀ = SB * GBC * SC := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← frobSq_transpose (SCᵀ * GBCᵀ * SBᵀ), hT]
    ring
  have hτBA_nn : 0 ≤ τBA := by rw [hτBA_eq]; exact sq_nonneg _
  have hτAB_nn : 0 ≤ τAB := by rw [hτAB_eq]; exact sq_nonneg _
  have hτCA_nn : 0 ≤ τCA := by rw [hτCA_eq]; exact sq_nonneg _
  have hτCB_nn : 0 ≤ τCB := by rw [hτCB_eq]; exact sq_nonneg _
  have hsqrt_BA : Real.sqrt τBA = 2 * frobNorm (SA * GAB * SB) := by
    rw [hτBA_eq, Real.sqrt_sq (mul_nonneg (by norm_num) (frobNorm_nonneg _))]
  have hsqrt_AB : Real.sqrt τAB = 2 * frobNorm (SAᵀ * GBAᵀ * SBᵀ) := by
    rw [hτAB_eq, Real.sqrt_sq (mul_nonneg (by norm_num) (frobNorm_nonneg _))]
  have hsqrt_CA : Real.sqrt τCA = 2 * frobNorm (SA * GAC * SC) := by
    rw [hτCA_eq, Real.sqrt_sq (mul_nonneg (by norm_num) (frobNorm_nonneg _))]
  have hsqrt_CB : Real.sqrt τCB = 2 * frobNorm (SCᵀ * GBCᵀ * SBᵀ) := by
    rw [hτCB_eq, Real.sqrt_sq (mul_nonneg (by norm_num) (frobNorm_nonneg _))]
  -- Operator-norm bounds
  have hOP_A : ∀ x : Fin nA → ℂ, vecNorm ((SA * GAA * SA) *ᵥ x) ≤ 1 * vecNorm x :=
    opBound_passive_contraction VA GAA hVA hPassA
  have hOP_BT : ∀ x : Fin nB → ℂ, vecNorm ((SBᵀ * GBBᵀ * SBᵀ) *ᵥ x) ≤ 1 * vecNorm x := by
    have hT : (SB * GBB * SB)ᵀ = SBᵀ * GBBᵀ * SBᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← hT]
    exact opBound_transpose zero_le_one (opBound_passive_contraction VB GBB hVB hPassB)
  have hOP_NA : ∀ x : Fin nA → ℂ,
      vecNorm ((SAinv * (χA - χAᵀ) * SAinvᵀ) *ᵥ x) ≤ (2 * ΓA) * vecNorm x :=
    opBound_nonrec_left χA VA ΓA hΓA hVA hVA_eq hNRA
  have hOP_NB : ∀ x : Fin nB → ℂ,
      vecNorm ((SBinv * (χB - χBᵀ) * SBinvᵀ) *ᵥ x) ≤ (2 * ΓB) * vecNorm x :=
    opBound_nonrec_left χB VB ΓB hΓB hVB hVB_eq hNRB
  have hOP_NC : ∀ x : Fin nC → ℂ,
      vecNorm ((SCinv * (χC - χCᵀ) * SCinvᵀ) *ᵥ x) ≤ (2 * ΓC) * vecNorm x :=
    opBound_nonrec_left χC VC ΓC hΓC hVC hVC_eq hNRC
  have hlamA_nn : 0 ≤ lamA := by
    dsimp [lamA, loewnerLambda]
    linarith [Real.sqrt_nonneg (1 + ΓA ^ 2)]
  have hlamB_nn : 0 ≤ lamB := by
    dsimp [lamB, loewnerLambda]
    linarith [Real.sqrt_nonneg (1 + ΓB ^ 2)]
  have hOP_LA : ∀ x : Fin nA → ℂ, vecNorm ((SA * SAinvᵀ) *ᵥ x) ≤ lamA * vecNorm x :=
    opBound_loewner_left χA VA ΓA hΓA hVA hVA_eq hNRA
  have hOP_LB : ∀ x : Fin nB → ℂ, vecNorm ((SBinvᵀ * SB) *ᵥ x) ≤ lamB * vecNorm x :=
    opBound_loewner_right χB VB ΓB hΓB hVB hVB_eq hNRB
  -- Sandwich hBlock between SA and SB
  let TermA := SA * (GAA * (χA - χAᵀ) * GBAᵀ) * SB
  let TermB := SA * (GAB * (χB - χBᵀ) * GBBᵀ) * SB
  let TermC := SA * (GAC * (χC - χCᵀ) * GBCᵀ) * SB
  have hSand : SA * GAB * SB - SA * GBAᵀ * SB = TermA + TermB + TermC := by
    calc SA * GAB * SB - SA * GBAᵀ * SB
        = SA * (GAB - GBAᵀ) * SB := by rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = SA * (GAA * (χA - χAᵀ) * GBAᵀ + GAB * (χB - χBᵀ) * GBBᵀ +
            GAC * (χC - χCᵀ) * GBCᵀ) * SB := by rw [hBlock]
      _ = TermA + TermB + TermC := by
            simp only [TermA, TermB, TermC, Matrix.mul_add, Matrix.add_mul]
  -- Unified bound on 2 * frobNorm (SA * GAB * SB - SA * GBAᵀ * SB) for any bound cB on SBinvᵀ * SB
  have hDiff_bound : ∀ cB : ℝ, 0 ≤ cB →
      (∀ x : Fin nB → ℂ, vecNorm ((SBinvᵀ * SB) *ᵥ x) ≤ cB * vecNorm x) →
      2 * frobNorm (SA * GAB * SB - SA * GBAᵀ * SB) ≤
        2 * ΓA * cB * Real.sqrt τAB + 2 * ΓB * cB * Real.sqrt τBA +
          cB * ΓC * Real.sqrt (τCA * τCB) := by
    intro cB hcB hOP_RB
    have hFacA : TermA =
        ((SA * GAA * SA) * ((SAinv * (χA - χAᵀ) * SAinvᵀ) * (SAᵀ * GBAᵀ * SBᵀ))) *
          (SBinvᵀ * SB) := by
      dsimp only [TermA]
      simp only [Matrix.mul_assoc, cancel_left_inv hSA_mul_inv, cancel_left_inv hSAinvT_mul_T,
        cancel_left_inv hSBT_mul_invT]
    have hFacB : TermB =
        (((SA * GAB * SB) * (SBinv * (χB - χBᵀ) * SBinvᵀ)) * (SBᵀ * GBBᵀ * SBᵀ)) *
          (SBinvᵀ * SB) := by
      dsimp only [TermB]
      simp only [Matrix.mul_assoc, cancel_left_inv hSB_mul_inv, cancel_left_inv hSBinvT_mul_T,
        cancel_left_inv hSBT_mul_invT]
    have hFacC : TermC =
        (((SA * GAC * SC) * (SCinv * (χC - χCᵀ) * SCinvᵀ)) * (SCᵀ * GBCᵀ * SBᵀ)) *
          (SBinvᵀ * SB) := by
      dsimp only [TermC]
      simp only [Matrix.mul_assoc, cancel_left_inv hSC_mul_inv, cancel_left_inv hSCinvT_mul_T,
        cancel_left_inv hSBT_mul_invT]
    have hBoundA : 2 * frobNorm TermA ≤ 2 * ΓA * cB * Real.sqrt τAB := by
      rw [hFacA]
      have h1 := frobNorm_mul_le_of_opBound (by positivity : 0 ≤ 2 * ΓA) hOP_NA (SAᵀ * GBAᵀ * SBᵀ)
      have h2 := frobNorm_mul_le_of_opBound zero_le_one hOP_A
        ((SAinv * (χA - χAᵀ) * SAinvᵀ) * (SAᵀ * GBAᵀ * SBᵀ))
      have h3 := frobNorm_mul_le_of_opBound_right hcB hOP_RB
        ((SA * GAA * SA) * ((SAinv * (χA - χAᵀ) * SAinvᵀ) * (SAᵀ * GBAᵀ * SBᵀ)))
      have h12 : frobNorm ((SA * GAA * SA) * ((SAinv * (χA - χAᵀ) * SAinvᵀ) * (SAᵀ * GBAᵀ * SBᵀ))) ≤
          1 * ((2 * ΓA) * frobNorm (SAᵀ * GBAᵀ * SBᵀ)) :=
        le_trans h2 (mul_le_mul_of_nonneg_left h1 zero_le_one)
      have h123 := le_trans h3 (mul_le_mul_of_nonneg_right h12 hcB)
      rw [hsqrt_AB]
      exact le_trans (mul_le_mul_of_nonneg_left h123 (by norm_num)) (le_of_eq (by ring))
    have hBoundB : 2 * frobNorm TermB ≤ 2 * ΓB * cB * Real.sqrt τBA := by
      rw [hFacB]
      have h1 := frobNorm_mul_le_of_opBound_right (by positivity : 0 ≤ 2 * ΓB) hOP_NB
        (SA * GAB * SB)
      have h2 := frobNorm_mul_le_of_opBound_right zero_le_one hOP_BT
        ((SA * GAB * SB) * (SBinv * (χB - χBᵀ) * SBinvᵀ))
      have h3 := frobNorm_mul_le_of_opBound_right hcB hOP_RB
        (((SA * GAB * SB) * (SBinv * (χB - χBᵀ) * SBinvᵀ)) * (SBᵀ * GBBᵀ * SBᵀ))
      have h12 : frobNorm (((SA * GAB * SB) * (SBinv * (χB - χBᵀ) * SBinvᵀ)) * (SBᵀ * GBBᵀ * SBᵀ)) ≤
          (frobNorm (SA * GAB * SB) * (2 * ΓB)) * 1 :=
        le_trans h2 (mul_le_mul_of_nonneg_right h1 zero_le_one)
      have h123 := le_trans h3 (mul_le_mul_of_nonneg_right h12 hcB)
      rw [hsqrt_BA]
      exact le_trans (mul_le_mul_of_nonneg_left h123 (by norm_num)) (le_of_eq (by ring))
    have hBoundC : 2 * frobNorm TermC ≤ cB * ΓC * Real.sqrt (τCA * τCB) := by
      rw [hFacC]
      have h1 := frobNorm_mul_le_of_opBound_right (by positivity : 0 ≤ 2 * ΓC) hOP_NC
        (SA * GAC * SC)
      have h2 := frobNorm_mul_le_frobNorm
        ((SA * GAC * SC) * (SCinv * (χC - χCᵀ) * SCinvᵀ)) (SCᵀ * GBCᵀ * SBᵀ)
      have h3 := frobNorm_mul_le_of_opBound_right hcB hOP_RB
        (((SA * GAC * SC) * (SCinv * (χC - χCᵀ) * SCinvᵀ)) * (SCᵀ * GBCᵀ * SBᵀ))
      have h12 : frobNorm (((SA * GAC * SC) * (SCinv * (χC - χCᵀ) * SCinvᵀ)) * (SCᵀ * GBCᵀ * SBᵀ)) ≤
          (frobNorm (SA * GAC * SC) * (2 * ΓC)) * frobNorm (SCᵀ * GBCᵀ * SBᵀ) :=
        le_trans h2 (mul_le_mul_of_nonneg_right h1 (frobNorm_nonneg _))
      have h123 := le_trans h3 (mul_le_mul_of_nonneg_right h12 hcB)
      rw [Real.sqrt_mul hτCA_nn, hsqrt_CA, hsqrt_CB]
      exact le_trans (mul_le_mul_of_nonneg_left h123 (by norm_num)) (le_of_eq (by ring))
    have htri : frobNorm (SA * GAB * SB - SA * GBAᵀ * SB) ≤
        frobNorm TermA + frobNorm TermB + frobNorm TermC := by
      rw [hSand]
      linarith [frobNorm_add_le (TermA + TermB) TermC, frobNorm_add_le TermA TermB]
    linarith
  -- General circularly-dichroic bound (Remark 1)
  have hGen : Real.sqrt τBA - lamA * lamB * Real.sqrt τAB ≤
      2 * ΓA * lamB * Real.sqrt τAB + 2 * ΓB * lamB * Real.sqrt τBA +
        lamB * ΓC * Real.sqrt (τCA * τCB) := by
    have hFacGBA : SA * GBAᵀ * SB =
        ((SA * SAinvᵀ) * (SAᵀ * GBAᵀ * SBᵀ)) * (SBinvᵀ * SB) := by
      simp only [Matrix.mul_assoc, cancel_left_inv hSAinvT_mul_T, cancel_left_inv hSBT_mul_invT]
    have hBoundGBA : 2 * frobNorm (SA * GBAᵀ * SB) ≤ lamA * lamB * Real.sqrt τAB := by
      rw [hFacGBA]
      have h1 := frobNorm_mul_le_of_opBound hlamA_nn hOP_LA (SAᵀ * GBAᵀ * SBᵀ)
      have h2 := frobNorm_mul_le_of_opBound_right hlamB_nn hOP_LB
        ((SA * SAinvᵀ) * (SAᵀ * GBAᵀ * SBᵀ))
      have h12 := le_trans h2 (mul_le_mul_of_nonneg_right h1 hlamB_nn)
      rw [hsqrt_AB]
      exact le_trans (mul_le_mul_of_nonneg_left h12 (by norm_num)) (le_of_eq (by ring))
    have htri : frobNorm (SA * GAB * SB) ≤
        frobNorm (SA * GBAᵀ * SB) + frobNorm (SA * GAB * SB - SA * GBAᵀ * SB) := by
      have h := frobNorm_add_le (SA * GBAᵀ * SB) (SA * GAB * SB - SA * GBAᵀ * SB)
      simpa [add_sub_cancel] using h
    have hD := hDiff_bound lamB hlamB_nn hOP_LB
    rw [hsqrt_BA] at hD ⊢
    linarith
  -- Symmetric-dissipation bound (Eq. (25))
  have hSymm : VAᵀ = VA → VBᵀ = VB →
      |Real.sqrt τBA - Real.sqrt τAB| ≤
        2 * ΓA * Real.sqrt τAB + 2 * ΓB * Real.sqrt τBA +
          ΓC * Real.sqrt (τCA * τCB) := by
    intro hVA_sym hVB_sym
    have hSAT_herm : (SAᵀ)ᴴ = SAᵀ := by
      ext i j
      have h := congr_fun (congr_fun hSA_herm j) i
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
    have hSBT_herm : (SBᵀ)ᴴ = SBᵀ := by
      ext i j
      have h := congr_fun (congr_fun hSB_herm j) i
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
    have hSAT_sq : SAᵀ * SAᵀ = VA := by
      rw [← Matrix.transpose_mul, hSA_sq, hVA_sym]
    have hSBT_sq : SBᵀ * SBᵀ = VB := by
      rw [← Matrix.transpose_mul, hSB_sq, hVB_sym]
    have hsqrt_AB_sym : Real.sqrt τAB = 2 * frobNorm (SA * GBAᵀ * SB) := by
      have hT : (SA * GBAᵀ * SB)ᵀ = SBᵀ * GBA * SAᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      have hsq_eq : τAB = (2 * frobNorm (SA * GBAᵀ * SB)) ^ 2 := by
        dsimp [τAB]
        rw [← frobSq_sandwich hSBT_herm hSBT_sq hSAT_herm hSAT_sq GBA, ← hT, frobSq_transpose,
          mul_pow, frobNorm_sq]
        ring
      rw [hsq_eq, Real.sqrt_sq (mul_nonneg (by norm_num) (frobNorm_nonneg _))]
    have hD := hDiff_bound 1 zero_le_one (opBound_unitary_of_symm hVB hVB_sym)
    simp only [mul_one, one_mul] at hD
    have hrev := abs_frobNorm_sub_le (SA * GAB * SB) (SA * GBAᵀ * SB)
    have habs : |Real.sqrt τBA - Real.sqrt τAB| =
        2 * |frobNorm (SA * GAB * SB) - frobNorm (SA * GBAᵀ * SB)| := by
      rw [hsqrt_BA, hsqrt_AB_sym, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [habs]
    linarith
  -- Canonical reciprocal-A,B bound (Eq. (26))
  have hRecip : ΓA = 0 → ΓB = 0 → VAᵀ = VA → VBᵀ = VB →
      |Real.sqrt τBA - Real.sqrt τAB| ≤ ΓC * Real.sqrt (τCA * τCB) := by
    intro hΓA0 hΓB0 hVA_sym hVB_sym
    have h := hSymm hVA_sym hVB_sym
    simp [hΓA0, hΓB0] at h
    exact h
  exact ⟨hτBA_nn, hτAB_nn, hτCA_nn, hτCB_nn, hGen, hSymm, hRecip⟩

end NonreciprocalMaxwell

end
