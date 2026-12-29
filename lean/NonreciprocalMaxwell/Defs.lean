-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Shared Definitions for One Material Number Limits Optical Isolators and Violations of Kirchhoff's (1860) Radiation Law

All public mathematical definitions used by Theorems 1–5 and Remark 2 of
*One Material Number Limits Optical Isolators and Violations of Kirchhoff's (1860) Radiation Law
in Linear Passive Bodies of Any Shape* live in this single library file.
-/

@[expose] public section

namespace NonreciprocalMaxwell

open scoped BigOperators Matrix ComplexOrder ENNReal

/-! ## 1. Complex Hilbert Space with Time-Reversal Real Structure -/

/-- An antiunitary involution `conj : H → H` representing complex conjugation in a
time-reversal-paired real orthonormal channel basis on a complex Hilbert space `H`. -/
structure RealStructure (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  conj : H → H
  conj_add : ∀ x y : H, conj (x + y) = conj x + conj y
  conj_smul : ∀ (c : ℂ) (x : H), conj (c • x) = star c • conj x
  conj_involutive : ∀ x : H, conj (conj x) = x
  inner_conj : ∀ x y : H, inner ℂ (conj x) (conj y) = inner ℂ y x

lemma RealStructure.conj_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : RealStructure H) : J.conj 0 = 0 := by
  simpa using J.conj_smul 0 0

lemma RealStructure.conj_neg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : RealStructure H) (x : H) : J.conj (-x) = -J.conj x := by
  simpa using J.conj_smul (-1) x

lemma RealStructure.norm_conj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : RealStructure H) (x : H) : ‖J.conj x‖ = ‖x‖ := by
  have h1 : (‖J.conj x‖ : ℝ) ^ 2 = Complex.re (inner ℂ (J.conj x) (J.conj x)) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 : (‖x‖ : ℝ) ^ 2 = Complex.re (inner ℂ x x) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hsq : ‖J.conj x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [h1, h2, J.inner_conj]
  nlinarith [norm_nonneg (J.conj x), norm_nonneg x]

/-- Symmetric complex bilinear form `aᵀ b := ⟪a*, b⟫` induced by `J`. -/
def bilForm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : RealStructure H) (a b : H) : ℂ :=
  inner ℂ (J.conj a) b

lemma bilForm_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : RealStructure H) (a b : H) : bilForm J a b = bilForm J b a := by
  unfold bilForm
  calc inner ℂ (J.conj a) b
      = inner ℂ (J.conj a) (J.conj (J.conj b)) := by rw [J.conj_involutive]
    _ = inner ℂ (J.conj b) a := J.inner_conj a (J.conj b)

/-- The transpose operator `Sᵀ := J ∘ S† ∘ J` of a bounded linear operator `S : H →L[ℂ] H`. -/
noncomputable def opTranspose {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : RealStructure H) (S : H →L[ℂ] H) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => J.conj (ContinuousLinearMap.adjoint S (J.conj x))
      map_add' := fun x y => by
        rw [J.conj_add, map_add, J.conj_add]
      map_smul' := fun c x => by
        rw [J.conj_smul, map_smul, J.conj_smul, star_star]
        rfl }
    ‖ContinuousLinearMap.adjoint S‖
    (fun x => by
      dsimp
      rw [J.norm_conj]
      calc ‖ContinuousLinearMap.adjoint S (J.conj x)‖
          ≤ ‖ContinuousLinearMap.adjoint S‖ * ‖J.conj x‖ :=
            (ContinuousLinearMap.adjoint S).le_opNorm (J.conj x)
        _ = ‖ContinuousLinearMap.adjoint S‖ * ‖x‖ := by rw [J.norm_conj])

lemma opTranspose_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : RealStructure H) (S : H →L[ℂ] H) (x : H) :
    opTranspose J S x = J.conj (ContinuousLinearMap.adjoint S (J.conj x)) := rfl

/-- Rectangular transpose operator `Tᵀ := J₂ ∘ T† ∘ J₁ : H₁ →L[ℂ] H₂` for a bounded linear
operator `T : H₂ →L[ℂ] H₁` between complex Hilbert spaces with real structures. -/
noncomputable def opTransposeRect
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (J₁ : RealStructure H₁) (J₂ : RealStructure H₂) (T : H₂ →L[ℂ] H₁) : H₁ →L[ℂ] H₂ :=
  LinearMap.mkContinuous
    { toFun := fun x => J₂.conj (ContinuousLinearMap.adjoint T (J₁.conj x))
      map_add' := fun x y => by
        rw [J₁.conj_add, map_add, J₂.conj_add]
      map_smul' := fun c x => by
        rw [J₁.conj_smul, map_smul, J₂.conj_smul, star_star]
        rfl }
    ‖ContinuousLinearMap.adjoint T‖
    (fun x => by
      dsimp
      rw [J₂.norm_conj]
      calc ‖ContinuousLinearMap.adjoint T (J₁.conj x)‖
          ≤ ‖ContinuousLinearMap.adjoint T‖ * ‖J₁.conj x‖ :=
            (ContinuousLinearMap.adjoint T).le_opNorm (J₁.conj x)
        _ = ‖ContinuousLinearMap.adjoint T‖ * ‖x‖ := by rw [J₁.norm_conj])

/-- Squared Hilbert–Schmidt norm `‖T‖_HS² := ∑_n ‖T (b n)‖²` relative to an orthonormal basis `b`. -/
noncomputable def hsNormSq
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b : HilbertBasis ℕ ℂ H₂) (T : H₂ →L[ℂ] H₁) : ℝ :=
  ∑' n : ℕ, ‖T (b n)‖ ^ 2

/-- Hilbert–Schmidt norm `‖T‖_HS := √(∑_n ‖T (b n)‖²)`. -/
noncomputable def hsNorm
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b : HilbertBasis ℕ ℂ H₂) (T : H₂ →L[ℂ] H₁) : ℝ :=
  Real.sqrt (hsNormSq b T)

lemma bilForm_opTranspose {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : RealStructure H) (S : H →L[ℂ] H) (a b : H) :
    bilForm J a (opTranspose J S b) = bilForm J b (S a) := by
  unfold bilForm
  rw [opTranspose_apply, J.inner_conj, ContinuousLinearMap.adjoint_inner_left]

lemma opTranspose_opTranspose {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : RealStructure H) (S : H →L[ℂ] H) :
    opTranspose J (opTranspose J S) = S := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  have h1 : inner ℂ y (opTranspose J (opTranspose J S) x) =
      bilForm J (J.conj y) (opTranspose J (opTranspose J S) x) := by
    unfold bilForm
    rw [J.conj_involutive]
  rw [h1, bilForm_opTranspose, bilForm_opTranspose]
  unfold bilForm
  rw [J.conj_involutive]

lemma opTranspose_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : RealStructure H) (S : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (opTranspose J S) = opTranspose J (ContinuousLinearMap.adjoint S) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  rw [opTranspose_apply, opTranspose_apply]
  calc inner ℂ (J.conj ((ContinuousLinearMap.adjoint S) (J.conj y))) x
      = inner ℂ (J.conj ((ContinuousLinearMap.adjoint S) (J.conj y))) (J.conj (J.conj x)) := by
        rw [J.conj_involutive]
    _ = inner ℂ (J.conj x) ((ContinuousLinearMap.adjoint S) (J.conj y)) :=
        J.inner_conj _ _
    _ = inner ℂ (S (J.conj x)) (J.conj y) := by
        rw [ContinuousLinearMap.adjoint_inner_right]
    _ = inner ℂ (J.conj (J.conj (S (J.conj x)))) (J.conj y) := by
        rw [J.conj_involutive]
    _ = inner ℂ y (J.conj (S (J.conj x))) := J.inner_conj _ _
    _ = inner ℂ y (J.conj ((ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint S)) (J.conj x))) := by
        rw [ContinuousLinearMap.adjoint_adjoint]

/-- Standard coordinatewise complex conjugation on `EuclideanSpace ℂ (Fin n)`. -/
def euclideanRealStructure (n : ℕ) : RealStructure (EuclideanSpace ℂ (Fin n)) where
  conj x := WithLp.toLp 2 (fun i => star (x.ofLp i))
  conj_add x y := by
    ext i
    simp [star_add]
  conj_smul c x := by
    ext i
    simp [star_mul']
  conj_involutive x := by
    ext i
    simp
  inner_conj x y := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- Convert an `n × n` complex matrix into a continuous linear operator on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def matrixToCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

/-- Channel absorptivity `α(ξ) := 1 - ‖S ξ‖²` for a unit channel state `ξ`. -/
def absorptivity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : H →L[ℂ] H) (ξ : H) : ℝ :=
  1 - ‖S ξ‖ ^ 2

/-- Time-reversed partner emissivity `e(ξ) := 1 - ‖S† (ξ*)‖² = 1 - ‖Sᵀ ξ‖²` for a unit channel state `ξ`. -/
noncomputable def emissivity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : RealStructure H) (S : H →L[ℂ] H) (ξ : H) : ℝ :=
  1 - ‖ContinuousLinearMap.adjoint S (J.conj ξ)‖ ^ 2

lemma emissivity_eq_absorptivity_transpose {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (J : RealStructure H) (S : H →L[ℂ] H) (ξ : H) :
    emissivity J S ξ = absorptivity (opTranspose J S) ξ := by
  unfold emissivity absorptivity
  rw [opTranspose_apply, J.norm_conj]

/-- The master singular-safe bilinear nonreciprocity inequality (Theorem 1(1a)) for a passive
scattering operator `S : H →L[ℂ] H` with constant `Γ ≥ 0`. -/
def HasBilinearNRBound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : RealStructure H) (S : H →L[ℂ] H) (Γ : ℝ) : Prop :=
  0 ≤ Γ ∧
  (∀ x : H, ‖S x‖ ≤ ‖x‖) ∧
  (∀ a b : H,
    ‖bilForm J a ((S - opTranspose J S) b)‖ ≤
      Γ * Real.sqrt (‖a‖ ^ 2 - ‖S a‖ ^ 2) * Real.sqrt (‖b‖ ^ 2 - ‖S b‖ ^ 2))

/-! ## 2. Bianisotropic Constitutive Tensors & Singular-Safe Pointwise Invariant `Γ_NR` -/

/-- The 6×6 electromagnetic parity matrix `J₆ := diag(I₃, -I₃)`. -/
def J6 : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal ![1, 1, 1, -1, -1, -1]

/-- Real 6×6 electromagnetic parity matrix `J₆ := diag(I₃, -I₃)`. -/
def J6Real : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![1, 1, 1, -1, -1, -1]

/-- Hermitian dissipative (imaginary) part `Im_H(M) := (M - M†)/(2i)` of a complex matrix. -/
noncomputable def imH {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / (2 * Complex.I)) • (M - Mᴴ)

/-- Hermitian real part `Re_H(M) := (M + M†)/2` of a complex matrix. -/
noncomputable def reH {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (M + Mᴴ)

/-- Local bianisotropic nonreciprocity tensor `𝒩(ℳ) := J₆ ℳ - ℳᵀ J₆` (Eq. (2)). -/
def nonrecTensor (M : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  J6 * M - Mᵀ * J6

/-- Transposed (adjoint-reciprocal) constitutive tensor `ℳ̃ := J₆ ℳᵀ J₆`. -/
def transposedMedium (M : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  J6 * Mᵀ * J6

/-- Pointwise passivity: `Im_H(M) ⪰ 0`. -/
def IsPassiveMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (imH M).PosSemidef

/-- Real dissipative quadratic form `Re(ψ† (Im_H M) ψ)`. -/
noncomputable def dissipQuad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) : ℝ :=
  Complex.re (dotProduct (star ψ) ((imH M).mulVec ψ))

/-- Variational condition defining admissible pointwise nonreciprocity bounds `γ ≥ 0` (Eq. (3)). -/
def SatisfiesPointwiseGamma (M : Matrix (Fin 6) (Fin 6) ℂ) (γ : ℝ) : Prop :=
  0 ≤ γ ∧
  ∀ ψ₁ ψ₂ : Fin 6 → ℂ,
    ‖dotProduct ψ₁ ((nonrecTensor M).mulVec ψ₂)‖ ≤
      2 * γ * Real.sqrt (dissipQuad M ψ₁) * Real.sqrt (dissipQuad M ψ₂)

/-- Singular-safe pointwise nonreciprocity invariant `Γ_NR(ℳ) ∈ [0, ∞]` (Definition 2). -/
noncomputable def gammaNR (M : Matrix (Fin 6) (Fin 6) ℂ) : ℝ≥0∞ :=
  sInf { g : ℝ≥0∞ | ∃ γ : ℝ, g = ENNReal.ofReal γ ∧ SatisfiesPointwiseGamma M γ }

/-- Purely electric/magnetic block-diagonal 6×6 medium `diag(ε, μ)` with `ξ = ζ = 0`. -/
def electricMedium (ε μ : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < 3 then
      if hj : j.val < 3 then ε ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < 3 then 0 else
        μ ⟨i.val - 3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩
          ⟨j.val - 3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩

/-- Uniaxial gyrotropic 3×3 permittivity tensor with circular eigenvalues `ε₊, ε₋` and
longitudinal eigenvalue `ε_∥` (Section 2, Eq. (5)): `ε_xx = ε_yy = (ε₊+ε₋)/2`,
`ε_xy = -ε_yx = i(ε₊-ε₋)/2`, `ε_zz = ε_∥`. -/
noncomputable def uniaxialGyroEps (εp εm εpar : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let εxx := (εp + εm) / 2
  let εa := (εp - εm) / 2
  !![εxx, Complex.I * εa, 0;
     -(Complex.I * εa), εxx, 0;
     0, 0, εpar]

/-- Magnetized Drude circular/longitudinal permittivity eigenvalue
`ε_s(ω) = ε₀ (ε_∞ - ω_p² / (ω (ω + s ω_c + i γ)))` (`s = 1` for `+`, `-1` for `-`, `0` for `∥`). -/
noncomputable def drudeEps (ε₀ εinf ωp γ ω ωc s : ℝ) : ℂ :=
  (ε₀ : ℂ) * ((εinf : ℂ) - ((ωp ^ 2 : ℝ) : ℂ) / ((ω : ℂ) * (((ω + s * ωc : ℝ) : ℂ) + Complex.I * (γ : ℂ))))

/-- Nondichroic magneto-optical garnet circular permittivity
`ε_s = ε₀ (ε_r + s g + i ε'')` (`s = ±1`). -/
def garnetEps (ε₀ εr g ε'' s : ℝ) : ℂ :=
  (ε₀ : ℂ) * (((εr + s * g : ℝ) : ℂ) + Complex.I * (ε'' : ℂ))

/-! ## 3. Passive Real Impedance Networks, Isolators & Symmetric Circulators (Theorem 1(3)) -/

/-- Symmetric (resistive) part `Re_H(Z) = (Z + Zᵀ)/2` of a real matrix `Z`. -/
noncomputable def realSymPart {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / 2 : ℝ) • (Z + Zᵀ)

/-- Skew-symmetric (gyrotropic) part `(Z - Zᵀ)/2` of a real matrix `Z`. -/
noncomputable def realSkewPart {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / 2 : ℝ) • (Z - Zᵀ)

/-- Variational characterization of `Γ_net(Z) ≤ γ` for a real strictly passive `N`-port
impedance matrix `Z` (Theorem 1(3)). -/
def SatisfiesNetGamma {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) : Prop :=
  0 ≤ γ ∧
  (realSymPart Z).PosDef ∧
  ∀ u v : Fin N → ℝ,
    |dotProduct u ((realSkewPart Z).mulVec v)| ≤
      γ * Real.sqrt (dotProduct u ((realSymPart Z).mulVec u)) *
        Real.sqrt (dotProduct v ((realSymPart Z).mulVec v))

/-- Exact network nonreciprocity equality `Γ_net(Z) = γ` (upper bound + nonzero attainment). -/
def HasExactNetGamma {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) : Prop :=
  SatisfiesNetGamma Z γ ∧
  ∃ u v : Fin N → ℝ,
    0 < dotProduct u ((realSymPart Z).mulVec u) ∧
    0 < dotProduct v ((realSymPart Z).mulVec v) ∧
    |dotProduct u ((realSkewPart Z).mulVec v)| =
      γ * Real.sqrt (dotProduct u ((realSymPart Z).mulVec u)) *
        Real.sqrt (dotProduct v ((realSymPart Z).mulVec v))

/-- Unit 2×2 skew matrix `J₂ = [[0, 1], [-1, 0]]`. -/
def J2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

/-- Lossless reciprocal 45° hybrid `Q = (1/√2)[[1, 1], [1, -1]]`. -/
noncomputable def hybridQ : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • !![1, 1; 1, -1]

/-- Real cyclic shift permutation matrix `P_N` with `(P_N)_{i+1 mod N, i} = 1`. -/
def cyclicShiftReal (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if i.val = (j.val + 1) % N then 1 else 0

/-- Complex cyclic shift permutation matrix `P_N`. -/
def cyclicShift (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if i.val = (j.val + 1) % N then 1 else 0

/-- Circulator spectral norm constant `c_N := 2 max_{0 ≤ k < N} |sin(2π k / N)|` (Eq. (14)). -/
noncomputable def circConst (N : ℕ) (hN : 0 < N) : ℝ :=
  2 * Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    (fun k : Fin N => |Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ))|)

/-! ## 4. Hyperbolic Functions & Sharp Kirchhoff Ceiling `Δ_max(Γ)` (Theorem 2) -/

/-- Hyperbolic secant `sech(x) := 1 / cosh(x)`. -/
noncomputable def sech (x : ℝ) : ℝ :=
  (Real.cosh x)⁻¹

/-- Inverse hyperbolic sine `arsinh(x) := log(x + √(1 + x²))`. -/
noncomputable def arsinh (x : ℝ) : ℝ :=
  Real.log (x + Real.sqrt (1 + x ^ 2))

/-- Inverse hyperbolic secant `arsech(u) := log((1 + √(1 - u²)) / u)` for `u ∈ (0, 1]`. -/
noncomputable def arsech (u : ℝ) : ℝ :=
  Real.log ((1 + Real.sqrt (1 - u ^ 2)) / u)

/-- Rationalized 0/0-free extremizer parameter `p_*(Γ)` (Eq. (17)); equals `1/3` at `Γ = 0`. -/
noncomputable def pStar (Γ : ℝ) : ℝ :=
  2 / (Real.sqrt ((Γ ^ 2 + 1) * (Γ ^ 2 + 9)) + Γ ^ 2 + 3)

/-- Sharp universal 3D Kirchhoff-violation ceiling `Δ_max(Γ) := Γ (1 + p_*(Γ)) √(p_*(Γ))` (Eq. (16)). -/
noncomputable def deltaMax (Γ : ℝ) : ℝ :=
  Γ * (1 + pStar Γ) * Real.sqrt (pStar Γ)

/-- Universal relative-contrast / torque ceiling factor `Γ / √(1 + Γ²)`. -/
noncomputable def relCeiling (Γ : ℝ) : ℝ :=
  Γ / Real.sqrt (1 + Γ ^ 2)

/-! ## 5. Near-Field RHT & Loewner-Sandwich Definitions (Theorem 3 & Remark 1) -/

/-- Per-channel Venkataram–Molesky–Rodriguez singular-value ceiling (Eq. (22)). -/
noncomputable def vmrChannelBound (x : ℝ) : ℝ :=
  if 1 ≤ x then 1 else 4 * x / (1 + x) ^ 2

/-- Exact magnetized-Drude eigenvalue `ζ_s(ω, ω_c)` of `χ (Im_H χ)⁻¹ χ†` (Eq. (23)). -/
noncomputable def drudeZeta (εinf ωp γ ω ωc s : ℝ) : ℝ :=
  (ωp ^ 2 / (ω * γ)) *
    ((1 - (εinf - 1) * ω * (ω + s * ωc) / ωp ^ 2) ^ 2 +
      ((εinf - 1) * ω * γ / ωp ^ 2) ^ 2)

/-- Circular-dichroism Loewner-sandwich factor `λ(Γ) := √(1 + Γ²) + Γ` (Remark 1). -/
noncomputable def loewnerLambda (Γ : ℝ) : ℝ :=
  Real.sqrt (1 + Γ ^ 2) + Γ

/-! ## 6. Causal Broadband Sum Rules & Radiative Torque Definitions (Theorems 4 & 5) -/

/-- Slab polarization mode for the Rozanov–Gyrotropic sum rule (Theorem 4(1)). -/
inductive SlabPol : Type where
  | TE
  | TM
  | circ
deriving DecidableEq, Repr

/-- Angular obliquity factor `f_pol(θ)`: `cos θ` (TE), `sec θ` (TM), `1` (normal circular). -/
noncomputable def fPol (pol : SlabPol) (θ : ℝ) : ℝ :=
  match pol with
  | SlabPol.TE => Real.cos θ
  | SlabPol.TM => (Real.cos θ)⁻¹
  | SlabPol.circ => 1

/-- Weyl TM static effective permeability ratio `(1 - s²) tanh(u) / (u (1 - s tanh(u)))`. -/
noncomputable def weylMuEffRatio (u s : ℝ) : ℝ :=
  (1 - s ^ 2) * Real.tanh u / (u * (1 - s * Real.tanh u))

/-- Static 6×6 SI volume-normalized bianisotropic polarizability tensor `γ^stat`. -/
def staticPolarizability6 (γe γm γeh γhe : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    if hi : i.val < 3 then
      if hj : j.val < 3 then γe ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else γeh ⟨i.val, hi⟩ ⟨j.val - 3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩
    else
      if hj : j.val < 3 then
        γhe ⟨i.val - 3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩ ⟨j.val, hj⟩
      else
        γm ⟨i.val - 3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩
          ⟨j.val - 3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩

/-- Transposed static 6×6 polarizability tensor `γ̃^stat = J₆ (γ^stat)ᵀ J₆`. -/
def transposedPolarizability6 (γ : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  J6Real * γᵀ * J6Real

/-- Spin-resolved Kirchhoff contrast `Δ_spin := (e_R - e_L) - (α_R - α_L)` (Eq. (32)). -/
def deltaSpin (eR eL αR αL : ℝ) : ℝ :=
  (eR - eL) - (αR - αL)

/-- Fröhlich detuning parameter `X(ω) := ((ε_∞ + 2) ω² - ω_p²) / ((ε_∞ + 2) ω γ)` (Theorem 5(1)). -/
noncomputable def rayleighDrudeX (εinf ωp γ ω : ℝ) : ℝ :=
  ((εinf + 2) * ω ^ 2 - ωp ^ 2) / ((εinf + 2) * ω * γ)

end NonreciprocalMaxwell

end
