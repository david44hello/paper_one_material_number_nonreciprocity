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

@[expose] public section

namespace NonreciprocalMaxwell

open scoped BigOperators Matrix ComplexOrder ENNReal
open Filter MeasureTheory Topology

structure RealStructure (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  conj : H → H
  conj_add : ∀ x y : H, conj (x + y) = conj x + conj y
  conj_smul : ∀ (c : ℂ) (x : H), conj (c • x) = star c • conj x
  conj_involutive : ∀ x : H, conj (conj x) = x
  inner_conj : ∀ x y : H, inner ℂ (conj x) (conj y) = inner ℂ y x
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
def bilForm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : RealStructure H) (a b : H) : ℂ :=
  inner ℂ (J.conj a) b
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
noncomputable def hsNormSq
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b : HilbertBasis ℕ ℂ H₂) (T : H₂ →L[ℂ] H₁) : ℝ :=
  ∑' n : ℕ, ‖T (b n)‖ ^ 2
noncomputable def hsNorm
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b : HilbertBasis ℕ ℂ H₂) (T : H₂ →L[ℂ] H₁) : ℝ :=
  Real.sqrt (hsNormSq b T)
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
noncomputable def matrixToCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap
def absorptivity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : H →L[ℂ] H) (ξ : H) : ℝ :=
  1 - ‖S ξ‖ ^ 2
noncomputable def emissivity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : RealStructure H) (S : H →L[ℂ] H) (ξ : H) : ℝ :=
  1 - ‖ContinuousLinearMap.adjoint S (J.conj ξ)‖ ^ 2
def HasBilinearNRBound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : RealStructure H) (S : H →L[ℂ] H) (Γ : ℝ) : Prop :=
  0 ≤ Γ ∧
  (∀ x : H, ‖S x‖ ≤ ‖x‖) ∧
  (∀ a b : H,
    ‖bilForm J a ((S - opTranspose J S) b)‖ ≤
      Γ * Real.sqrt (‖a‖ ^ 2 - ‖S a‖ ^ 2) * Real.sqrt (‖b‖ ^ 2 - ‖S b‖ ^ 2))
def J6 : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal ![1, 1, 1, -1, -1, -1]
def J6Real : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![1, 1, 1, -1, -1, -1]
noncomputable def imH {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / (2 * Complex.I)) • (M - Mᴴ)
noncomputable def reH {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (M + Mᴴ)
def nonrecTensor (M : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  J6 * M - Mᵀ * J6
def transposedMedium (M : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  J6 * Mᵀ * J6
def IsPassiveMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (imH M).PosSemidef
noncomputable def dissipQuad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) : ℝ :=
  Complex.re (dotProduct (star ψ) ((imH M).mulVec ψ))
def SatisfiesPointwiseGamma (M : Matrix (Fin 6) (Fin 6) ℂ) (γ : ℝ) : Prop :=
  0 ≤ γ ∧
  ∀ ψ₁ ψ₂ : Fin 6 → ℂ,
    ‖dotProduct ψ₁ ((nonrecTensor M).mulVec ψ₂)‖ ≤
      2 * γ * Real.sqrt (dissipQuad M ψ₁) * Real.sqrt (dissipQuad M ψ₂)
noncomputable def gammaNR (M : Matrix (Fin 6) (Fin 6) ℂ) : ℝ≥0∞ :=
  sInf { g : ℝ≥0∞ | ∃ γ : ℝ, g = ENNReal.ofReal γ ∧ SatisfiesPointwiseGamma M γ }
def electricMedium (ε μ : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < 3 then
      if hj : j.val < 3 then ε ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < 3 then 0 else
        μ ⟨i.val - 3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩
          ⟨j.val - 3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩
noncomputable def uniaxialGyroEps (εp εm εpar : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let εxx := (εp + εm) / 2
  let εa := (εp - εm) / 2
  !![εxx, Complex.I * εa, 0;
     -(Complex.I * εa), εxx, 0;
     0, 0, εpar]
noncomputable def drudeEps (ε₀ εinf ωp γ ω ωc s : ℝ) : ℂ :=
  (ε₀ : ℂ) * ((εinf : ℂ) - ((ωp ^ 2 : ℝ) : ℂ) / ((ω : ℂ) * (((ω + s * ωc : ℝ) : ℂ) + Complex.I * (γ : ℂ))))
def garnetEps (ε₀ εr g ε'' s : ℝ) : ℂ :=
  (ε₀ : ℂ) * (((εr + s * g : ℝ) : ℂ) + Complex.I * (ε'' : ℂ))
noncomputable def realSymPart {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / 2 : ℝ) • (Z + Zᵀ)
noncomputable def realSkewPart {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / 2 : ℝ) • (Z - Zᵀ)
def SatisfiesNetGamma {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) : Prop :=
  0 ≤ γ ∧
  (realSymPart Z).PosDef ∧
  ∀ u v : Fin N → ℝ,
    |dotProduct u ((realSkewPart Z).mulVec v)| ≤
      γ * Real.sqrt (dotProduct u ((realSymPart Z).mulVec u)) *
        Real.sqrt (dotProduct v ((realSymPart Z).mulVec v))
def HasExactNetGamma {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) : Prop :=
  SatisfiesNetGamma Z γ ∧
  ∃ u v : Fin N → ℝ,
    0 < dotProduct u ((realSymPart Z).mulVec u) ∧
    0 < dotProduct v ((realSymPart Z).mulVec v) ∧
    |dotProduct u ((realSkewPart Z).mulVec v)| =
      γ * Real.sqrt (dotProduct u ((realSymPart Z).mulVec u)) *
        Real.sqrt (dotProduct v ((realSymPart Z).mulVec v))
def J2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]
noncomputable def hybridQ : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • !![1, 1; 1, -1]
def cyclicShiftReal (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if i.val = (j.val + 1) % N then 1 else 0
def cyclicShift (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if i.val = (j.val + 1) % N then 1 else 0
noncomputable def circConst (N : ℕ) (hN : 0 < N) : ℝ :=
  2 * Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    (fun k : Fin N => |Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ))|)
noncomputable def sech (x : ℝ) : ℝ :=
  (Real.cosh x)⁻¹
noncomputable def arsinh (x : ℝ) : ℝ :=
  Real.log (x + Real.sqrt (1 + x ^ 2))
noncomputable def arsech (u : ℝ) : ℝ :=
  Real.log ((1 + Real.sqrt (1 - u ^ 2)) / u)
noncomputable def pStar (Γ : ℝ) : ℝ :=
  2 / (Real.sqrt ((Γ ^ 2 + 1) * (Γ ^ 2 + 9)) + Γ ^ 2 + 3)
noncomputable def deltaMax (Γ : ℝ) : ℝ :=
  Γ * (1 + pStar Γ) * Real.sqrt (pStar Γ)
noncomputable def relCeiling (Γ : ℝ) : ℝ :=
  Γ / Real.sqrt (1 + Γ ^ 2)
noncomputable def vmrChannelBound (x : ℝ) : ℝ :=
  if 1 ≤ x then 1 else 4 * x / (1 + x) ^ 2
noncomputable def drudeZeta (εinf ωp γ ω ωc s : ℝ) : ℝ :=
  (ωp ^ 2 / (ω * γ)) *
    ((1 - (εinf - 1) * ω * (ω + s * ωc) / ωp ^ 2) ^ 2 +
      ((εinf - 1) * ω * γ / ωp ^ 2) ^ 2)
noncomputable def loewnerLambda (Γ : ℝ) : ℝ :=
  Real.sqrt (1 + Γ ^ 2) + Γ
inductive SlabPol : Type where
  | TE
  | TM
  | circ
deriving DecidableEq, Repr
noncomputable def fPol (pol : SlabPol) (θ : ℝ) : ℝ :=
  match pol with
  | SlabPol.TE => Real.cos θ
  | SlabPol.TM => (Real.cos θ)⁻¹
  | SlabPol.circ => 1
noncomputable def weylMuEffRatio (u s : ℝ) : ℝ :=
  (1 - s ^ 2) * Real.tanh u / (u * (1 - s * Real.tanh u))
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
def transposedPolarizability6 (γ : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  J6Real * γᵀ * J6Real
def deltaSpin (eR eL αR αL : ℝ) : ℝ :=
  (eR - eL) - (αR - αL)
noncomputable def rayleighDrudeX (εinf ωp γ ω : ℝ) : ℝ :=
  ((εinf + 2) * ω ^ 2 - ωp ^ 2) / ((εinf + 2) * ω * γ)

theorem witness_gyrator_impedance :
    let Zg : Matrix (Fin 2) (Fin 2) ℝ := 1 + (1 : ℝ) • J2
    realSkewPart Zg ≠ 0 ∧ HasExactNetGamma Zg 1 := by
  sorry
theorem witness_ideal_isolator_operator :
    let Smat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; ((1 / Real.sqrt 2 : ℝ) : ℂ), 0]
    let S := matrixToCLM Smat
    let J := euclideanRealStructure 2
    S ≠ opTranspose J S ∧ HasBilinearNRBound J S 1 := by
  sorry
theorem witness_drude_medium_nonreciprocal :
    let εp := drudeEps 1 12 1 1 1 1 1
    let εm := drudeEps 1 12 1 1 1 1 (-1)
    let εpar := drudeEps 1 12 1 1 1 1 0
    let M := electricMedium (uniaxialGyroEps εp εm εpar) (1 : Matrix (Fin 3) (Fin 3) ℂ)
    0 < εp.im ∧ 0 < εm.im ∧ 0 < εpar.im ∧ nonrecTensor M ≠ 0 := by
  sorry
theorem transposedMedium_isPassive (M : Matrix (Fin 6) (Fin 6) ℂ)
    (hM : IsPassiveMatrix M) : IsPassiveMatrix (transposedMedium M) := by
  sorry
theorem nonrecTensor_transposedMedium (M : Matrix (Fin 6) (Fin 6) ℂ) :
    nonrecTensor (transposedMedium M) = -nonrecTensor M := by
  sorry
theorem gammaNR_transposedMedium (M : Matrix (Fin 6) (Fin 6) ℂ)
    (hM : IsPassiveMatrix M) :
    gammaNR (transposedMedium M) = gammaNR M := by
  sorry
theorem gammaNR_uniaxial_gyrotropic (εp εm εpar : ℂ) (μ : Matrix (Fin 3) (Fin 3) ℂ)
    (hμT : μᵀ = μ) (hμP : IsPassiveMatrix μ)
    (hp : 0 < εp.im) (hm : 0 < εm.im) (hpar : 0 ≤ εpar.im) :
    let ε := uniaxialGyroEps εp εm εpar
    let εxx := (εp + εm) / 2
    let εa := (εp - εm) / 2
    gammaNR (electricMedium ε μ) = ENNReal.ofReal (‖εp - εm‖ / (2 * Real.sqrt (εp.im * εm.im))) ∧
    ‖εp - εm‖ / (2 * Real.sqrt (εp.im * εm.im)) =
      ‖εa‖ / Real.sqrt (εxx.im ^ 2 - εa.im ^ 2) := by
  sorry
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
  sorry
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
  sorry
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
  sorry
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
  sorry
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
  sorry
theorem theorem1_drude_invariant (ε₀ εinf ωp γ ω ωc : ℝ)
    (hε₀ : 0 < ε₀) (hεinf : 1 ≤ εinf) (hωp : 0 < ωp) (hγ : 0 < γ) (hω : 0 < ω)
    (μ : Matrix (Fin 3) (Fin 3) ℂ) (hμT : μᵀ = μ) (hμP : IsPassiveMatrix μ) :
    let εp := drudeEps ε₀ εinf ωp γ ω ωc 1
    let εm := drudeEps ε₀ εinf ωp γ ω ωc (-1)
    let εpar := drudeEps ε₀ εinf ωp γ ω ωc 0
    0 < εp.im ∧ 0 < εm.im ∧ 0 < εpar.im ∧
    gammaNR (electricMedium (uniaxialGyroEps εp εm εpar) μ) = ENNReal.ofReal (|ωc| / γ) := by
  sorry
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
  sorry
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
  sorry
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
  sorry
theorem theorem1_circulator_constants :
    circConst 3 (Nat.zero_lt_succ 2) = Real.sqrt 3 ∧
    circConst 4 (Nat.zero_lt_succ 3) = 2 ∧
    circConst 6 (Nat.zero_lt_succ 5) = Real.sqrt 3 ∧
    ∀ (N : ℕ) (hN : 0 < N), 4 ∣ N → circConst N hN = 2 := by
  sorry
theorem theorem1_circulator_floor (N : ℕ) (hN : 3 ≤ N) (t : ℂ) (Γ : ℝ)
    (hS : HasBilinearNRBound (euclideanRealStructure N)
      (t • matrixToCLM (cyclicShift N)) Γ) :
    let cN := circConst N (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hN)
    (Γ = 0 → t = 0) ∧
    (0 < Γ →
      ‖t‖ ≤ (Real.sqrt (4 * Γ ^ 2 + cN ^ 2) - cN) / (2 * Γ) ∧
      1 - ‖t‖ ^ 2 ≥ cN * (Real.sqrt (4 * Γ ^ 2 + cN ^ 2) - cN) / (2 * Γ ^ 2)) := by
  sorry
theorem theorem1_circulator_attainment (N : ℕ) (hN : 3 ≤ N) (Γ : ℝ) (hΓ : 0 < Γ) :
    let cN := circConst N (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hN)
    let t := (Real.sqrt (4 * Γ ^ 2 + cN ^ 2) - cN) / (2 * Γ)
    let B := (1 : Matrix (Fin N) (Fin N) ℝ) - t • cyclicShiftReal N
    let Z := ((1 : Matrix (Fin N) (Fin N) ℝ) + t • cyclicShiftReal N) * B⁻¹
    0 < t ∧ t < 1 ∧ IsUnit B.det ∧
    HasExactNetGamma Z Γ ∧
    1 - t ^ 2 = cN * (Real.sqrt (4 * Γ ^ 2 + cN ^ 2) - cN) / (2 * Γ ^ 2) := by
  sorry
theorem theorem1_terminated_3port_circulator (t : ℂ) (Γ : ℝ) (hΓ : 0 < Γ)
    (hS : HasBilinearNRBound (euclideanRealStructure 3)
      (t • matrixToCLM (cyclicShift 3)) Γ) :
    let S3 := t • cyclicShift 3
    let S2 : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j => S3 i.castSucc j.castSucc
    S2 = !![0, 0; t, 0] ∧
    1 - ‖S2 1 0‖ ^ 2 ≥
      Real.sqrt 3 * (Real.sqrt (4 * Γ ^ 2 + 3) - Real.sqrt 3) / (2 * Γ ^ 2) := by
  sorry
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
  sorry
theorem scalar_kirchhoff_ceiling (α e Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hhyp : |Real.sqrt (1 - α) - Real.sqrt (1 - e)| ≤ Γ * Real.sqrt (α * e)) :
    |e - α| ≤ deltaMax Γ := by
  sorry
theorem theorem2_kirchhoff_ceiling
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : RealStructure H) (S : H →L[ℂ] H) (Γ : ℝ)
    (hA : HasBilinearNRBound J S Γ)
    (hE : HasBilinearNRBound J (opTranspose J S) Γ)
    (ξ : H) (hξ : ‖ξ‖ = 1) :
    |emissivity J S ξ - absorptivity S ξ| ≤ deltaMax Γ ∧
    deltaMax Γ < 1 := by
  sorry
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
  sorry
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
  sorry
theorem scalar_relative_contrast (α e Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hhyp : |Real.sqrt (1 - α) - Real.sqrt (1 - e)| ≤ Γ * Real.sqrt (α * e)) :
    |e - α| ≤ relCeiling Γ * (e + α) ∧
    (0 < e + α → |e - α| / (e + α) ≤ relCeiling Γ ∧ relCeiling Γ < 1) ∧
    (0 < α →
      (Real.sqrt (1 + Γ ^ 2) - Γ) ^ 2 ≤ e / α ∧
      e / α ≤ (Real.sqrt (1 + Γ ^ 2) + Γ) ^ 2) := by
  sorry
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
  sorry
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
  sorry
theorem theorem3_nonnormal_identity {n : ℕ} (χ : Matrix (Fin n) (Fin n) ℂ)
    (hχ : IsUnit χ.det) (hV : (imH χ).PosDef) :
    χ⁻¹ * imH χ * (χᴴ)⁻¹ = imH (-χ⁻¹) ∧
    (χᴴ)⁻¹ * imH χ * χ⁻¹ = imH (-χ⁻¹) ∧
    (imH (-χ⁻¹)).PosDef := by
  sorry
theorem theorem3_isolated_T_bound
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (T Tinv Wsqrt WinvSqrt : V →L[ℂ] V) (ζ : ℝ) (hζ : 0 ≤ ζ)
    (hInv : Tinv ∘L T = 1)
    (hWsa : ContinuousLinearMap.adjoint Wsqrt = Wsqrt)
    (hWrl : Wsqrt ∘L WinvSqrt = 1)
    (hWnorm : ‖WinvSqrt‖ ≤ Real.sqrt ζ)
    (hImNegInv : ∀ y : V, ‖Wsqrt y‖ ^ 2 ≤ (inner ℂ y ((-Tinv) y)).im) :
    ‖Wsqrt ∘L T‖ ≤ Real.sqrt ζ := by
  sorry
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
  sorry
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
  sorry
theorem theorem3_operator_passivity
    {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [CompleteSpace V₂]
    (U₁₂ : V₂ →L[ℂ] V₁) (U₂₂ : V₂ →L[ℂ] V₂)
    (hPass : ∀ v : V₂, ‖U₁₂ v‖ ^ 2 + ‖U₂₂ v‖ ^ 2 ≤ (inner ℂ v (U₂₂ v)).im) :
    ∀ v : V₂, ‖v‖ = 1 → ‖U₁₂ v‖ ^ 2 + ‖U₂₂ v‖ ^ 2 ≤ ‖U₂₂ v‖ := by
  sorry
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
  sorry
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
  sorry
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
  sorry
theorem theorem3_hilbert_resolvent_identity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : RealStructure H) (G₀ χ G : H →L[ℂ] H)
    (hG₀ : opTranspose J G₀ = G₀)
    (hR : G ∘L (1 - χ ∘L G₀) = G₀) :
    G - opTranspose J G = G ∘L (χ - opTranspose J χ) ∘L opTranspose J G := by
  sorry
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
  sorry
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
  sorry
theorem theorem3_resolvent_identity {n : ℕ}
    (G₀ χ G : Matrix (Fin n) (Fin n) ℂ)
    (hG₀ : G₀ᵀ = G₀)
    (hL : (1 - G₀ * χ) * G = G₀)
    (hR : Gᵀ * (1 - χᵀ * G₀) = G₀) :
    G - Gᵀ = G * (χ - χᵀ) * Gᵀ := by
  sorry
theorem theorem3_block_green_passivity {n : ℕ}
    (G₀ χ G : Matrix (Fin n) (Fin n) ℂ)
    (hR : G * (1 - χ * G₀) = G₀)
    (hG₀Pass : (imH G₀).PosSemidef) :
    imH G = (1 + G * χ) * imH G₀ * (1 + G * χ)ᴴ + G * imH χ * Gᴴ ∧
    (imH G - G * imH χ * Gᴴ).PosSemidef := by
  sorry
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
  sorry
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
  sorry
theorem elem_one_sub_sq_le_two_abs_log (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 - u ^ 2 ≤ 2 * |Real.log u| := by
  sorry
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
  sorry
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
  sorry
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
  sorry
theorem theorem4_weyl_tm_mu_eff (u s : ℝ) (hu : 0 < u) (hs : |s| < 1) :
    weylMuEffRatio u s ≤ Real.tanh (u / 2) / (u / 2) ∧
    weylMuEffRatio u (-s) ≤ Real.tanh (u / 2) / (u / 2) ∧
    Real.tanh (u / 2) / (u / 2) < 1 := by
  sorry
theorem theorem4_hall_pole_divergence (cH cLoss ω im_xx im_a : ℝ)
    (hcH : 0 < cH) (hcLoss : 0 < cLoss) (hω : 0 < ω)
    (hxx : 0 < im_xx) (hxx_le : im_xx ≤ cLoss * ω) (ha : |im_a| < im_xx) :
    (cH / ω) / Real.sqrt (im_xx ^ 2 - im_a ^ 2) ≥ (cH / cLoss) / ω ^ 2 := by
  sorry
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
  sorry
theorem theorem4_static_tellegen_cancellation
    (γe γm γeh γhe : Matrix (Fin 3) (Fin 3) ℝ) (e_hat h_hat : Fin 3 → ℝ) :
    let v : Fin 6 → ℝ := ![e_hat 0, e_hat 1, e_hat 2, h_hat 0, h_hat 1, h_hat 2]
    let γ6 := staticPolarizability6 γe γm γeh γhe
    dotProduct v (γ6.mulVec v) + dotProduct v ((transposedPolarizability6 γ6).mulVec v) =
      2 * (dotProduct e_hat (γe.mulVec e_hat) + dotProduct h_hat (γm.mulVec h_hat)) := by
  sorry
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
  sorry
theorem hilbert_schmidt_adjoint_norm_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (b : HilbertBasis ℕ ℂ H)
    (hHS1 : Summable (fun ν => ‖T (b ν)‖ ^ 2))
    (hHS2 : Summable (fun ν => ‖ContinuousLinearMap.adjoint T (b ν)‖ ^ 2)) :
    ∑' ν, ‖T (b ν)‖ ^ 2 = ∑' ν, ‖ContinuousLinearMap.adjoint T (b ν)‖ ^ 2 := by
  sorry
theorem theorem5_trace_balance
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (b : HilbertBasis ℕ ℂ H)
    (hHS1 : Summable (fun ν => ‖T (b ν)‖ ^ 2))
    (hHS2 : Summable (fun ν => ‖ContinuousLinearMap.adjoint T (b ν)‖ ^ 2))
    (hSumA : Summable (fun ν => 1 - ‖((1 : H →L[ℂ] H) + T) (b ν)‖ ^ 2))
    (hSumE : Summable (fun ν => 1 - ‖ContinuousLinearMap.adjoint ((1 : H →L[ℂ] H) + T) (b ν)‖ ^ 2)) :
    ∑' ν, (1 - ‖((1 : H →L[ℂ] H) + T) (b ν)‖ ^ 2) =
      ∑' ν, (1 - ‖ContinuousLinearMap.adjoint ((1 : H →L[ℂ] H) + T) (b ν)‖ ^ 2) := by
  sorry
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
  sorry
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
  sorry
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
  sorry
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
  sorry
theorem theorem5_chiral_spin_cross_section
    (Γ σ_emR σ_emL σ_absR σ_absL : ℝ) (hΓ : 0 ≤ Γ)
    (hR : |σ_emR - σ_absR| ≤ relCeiling Γ * (σ_emR + σ_absR))
    (hL : |σ_emL - σ_absL| ≤ relCeiling Γ * (σ_emL + σ_absL)) :
    (Γ = 0 → deltaSpin σ_emR σ_emL σ_absR σ_absL = 0) ∧
    |deltaSpin σ_emR σ_emL σ_absR σ_absL| ≤
      relCeiling Γ * (σ_emR + σ_emL + σ_absR + σ_absL) := by
  sorry

end NonreciprocalMaxwell

end
