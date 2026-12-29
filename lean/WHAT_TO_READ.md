# What to Read

This guide explains where to inspect the machine-checked definitions, theorem statements, non-vacuous witnesses, and proof modules in this Lean 4 (`v4.37.1`) formalization of algebraic and operator-theoretic cores of *One Material Number Limits Optical Isolators and Violations of Kirchhoff's (1860) Radiation Law in Linear Passive Bodies of Any Shape* (version 1).

Theorem, remark, and equation numbers follow version 1 of the paper. Comments and prose summaries in this repository are short reading aids; **what is proved is the Lean statement** in each theorem declaration, together with its exact hypotheses and definitions.

## What Is Formalized vs. What Lies Outside Lean

- **In Lean (59 exported declarations = 56 theorem declarations + 3 concrete witnesses; Lean's three standard axioms, no custom axioms, no `sorry` in proof modules):** 14 conditional declarations are marked `PROVED GIVEN` in `CLAIM_MAP.tsv` (including `theorem3_vmr_singular_value_ceiling`, `theorem4_spherical_wave_truncation`, `theorem3_three_body_and_remark2`, `theorem5_axisymmetric_torque_ceiling`, `theorem5_axisymmetric_torque_operator`, and `theorem5_chiral_spin_cross_section`), and additional declarations formalize abstract or algebraic cores of Theorems 2(4), 3(1), 4(1)–(2), and 5(1)–(2): singular-safe pointwise invariants, forward Douglas contraction factorization assuming square roots `A, E`, isolator/circulator network floors and exact passive-network attainments, universal Kirchhoff ceilings and one-way hyperbolic-distance bounds, abstract one-direction nonreciprocal singular-value ceiling (`theorem3_vmr_singular_value_ceiling`, assuming unlinked `hM₁`/`hM₂`, `hFac`, `hPass`, `hSchmidt`, `huNorm`, `hSumVMR`) and Drude `ζ_±` formulas, Hilbert-space and finite-matrix global Green's-operator resolvent/passivity steps and one direction of the three-body/Remark 2 bound (assuming `hBlock`, diagonal `hPassA`/`hPassB`, Hilbert–Schmidt summability `hHS_BA`/`hHS_AB`/`hHS_CA`/`hHS_CB`, and `VAᵀ = VA, VBᵀ = VB` / `SAᵀ = SA, SBᵀ = SB` in Eqs. (5.5)–(5.6)), paired Faraday product, Weyl formula bound, scalar Hall-pole inequality, static Tellegen cancellation, spherical-wave truncation convergence from continuous linear solution maps and assumed Poynting identities, axisymmetric torque ceilings (assuming `hTrace` in both channel and operator versions, plus `|α_p ν - e_m ν| ≤ deltaMax Γ` in the channel decoupled bound), the algebraic Clausius–Mossotti ratio equality at the unique Fröhlich root, chiral spin-resolved channel Kirchhoff ceilings, and the scalar cross-section step (`theorem5_chiral_spin_cross_section`, assuming `hR`, `hL`).
- **Not formalized in Lean (supplied as explicit typed hypotheses on conditional declarations, or omitted):**
  - Continuum 3D weak $H(\mathrm{curl}; B_R)$ Maxwell PDE well-posedness, Green's curl identity on Lipschitz domains, and the derivation of the full-domain Poynting passivity, bianisotropic Lorentz volume identity, and paired-Bloch cross-sector volume identity (Monk 2003, Thm. 3.31; Kong 1972; Asadchy et al. 2020; plus Appendix B.2's lateral-boundary Bloch derivation of this paper's own proof). In Lean, restriction from $B_R$ (or the unit cell) to $\Omega_{\mathrm{NR}}$, finite-matrix transpose invariance of $\Gamma_{\mathrm{NR}}$, and the standalone scalar identity $e^{i\theta}e^{-i\theta}=1$ are proved.
  - Many-body Rytov–Landauer nodal conservation (Zhu–Guo–Fan 2018; Guo–Fan 2020) in `theorem3_two_body_enclosure`.
  - Infinite-dimensional Hilbert-space transpose invariance (`hNRAT`/`hNRBT`/`hNRCT`, Appendix B.1 of this paper's own proof) in `theorem3_hilbert_three_body_and_remark2`.
  - Upper-half-plane complex-analytic Herglotz/Blaschke and Cauchy contour-integral causal sum rules of Rozanov (2000) (including Appendix A.4's oblique-angle $f_{\mathrm{pol}}(\theta)$ extension of this paper's own proof) and Purcell (1969) / Sohl–Gustafsson–Kristensson (2007), together with the assumed static-permeability bounds $\mu_{s,\mathrm{eff}} \le \mu_s$, forward-amplitude reciprocity $\widetilde{f} = f_{\mathrm{rev}}$, low-frequency dipole expansions (`hLowFreq`/`hLowFreqRev`), uniform-`Γ̄` `hKirch`/`hRel`, `hPass`, `hPosAE`, and integrability/measurability in `theorem4_rozanov_gyrotropic_linear`, `theorem4_rozanov_gyrotropic_circular`, and `theorem4_purcell_gyrotropic`.
  - Omitted from this package: Remark 1 (symmetric circulators with leakage, Eq. (3.9)), the converses in Theorems 1(1) and 2(1), the full $k_0, V, R$ asymptotic expansion of Theorem 2(4), the $G_0$ / $\tau_{2\to 1} = 4\sum s_n^2$ / reverse-$\tau_{1\to 2}$ link of Theorem 3(1), the symmetric $A \leftrightarrow B$ inequality of Remark 2, the circular achiral variant of Theorem 4(2), and the $k_0 R \to 0$ Rayleigh sphere expansion of Theorem 5(1).

## Recommended Reading Order

1. **Shared mathematical definitions:** [NonreciprocalMaxwell/Defs.lean](NonreciprocalMaxwell/Defs.lean)
   Defines the complex Hilbert-space time-reversal structure (`RealStructure`, `bilForm`, `opTranspose`, `opTransposeRect`, `hsNormSq`, `hsNorm`, `absorptivity`, `emissivity`, `HasBilinearNRBound`), local bianisotropic constitutive tensors (`J6`, `imH`, `reH`, `nonrecTensor`, `transposedMedium`, `IsPassiveMatrix`, `dissipQuad`, `SatisfiesPointwiseGamma`, `gammaNR`, `electricMedium`, `uniaxialGyroEps`, `drudeEps`, `garnetEps`), passive real impedance networks (`SatisfiesNetGamma`, `HasExactNetGamma`, `J2`, `hybridQ`, `cyclicShift`, `circConst`), hyperbolic and Kirchhoff ceiling functions (`sech`, `arsinh`, `arsech`, `pStar`, `deltaMax`, `relCeiling`), near-field RHT invariants (`vmrChannelBound`, `drudeZeta`, `loewnerLambda`), and broadband/torque definitions (`SlabPol`, `fPol`, `weylMuEffRatio`, `staticPolarizability6`, `transposedPolarizability6`, `deltaSpin`, `rayleighDrudeX`).

2. **Paper-to-Lean map:** [CLAIM_MAP.tsv](CLAIM_MAP.tsv)
   Lists every exported declaration, its version-1 paper label, whether it is `PROVED` or `PROVED GIVEN` explicit typed hypotheses, and exact scope notes.

3. **Authoritative statement index & challenge file:**
   - [NonreciprocalMaxwell/Paper/Statements.lean](NonreciprocalMaxwell/Paper/Statements.lean) exports all 59 declarations (56 theorems + 3 witnesses) in paper order.
   - [RegistryChallenge.lean](RegistryChallenge.lean) provides the self-contained Lean declaration file checked against [RegistrySolution.lean](RegistrySolution.lean) by `lake comparator`.

4. **Concrete non-vacuous witnesses:** [NonreciprocalMaxwell/Inputs/Witness.lean](NonreciprocalMaxwell/Inputs/Witness.lean)
   Proves `HasExactNetGamma`, `HasBilinearNRBound`, and positive `εp.im`, `εm.im`, `εpar.im` with `nonrecTensor M ≠ 0` for a magnetized Drude $6 \times 6$ tensor with lossless $\mu = 1$ (not the PDE or sum-rule hypotheses of the conditional theorems).

5. **Proof modules (by theorem):**
   - **Theorem 1:** [NonreciprocalMaxwell/Proofs/Theorem1Core.lean](NonreciprocalMaxwell/Proofs/Theorem1Core.lean), [NonreciprocalMaxwell/Proofs/Theorem1Devices.lean](NonreciprocalMaxwell/Proofs/Theorem1Devices.lean), [NonreciprocalMaxwell/Proofs/Theorem1Master.lean](NonreciprocalMaxwell/Proofs/Theorem1Master.lean)
   - **Theorem 2:** [NonreciprocalMaxwell/Proofs/Theorem2Kirchhoff.lean](NonreciprocalMaxwell/Proofs/Theorem2Kirchhoff.lean)
   - **Theorem 3 & Remark 2:** [NonreciprocalMaxwell/Proofs/Theorem3VMR.lean](NonreciprocalMaxwell/Proofs/Theorem3VMR.lean), [NonreciprocalMaxwell/Proofs/Theorem3ThreeBody.lean](NonreciprocalMaxwell/Proofs/Theorem3ThreeBody.lean), [NonreciprocalMaxwell/Proofs/Theorem3RHT.lean](NonreciprocalMaxwell/Proofs/Theorem3RHT.lean)
   - **Theorem 4:** [NonreciprocalMaxwell/Proofs/Theorem4Broadband.lean](NonreciprocalMaxwell/Proofs/Theorem4Broadband.lean)
   - **Theorem 5:** [NonreciprocalMaxwell/Proofs/Theorem5Torque.lean](NonreciprocalMaxwell/Proofs/Theorem5Torque.lean)
   - **Hilbert-space & operator bridges (Theorems 1 & 3):** [NonreciprocalMaxwell/Proofs/BridgeLemmas.lean](NonreciprocalMaxwell/Proofs/BridgeLemmas.lean)

6. **Verification & axiom audit:**
   - [PrintAxioms.lean](PrintAxioms.lean) audits all 59 exported declarations (Lean's three standard axioms only).
   - [scripts/check.sh](scripts/check.sh) and [scripts/audit.py](scripts/audit.py) run the full build, source/axiom audit, and `lake comparator`.
