<!-- LIVE-LINKS-START -->
**Machine-checked in Lean 4 (v4.37.1), checked by nanoda 0.4.32 and Comparator.**

59 exported declarations (56 theorem declarations covering algebraic and Hilbert-space cores of Theorems 1–5 and Remark 2, plus 3 concrete non-vacuous witnesses) compile with no custom axioms and no `sorry` in proof modules, using Lean's three standard axioms together with explicit typed hypotheses on conditional declarations. Fourteen declarations (marked `PROVED GIVEN` in `CLAIM_MAP.tsv`, including `theorem3_vmr_singular_value_ceiling`, `theorem4_spherical_wave_truncation`, `theorem3_three_body_and_remark2`, `theorem5_axisymmetric_torque_ceiling`, `theorem5_axisymmetric_torque_operator`, and `theorem5_chiral_spin_cross_section`) assume classical continuum Maxwell PDE identities (Monk 2003 Thm. 3.31; Kong 1972; Asadchy et al. 2020), many-body Rytov–Landauer nodal conservation (Zhu–Guo–Fan 2018; Guo–Fan 2020), causal sum rules (Rozanov 2000; Purcell 1969; Sohl–Gustafsson–Kristensson 2007), or steps of this paper's own proof that remain outside Lean: Appendix B.2's $H(\mathrm{curl})$ lateral-boundary Bloch derivation, Appendix A.3 Step 1 VMR factorization/passivity/operator bounds (`hM₁`/`hM₂`, `hFac`, `hPass`) and compact-operator SVD hypotheses (`hSchmidt`/`huNorm`/`hSumVMR`), Appendix A.4's oblique-angle $f_{\mathrm{pol}}(\theta)$ Rozanov integral, static-permeability bounds $\mu_{s,\mathrm{eff}} \le \mu_s$, forward-amplitude reciprocity $\widetilde{f} = f_{\mathrm{rev}}$ and low-frequency dipole expansions, infinite-dimensional Hilbert-space transpose invariance (`hNRAT`/`hNRBT`/`hNRCT` in Appendix B.1), three-body block extraction (`hBlock`, diagonal `hPassA`/`hPassB`), `[S, J_z] = 0` azimuthal trace balance (`hTrace`), uniform-`Γ̄` pointwise contrast (`hKirch`/`hRel`; `relCeiling` monotonicity not proved), multi-channel/extinction passivity (`hPass`), `hPosAE` in Theorem 4, and Theorem 5(2) per-helicity cross-section bounds (`hR`/`hL`). Additional declarations formalize abstract or algebraic cores of Theorems 2(4), 3(1), 4(1)–(2), and 5(1)–(2) (see table below); Remark 1 (symmetric circulators with leakage, Eq. (3.9)), the converses in Theorems 1(1) and 2(1), the circular achiral variant of Theorem 4(2), and the symmetric $A \leftrightarrow B$ inequality of Remark 2 are not formalized.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 (`v4.37.1`) | All 59 exported declarations compile cleanly with no `sorry` and no custom axioms | PASS |
| `nanoda 0.4.32` | Independent Lean 4 kernel type-checks the compiled proof environment | PASS |
| Comparator | All 59 proved declarations match their stated Lean declarations in `RegistryChallenge.lean` (Comparator checks Lean declarations, not the PDF prose) | PASS |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_one_material_number_nonreciprocity/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# NonreciprocalMaxwell — Lean 4 Formalization

Machine-checked Lean 4 (`v4.37.1`, Mathlib `v4.37.1`) formalization of algebraic and operator-theoretic cores of Theorems 1–5 and Remark 2 of *One Material Number Limits Optical Isolators and Violations of Kirchhoff's (1860) Radiation Law in Linear Passive Bodies of Any Shape* (version 1).

Comments and summaries in this repository are short orientation notes; **what is proved is the Lean statement** in each theorem declaration. See [WHAT_TO_READ.md](WHAT_TO_READ.md) for a guided tour and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the full declaration-by-declaration mapping.

## Scope & External Hypotheses

- **Axioms:** All 59 exported declarations in `NonreciprocalMaxwell.Paper.Statements` are audited by [PrintAxioms.lean](PrintAxioms.lean) and depend only on Lean's three standard axioms, with no custom axioms and no `sorry` in proof modules.
- **Explicit typed hypotheses (`PROVED GIVEN`) — not proved in this formalization:**
  - *Continuum 3D weak $H(\mathrm{curl}; B_R)$ Maxwell PDE identities (not formalized in Lean):* Full-domain complex Poynting energy conservation and bianisotropic Lorentz volume reciprocity on $B_R$ (Monk 2003, Thm. 3.31; Kong 1972; Asadchy et al. 2020) and the transposed-medium identity $S(\widetilde{\mathcal{M}}) = S(\mathcal{M})^T$ in `theorem1_bilinear_from_poynting_lorentz` and `theorem1_dual_bilinear_bound`; full-cell sectorwise Poynting and cross-sector Bloch Lorentz identities (including Appendix B.2's lateral-boundary $H(\mathrm{curl})$ derivation of this paper's own proof) in `theorem1_paired_bloch_from_poynting_lorentz`. Across these three theorems, Lean proves restriction from $B_R$ (or the unit cell) to $\Omega_{\mathrm{NR}}$ and Cauchy–Schwarz, plus finite-matrix transpose invariance $\Gamma_{\mathrm{NR}}(\widetilde{\mathcal{M}}) = \Gamma_{\mathrm{NR}}(\mathcal{M})$ in the dual bound and the standalone scalar identity $e^{i\theta}e^{-i\theta}=1$ in the paired-Bloch statement.
  - *Many-body Rytov–Landauer nodal conservation (cited):* Zhu–Guo–Fan (2018) and Guo–Fan (2020) in `theorem3_two_body_enclosure`.
  - *Hilbert-space 3-body transpose invariance (step of this paper's own proof):* `theorem3_hilbert_three_body_and_remark2` proves the infinite-dimensional Hilbert-space three-body bound and one direction of Remark 2 assuming `hBlock`, diagonal `hPassA`/`hPassB`, invertible square roots `SA`/`SB`/`SC`, Hilbert-space transpose invariance (`hNRAT`/`hNRBT`/`hNRCT`, Appendix B.1), Hilbert–Schmidt summability (`hHS_BA`, `hHS_AB`, `hHS_CA`, `hHS_CB`), and `SAᵀ = SA`, `SBᵀ = SB` for Eqs. (5.5)–(5.6) (even at `ΓA = ΓB = 0`); the finite-matrix version (`theorem3_three_body_and_remark2`) derives transpose invariance internally via `gammaNR_transposedMedium`-style matrix algebra and assumes `hBlock`, diagonal-block passivity `hPassA`/`hPassB` (only global unblocked passivity is proved in `theorem3_block_green_passivity`), and `VAᵀ = VA`, `VBᵀ = VB` in Eqs. (5.5)–(5.6) (even at `ΓA = ΓB = 0`).
  - *Causal complex-analytic sum rules and static/low-frequency inputs (not formalized in Lean):* Rozanov's (2000) reflection sum rule (including Appendix A.4's oblique-angle $f_{\mathrm{pol}}(\theta)$ contour integral of this paper's own proof) in `theorem4_rozanov_gyrotropic_linear` and `theorem4_rozanov_gyrotropic_circular`, and the Purcell (1969) / Sohl–Gustafsson–Kristensson (2007) causal integrated-extinction sum rule in `theorem4_purcell_gyrotropic`, together with assumed uniform-`Γ̄` contrast (`hKirch`/`hRel`), passivity (`hPass`), and `hPosAE` (plus integrability/measurability). Lean assumes $\mu_{s,\mathrm{eff}}(\pm\theta) \le \mu_s$ (proving an algebraic bound on the given Weyl TM formula in `theorem4_weyl_tm_mu_eff`), proves the paired product $P = r_+ r_-$, derives spherical-wave truncation convergence from continuous linear solution maps `Sol`/`D`, VSW convergence, and assumed `hPoynting_seq`/`hRel` (`theorem4_spherical_wave_truncation`), proves the single-vector transposed low-frequency limit $v^T (J_6 (\gamma^{\mathrm{stat}})^T J_6) v$ from assumed reciprocity $\widetilde{f} = f_{\mathrm{rev}}$ and low-frequency dipole expansions (`hLowFreq`/`hLowFreqRev`), and proves exact static Tellegen cancellation.
- **Not formalized in this package:** Remark 1 (symmetric circulators with leakage, Eq. (3.9)), the converses of Theorems 1(1) (Eq. (3.3)) and 2(1) (`arsech`/`arsinh`), the full $k_0, V, R$ asymptotic expansion of Theorem 2(4), the $G_0$ / $\tau_{2\to 1} = 4\sum s_n^2$ / reverse-$\tau_{1\to 2}$ identification of Theorem 3(1), the symmetric $A \leftrightarrow B$ inequality of Remark 2, the Drude static Eq. (6.1) derivation and circular achiral variant of Theorem 4, and the $k_0 R \to 0$ Rayleigh sphere expansion of Theorem 5(1).
- **Representation and attainment scope:**
  - `theorem1_isolator_attainment`, `theorem1_circulator_attainment`, and `theorem2_kirchhoff_attainment` prove exact attainment at the real passive network level (`Z_g`, `Q`, `D`, and inverse-Cayley `Z = (I_N + t P_N)(I_N - t P_N)^{-1}`).
  - `theorem3_hilbert_resolvent_identity`, `theorem3_hilbert_block_green_passivity`, and `theorem3_hilbert_three_body_and_remark2` prove the Hilbert-space resolvent/passivity steps and one direction of the 3-body/Remark 2 bound (assuming `hBlock`, `hPassA`/`hPassB`, invertible square roots, and `hNRAT`/`hNRBT`/`hNRCT`), alongside the finite-dimensional block-matrix versions (`theorem3_resolvent_identity`, `theorem3_block_green_passivity`, `remark2_loewner_sandwich`, `theorem3_three_body_and_remark2`).
  - `theorem5_rayleigh_drude_sphere_attainment` proves that the algebraic Clausius–Mossotti ratio `|ePlus - eMinus| / (ePlus + eMinus)` equals `relCeiling Γ` at the unique Fröhlich root `ω_star > 0` (the $k_0 R \to 0$ sphere expansion is not formalized).
- **Non-vacuity witnesses:** [NonreciprocalMaxwell/Inputs/Witness.lean](NonreciprocalMaxwell/Inputs/Witness.lean) gives concrete nonreciprocal witnesses for `HasExactNetGamma`, `HasBilinearNRBound`, and a magnetized Drude $6 \times 6$ tensor with lossless $\mu = 1$, positive `εp.im`, `εm.im`, `εpar.im`, and `nonrecTensor M ≠ 0` (not for the PDE or sum-rule hypotheses of the conditional theorems).

## Summary of Main Formalized Results

| Paper Result (v1) | Key Lean Declarations | Status |
|---|---|---|
| Theorem 1(1) | `transposedMedium_isPassive`, `nonrecTensor_transposedMedium`, `theorem1_bilinear_from_poynting_lorentz`, `theorem1_dual_bilinear_bound`, `theorem1_douglas_factorization`, `theorem1_paired_bloch_from_poynting_lorentz`, `theorem1_paired_bloch_slab` | `PROVED GIVEN` (full-domain PDE volume identities) / `PROVED` (Section 2 transposition lemmas, restriction to `Ω_NR`, forward Douglas factorization assuming square roots `A, E`, Bloch pairing) |
| Theorem 1(2) | `gammaNR_transposedMedium`, `gammaNR_uniaxial_gyrotropic`, `theorem1_drude_invariant`, `theorem1_garnet_fom` | `PROVED` |
| Theorem 1(3) | `theorem1_two_port_isolator`, `theorem1_isolator_attainment`, `theorem1_circulator_constants`, `theorem1_circulator_floor`, `theorem1_circulator_attainment`, `theorem1_terminated_3port_circulator` | `PROVED` |
| Remark 1 | — | Not formalized |
| Theorem 2(1)–(4) | `theorem2_hyperbolic_law`, `theorem2_kirchhoff_ceiling`, `theorem2_deltaMax_properties`, `theorem2_kirchhoff_attainment`, `theorem2_relative_contrast`, `theorem2_subwavelength_dichotomy` | Theorem 2(1)–(3) `PROVED` (one-way `arsech` bound); Theorem 2(4) algebraic `3×3` polarizability identities only |
| Theorem 3(1) | `theorem3_nonnormal_identity`, `theorem3_isolated_T_bound`, `theorem3_full_U_passivity`, `theorem3_block_factorization`, `theorem3_vmr_singular_value_ceiling`, `theorem3_drude_zeta_dichotomy` | Supporting operator identities and Drude `ζ_±` formula `PROVED`; abstract one-direction singular-value ceiling `PROVED GIVEN` unlinked `hM₁`/`hM₂`, `hFac`, `hPass`, `hSchmidt`, `huNorm`, `hSumVMR` (`G_0` identification and reverse `τ_{1→2}` link not formalized) |
| Theorem 3(2) | `theorem3_two_body_enclosure` | `PROVED GIVEN` (nodal conservation) |
| Theorem 3(3) & Remark 2 | `theorem3_hilbert_resolvent_identity`, `theorem3_hilbert_block_green_passivity`, `theorem3_hilbert_three_body_and_remark2`, `theorem3_resolvent_identity`, `theorem3_block_green_passivity`, `remark2_loewner_sandwich`, `theorem3_three_body_and_remark2` | Resolvent, global passivity, and Loewner sandwich `PROVED`; finite-matrix 3-body/Remark 2 (one direction) `PROVED GIVEN` `hBlock`/diagonal `hPass`; Hilbert version `PROVED GIVEN` additionally assuming transpose invariance (`hNRAT`/`hNRBT`/`hNRCT`), Hilbert–Schmidt summability (`hHS_BA`, `hHS_AB`, `hHS_CA`, `hHS_CB`), and invertible square roots (plus `VAᵀ = VA, VBᵀ = VB` / `SAᵀ = SA, SBᵀ = SB` in Eqs. (5.5)–(5.6), even at `ΓA = ΓB = 0`) |
| Theorem 4(1)–(2) | `theorem4_rozanov_gyrotropic_linear`, `theorem4_faraday_paired_product`, `theorem4_rozanov_gyrotropic_circular`, `theorem4_weyl_tm_mu_eff`, `theorem4_hall_pole_divergence`, `theorem4_spherical_wave_truncation`, `theorem4_static_tellegen_cancellation`, `theorem4_purcell_gyrotropic` | `PROVED GIVEN` Rozanov/Purcell–SGK sum rules, `μ_{s,eff} ≤ μ_s`, reciprocity/low-frequency expansions, Poynting identities, uniform-`Γ̄` `hKirch`/`hRel`, `hPass`, `hPosAE` / `PROVED` algebraic cores (Weyl formula bound, scalar Hall-pole inequality, paired product, Tellegen cancellation) |
| Theorem 5(1)–(2) | `hilbert_schmidt_adjoint_norm_eq`, `theorem5_trace_balance`, `theorem5_axisymmetric_torque_ceiling`, `theorem5_axisymmetric_torque_operator`, `theorem5_rayleigh_drude_sphere_attainment`, `theorem5_chiral_spin_kirchhoff`, `theorem5_chiral_spin_cross_section` | Trace balance and chiral channel ceiling `PROVED`; axisymmetric channel/operator ceilings `PROVED GIVEN` `hTrace` (and `\|α_p ν - e_m ν\| ≤ deltaMax Γ` in the channel decoupled bound); Rayleigh Clausius–Mossotti ratio algebra; scalar triangle-inequality cross-section step `PROVED GIVEN` assumed per-helicity cross-section bounds `hR`, `hL` (unlinked to `theorem4_spherical_wave_truncation`) |

## Reproducing Verification

```bash
./scripts/check.sh
```

Or run the individual steps:

```bash
lake build NonreciprocalMaxwell RegistrySolution
lake env lean PrintAxioms.lean
python3 scripts/audit.py
lake --no-cache comparator
```

## License

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).
