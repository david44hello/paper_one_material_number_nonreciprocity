# One Material Number Limits Optical Isolators and Violations of Kirchhoff's (1860) Radiation Law in Linear Passive Bodies of Any Shape

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/BZWVV.KLGGM  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25746903  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25746902

## Abstract

Magnetized semiconductors and magneto-optical garnets break Lorentz reciprocity. That makes optical isolators possible, and it lets a hot body emit into a channel more, or less, than it absorbs from it, against Kirchhoff's law of thermal radiation. We prove that one number limits both effects for every bounded three-dimensional body made of local, linear, time-invariant, passive material, whatever its shape and whatever passive reciprocal surroundings it has. This number Γ is the largest pointwise ratio of nonreciprocity to loss in the material; for a magnetized Drude semiconductor it is the electron mobility times the magnetic field, at every frequency. Kirchhoff's law: in every channel of a body at uniform temperature, the emissivity e and the absorptivity α satisfy |e − α| ≤ Δ_max(Γ) < 1 with an explicit function Δ_max, for example Δ_max(1) = √(10√5 − 22) ≈ 0.60, and |e − α| ≤ Γ(1 + Γ^2)^(-1/2)(e + α). Ideal passive networks attain the ceiling Δ_max, and computed slabs with the Drude parameters of InAs, magnetized along the incident light, reach 96.8 to 99.99 percent of it for Γ from 0.1 to 5. Isolators and circulators: an ideal two-port isolator loses at least the fraction 1/(1 + Γ^2) of the forward power, whereas an ideal symmetric circulator with N ≥ 3 ports, matched and without leakage, loses at least an explicit fraction that decays only like c_N/Γ, with c_3 = √3 and c_4 = 2. Ideal passive networks attain both floors. Leakage between the ports can lower the constant c_N but not the order 1/Γ. Near-field heat transfer: we extend the known singular-value bound to nonreciprocal bodies. For two bodies in vacuum, the difference between the two directions of heat transfer is at most their coupling to the far field, and the circulating heat current that a third, nonreciprocal body drives between two reciprocal ones is bounded by its Γ and its coupling to both. Broadband limits: for causal materials with standard regularity at low and high frequency, the violation of Kirchhoff's law integrated over all wavelengths is bounded by the thickness of a slab on a mirror, or by the static polarizability of a body. Torque: a rotationally symmetric body radiates, in each pair of azimuthal orders ±m, angular momentum at a rate of at most (m/ω) Γ(1 + Γ^2)^(-1/2) times the power radiated in that pair, and for m = 1 a magnetized Drude sphere at a suitable frequency approaches equality as its radius tends to zero. Published measurements on InAs emitters and garnet devices are consistent with the bounds.

## Lean 4 Source (Partial)

Lean 4 source: https://github.com/david44hello/paper_one_material_number_nonreciprocity/tree/main/lean (checked with lake comparator and nanoda 0.4.32).

Theorem numbers as in version 1 of the paper.

This formalization is partial: 59 exported declarations (`45` proved directly and `14` conditional declarations proved given explicit typed hypotheses) formalize algebraic and Hilbert-space operator cores of Theorems 1–5 and Remark 2 using only Lean's three standard axioms. The 14 conditional declarations assume classical continuum Maxwell, nodal-conservation, and causal sum-rule identities together with 10 openly disclosed steps of this paper's own proof; Remark 1, converses of Theorems 1(1)/2(1), circular achiral Theorem 4(2), symmetric Remark 2, and continuum PDE/asymptotic derivations remain open. See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact scope, hypotheses, and verification commands.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_one_material_number_nonreciprocity/

## Contents

- `paper/one_material_number_nonreciprocity_v1.pdf`: the paper (v1, 29 pages).
- `paper/one_material_number_nonreciprocity_v1.tex`: its LaTeX source.
- `paper/fig1_kirchhoff_and_isolators.pdf, paper/fig2_3d_rht_multibody.pdf, paper/fig3_broadband_causal_sumrules.pdf, paper/fig4_torque_and_chiral_spin.pdf`: the figures.
- `lean/`: partial verified Lean 4 formalization (`lean/README.md`, `lean/WHAT_TO_READ.md`).
- `LICENSE`: licensing terms.
- `timestamps/`: independent RFC 3161 and OpenTimestamps cryptographic proofs.
- `SHA256SUMS`: checksums of the repository files.

## License

- The paper (`paper/`) and Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_one_material_number_nonreciprocity/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_one_material_number_nonreciprocity/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 09:15:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982142** (`2026-12-29 09:42:40 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_one_material_number_nonreciprocity/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_one_material_number_nonreciprocity/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (28 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 13:54:29 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-29 13:54 UTC` (pending confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
