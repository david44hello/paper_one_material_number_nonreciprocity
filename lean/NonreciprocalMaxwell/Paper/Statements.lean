-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NonreciprocalMaxwell.Defs
public import NonreciprocalMaxwell.Inputs.Witness
public import NonreciprocalMaxwell.Proofs.Theorem1Master
public import NonreciprocalMaxwell.Proofs.Theorem2Kirchhoff
public import NonreciprocalMaxwell.Proofs.Theorem3RHT
public import NonreciprocalMaxwell.Proofs.Theorem4Broadband
public import NonreciprocalMaxwell.Proofs.Theorem5Torque
public import NonreciprocalMaxwell.Proofs.BridgeLemmas

/-!
# Paper Statements Map (`NonreciprocalMaxwell.Paper.Statements`)

Authoritative theorem declarations corresponding 1-to-1 to Theorems 1–5 and Remark 2
of *One Material Number Limits Optical Isolators and Violations of Kirchhoff's (1860) Radiation Law
in Linear Passive Bodies of Any Shape* (version 1).
-/

@[expose] public section

namespace NonreciprocalMaxwell.Paper

open NonreciprocalMaxwell

export NonreciprocalMaxwell (
  -- Concrete non-vacuous witnesses
  witness_gyrator_impedance
  witness_ideal_isolator_operator
  witness_drude_medium_nonreciprocal
  -- Theorem 1 (`thm:master`)
  transposedMedium_isPassive
  nonrecTensor_transposedMedium
  gammaNR_transposedMedium
  gammaNR_uniaxial_gyrotropic
  theorem1_bilinear_from_poynting_lorentz
  theorem1_dual_bilinear_bound
  theorem1_douglas_factorization
  theorem1_paired_bloch_from_poynting_lorentz
  theorem1_paired_bloch_slab
  theorem1_drude_invariant
  theorem1_garnet_fom
  theorem1_two_port_isolator
  theorem1_isolator_attainment
  theorem1_circulator_constants
  theorem1_circulator_floor
  theorem1_circulator_attainment
  theorem1_terminated_3port_circulator
  -- Theorem 2 (`thm:kirchhoff`)
  theorem2_hyperbolic_law
  scalar_kirchhoff_ceiling
  theorem2_kirchhoff_ceiling
  theorem2_deltaMax_properties
  theorem2_kirchhoff_attainment
  scalar_relative_contrast
  theorem2_relative_contrast
  theorem2_subwavelength_dichotomy
  -- Theorem 3 (`thm:rht`) & Remark 2 (`rem:loewner`)
  theorem3_nonnormal_identity
  theorem3_isolated_T_bound
  theorem3_full_U_passivity
  theorem3_block_factorization
  theorem3_operator_passivity
  theorem3_vmr_singular_value_ceiling
  theorem3_drude_zeta_dichotomy
  theorem3_two_body_enclosure
  theorem3_hilbert_resolvent_identity
  theorem3_hilbert_block_green_passivity
  theorem3_hilbert_three_body_and_remark2
  theorem3_resolvent_identity
  theorem3_block_green_passivity
  remark2_loewner_sandwich
  theorem3_three_body_and_remark2
  -- Theorem 4 (`thm:broadband`)
  elem_one_sub_sq_le_two_abs_log
  theorem4_rozanov_gyrotropic_linear
  theorem4_faraday_paired_product
  theorem4_rozanov_gyrotropic_circular
  theorem4_weyl_tm_mu_eff
  theorem4_hall_pole_divergence
  theorem4_spherical_wave_truncation
  theorem4_static_tellegen_cancellation
  theorem4_purcell_gyrotropic
  -- Theorem 5 (`thm:torque`)
  hilbert_schmidt_adjoint_norm_eq
  theorem5_trace_balance
  theorem5_axisymmetric_torque_ceiling
  theorem5_axisymmetric_torque_operator
  theorem5_rayleigh_drude_sphere_attainment
  theorem5_chiral_spin_kirchhoff
  theorem5_chiral_spin_cross_section
)

end NonreciprocalMaxwell.Paper

end
