/-
  CollatzCycle/AxiomAudit.lean
  Prints the exact axiom footprint of every core theorem in the suite:
    - ZERO Mathlib
    - ZERO sorryAx
    - ZERO Lean.ofReduceBool / Lean.trustCompiler (no native_decide!)
    - Standard axioms only (propext, Classical.choice, Quot.sound -- or empty!).
-/

import CollatzCycle

-- Core algebraic and lattice theorems
#print axioms CollatzCycle.syracuseChain_eq
#print axioms CollatzCycle.collatz_syracuse_cycle_eq
#print axioms CollatzCycle.collatz_syracuse_two_pow_gt_three_pow
#print axioms CollatzCycle.interblock_diophantine_identity
#print axioms CollatzCycle.simons_de_weger_product_identity
#print axioms CollatzCycle.mcycle_two_pow_gt_three_pow
#print axioms CollatzCycle.global_min_k_ge_two
#print axioms CollatzCycle.c_one_odd_k_forces_l_one_and_knext_one
#print axioms CollatzCycle.growthChain_dual_lp_bound
#print axioms CollatzCycle.conv_q306_bracket
#print axioms CollatzCycle.unimodular_bezout_43
#print axioms CollatzCycle.unimodular_gcd_one
#print axioms CollatzCycle.lattice_K_mod_Q
#print axioms CollatzCycle.lattice_J0_ge_Q
#print axioms CollatzCycle.lattice_J12_ge_W
#print axioms CollatzCycle.small_minima_cluster_span
#print axioms CollatzCycle.growthChain_to_nat_ladder
#print axioms CollatzCycle.no_nontrivial_mcycle_from_ladder
#print axioms CollatzCycle.no_nontrivial_mcycle_le_102_local
#print axioms CollatzCycle.no_nontrivial_mcycle_le_146_local
#print axioms CollatzCycle.no_nontrivial_mcycle_le_171_prefix
#print axioms CollatzCycle.no_nontrivial_mcycle_le_147_local_r2
#print axioms CollatzCycle.no_nontrivial_mcycle_le_172_prefix_r2

-- Reverse 2-adic multi-rise recurrence and sparse first-rise shortening
#print axioms CollatzCycle.single_block_reverse_affine
#print axioms CollatzCycle.multi_rise_reverse_affine_nat
#print axioms CollatzCycle.indexedPosSum_zero_eq
#print axioms CollatzCycle.indexedNegSum_zero_eq
#print axioms CollatzCycle.indexedAltSumInt_eq_diff
#print axioms CollatzCycle.multi_rise_reverse_affine_int
#print axioms CollatzCycle.multi_rise_mod_two_pow
#print axioms CollatzCycle.shortenStart_scaling
#print axioms CollatzCycle.shortenStart_syracuse_orbit
#print axioms CollatzCycle.shortenBlock_valid
#print axioms CollatzCycle.sparse_first_rise_shortening
#print axioms CollatzCycle.shortened_multi_rise_mod_two_pow

-- Parameterized conditional terminal reduction theorems (intermediate M* = 177 / 181 / 187 / 191)
#print axioms CollatzCycle.mono_of_checkMonoUpTo
#print axioms CollatzCycle.C_r2_mono
#print axioms CollatzCycle.C_r3_mono
#print axioms CollatzCycle.C_r3_100_lt_Q43
#print axioms CollatzCycle.C_r3_101_lt_two_Q43
#print axioms CollatzCycle.C_r3_103_lt_three_Q43
#print axioms CollatzCycle.C_r3_110_lt_KCoarse
#print axioms CollatzCycle.r3_middle_budget_lt_6_div_144
#print axioms CollatzCycle.r3_bbm_upper_lt_200M
#print axioms CollatzCycle.lattice_J0_mult_in_one_two
#print axioms CollatzCycle.cut_ladder_reduces_to_J0_gen
#print axioms CollatzCycle.no_nontrivial_mcycle_tier1_gen
#print axioms CollatzCycle.no_nontrivial_mcycle_le_177_tier1
#print axioms CollatzCycle.no_nontrivial_mcycle_le_187_tier1
#print axioms CollatzCycle.terminal_max_cut_ge_gen
#print axioms CollatzCycle.terminal_m_ge_gen
#print axioms CollatzCycle.terminal_gate_interval_impossibility_gen
#print axioms CollatzCycle.terminal_small_lower_endpoint_gen
#print axioms CollatzCycle.terminal_gate_schedule_endpoints_gen
#print axioms CollatzCycle.terminal_gate_schedule_endpoints_r3
#print axioms CollatzCycle.terminal_six_branch_partition_gen
#print axioms CollatzCycle.terminal_six_branch_exclusion
#print axioms CollatzCycle.no_nontrivial_mcycle_tier2_gen
#print axioms CollatzCycle.no_nontrivial_mcycle_le_181_tier2
#print axioms CollatzCycle.no_nontrivial_mcycle_le_191_tier2

-- Generalized cycle witnesses, binomial / Salikhov constants, and convergent chain theorems
#print axioms CollatzCycle.syracuseMinusChain_eq
#print axioms CollatzCycle.syracuseMinus_three_pow_gt_two_pow
#print axioms CollatzCycle.witness_3nm1_5_7
#print axioms CollatzCycle.witness_3nm1_17_cycle
#print axioms CollatzCycle.witness_5np1_13_cycle
#print axioms CollatzCycle.witness_5np1_17_cycle
#print axioms CollatzCycle.witness_5np1_17_two_pow_gt_five_pow
#print axioms CollatzCycle.sumBinom_full
#print axioms CollatzCycle.binom_le_two_pow
#print axioms CollatzCycle.central_binom_even_le
#print axioms CollatzCycle.central_binom_odd_le
#print axioms CollatzCycle.salikhov_unit_circle_bound
#print axioms CollatzCycle.salikhov_lower_bound_const
#print axioms CollatzCycle.salikhov_all_49_subintervals
#print axioms CollatzCycle.conv_rec_41
#print axioms CollatzCycle.conv_rec_42
#print axioms CollatzCycle.conv_rec_43
#print axioms CollatzCycle.unimodular_39_40
#print axioms CollatzCycle.unimodular_41_39
#print axioms CollatzCycle.unimodular_41_42
#print axioms CollatzCycle.unimodular_43_42
#print axioms CollatzCycle.gcd_P39_Q39_one
#print axioms CollatzCycle.gcd_P41_Q41_one

-- Elementary Incoming-Run Determinant Lemma arithmetic (IncomingDeterminant.lean)
#print axioms CollatzCycle.v3_mul_three
#print axioms CollatzCycle.three_pow_v3_dvd
#print axioms CollatzCycle.three_pow_v3Fact_dvd_natFact
#print axioms CollatzCycle.v3Fact_legendre_rec
#print axioms CollatzCycle.v3Fact_eq_v3Legendre
#print axioms CollatzCycle.two_mul_v3Fact_le
#print axioms CollatzCycle.v3Fact_le_half
#print axioms CollatzCycle.det_quad_mono
#print axioms CollatzCycle.det_val_no_underflow_rhs
#print axioms CollatzCycle.det_val_no_underflow_lhs
#print axioms CollatzCycle.det_val_mono_nat
#print axioms CollatzCycle.det_val_mono_div4
#print axioms CollatzCycle.three_sq_gt_two_cube
#print axioms CollatzCycle.two_pow_lt_three_pow_of_two_mul_lt_three_mul
#print axioms CollatzCycle.incoming_det_contradiction
#print axioms CollatzCycle.R4_RS_gt_A_plus_B
#print axioms CollatzCycle.R4_rank_ineq
#print axioms CollatzCycle.R4_short_ell_ineq
#print axioms CollatzCycle.R4_X_lt_two_pow_156
#print axioms CollatzCycle.R4_N_lt_two_pow_41
#print axioms CollatzCycle.R4_det_bits_eq
#print axioms CollatzCycle.R4_det_val4_eq
#print axioms CollatzCycle.R4_height_vs_val_scaled
#print axioms CollatzCycle.R4_height_vs_val_div
#print axioms CollatzCycle.R4_two_pow_det_bits_lt_three_pow_det_val
#print axioms CollatzCycle.R4_incoming_det_impossible

-- Final cut tables and conditional abstract-record reductions for M* = 192 / 193 / 196
#print axioms CollatzCycle.C_r4_pure_mono
#print axioms CollatzCycle.C_r4_elem_mono
#print axioms CollatzCycle.C_r4_pure_100_lt_Q43
#print axioms CollatzCycle.C_r4_elem_100_lt_Q43
#print axioms CollatzCycle.C_r4_elem_101_lt_two_Q43
#print axioms CollatzCycle.C_r4_elem_103_lt_three_Q43
#print axioms CollatzCycle.C_r4_elem_110_lt_KCoarse
#print axioms CollatzCycle.r4_middle_budget_lt_6_div_144
#print axioms CollatzCycle.terminal_gate_schedule_endpoints_r4
#print axioms CollatzCycle.no_nontrivial_mcycle_le_192_pure
#print axioms CollatzCycle.no_nontrivial_mcycle_le_193_tier1
#print axioms CollatzCycle.no_nontrivial_mcycle_le_196_tier2
