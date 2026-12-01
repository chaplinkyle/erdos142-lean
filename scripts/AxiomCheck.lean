/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean
import Main
import MathlibReady

/-!
# Axiom audit

Run with `lake env lean scripts/AxiomCheck.lean`. For every declaration defined in a module of
this package (`Erdos142Lean.*`, `MathlibReady.*` and `Main`), collects the axioms it depends on and fails unless they
are among `propext`, `Classical.choice` and `Quot.sound`. In particular this rules out `sorryAx`
and any `axiom` declared in this package; it also prints the axioms of the headline theorems.
-/

open Lean Elab Command

/-- The axioms a declaration is allowed to depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Is `m` one of this package's modules? -/
def isOurModule (m : Name) : Bool :=
  (`Erdos142Lean).isPrefixOf m || (`MathlibReady).isPrefixOf m || m == `Main

run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut bad : Array (Name × List Name) := #[]
  for (n, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some m := env.header.moduleNames[idx.toNat]? | continue
    if !isOurModule m || n.isInternal then continue
    let axs ← liftCoreM <| collectAxioms n
    checked := checked + 1
    let extra := axs.toList.filter (!allowedAxioms.contains ·)
    if !extra.isEmpty then bad := bad.push (n, extra)
  logInfo m!"checked {checked} declarations"
  if !bad.isEmpty then
    throwError m!"declarations using disallowed axioms: {bad.toList}"

#print axioms Erdos142Lean.meshulam_capset
#print axioms Erdos142Lean.meshulam_capset_pi
#print axioms Erdos142Lean.roth_explicit
#print axioms Erdos142Lean.rothNumberNat_isBigO
#print axioms Erdos142Lean.bourgain_explicit
#print axioms Erdos142Lean.kelley_meka_explicit_13
#print axioms Erdos142Lean.kelley_meka_explicit_19
#print axioms Erdos142Lean.kelley_meka_explicit_22
#print axioms Erdos142Lean.kelley_meka_explicit
#print axioms Erdos142Lean.rothNumberNat_isLittleO_div_log
#print axioms Erdos142Lean.kelley_meka_group_13
#print axioms Erdos142Lean.kelley_meka_group_19
#print axioms Erdos142Lean.kelley_meka_group_22
#print axioms Erdos142Lean.kelley_meka_group
#print axioms Erdos142Lean.rothNumberNat_isBigO_bourgain
#print axioms Erdos142Lean.bourgain_group
#print axioms Erdos142Lean.Fourier.sum_pow_nonneg_of_spectral
#print axioms Erdos142Lean.Fourier.sum_balancedAutocorr_pow_nonneg
#print axioms Erdos142Lean.Fourier.sum_abs_pow_le_two_mul_sum_posPart_pow
#print axioms Erdos142Lean.Fourier.sum_norm_specFun_pow_le
#print axioms Erdos142Lean.Fourier.sum_convR_sub_pow_le
#print axioms Erdos142Lean.Fourier.abs_sum_pow_le_card_pow_mul_sum
#print axioms Erdos142Lean.KelleyMeka.holder_balancedAutocorr
#print axioms Erdos142Lean.KelleyMeka.sum_balancedAutocorr_pow_ge_of_dense
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_balancedAutocorr
#print axioms Erdos142Lean.KelleyMeka.unbalance
#print axioms Erdos142Lean.KelleyMeka.sum_normAutocorr_pow_ge
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_normAutocorr
#print axioms Erdos142Lean.KelleyMeka.sum_pairs_siftSet
#print axioms Erdos142Lean.KelleyMeka.exists_sifted
#print axioms Erdos142Lean.KelleyMeka.exists_sifted_of_threeAPFree
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_sifted
#print axioms Erdos142Lean.Sampling.card_abs_sum_ge_le
#print axioms Erdos142Lean.KelleyMeka.card_bad_sample_le
#print axioms Erdos142Lean.KelleyMeka.card_good_samples_ge
#print axioms Erdos142Lean.KelleyMeka.croot_sisask
#print axioms Erdos142Lean.KelleyMeka.croot_sisask_nsmul
#print axioms Erdos142Lean.Bohr.bogolyubov
#print axioms Erdos142Lean.KelleyMeka.exists_bohr_almostPeriods
#print axioms Erdos142Lean.KelleyMeka.exists_dense_translate
#print axioms Erdos142Lean.Fourier.sum_prod_riesz
#print axioms Erdos142Lean.Fourier.sum_exp_le_of_dissociated
#print axioms Erdos142Lean.Fourier.chang_card
#print axioms Erdos142Lean.Fourier.chang
#print axioms Erdos142Lean.Bohr.bogolyubov_spec
#print axioms Erdos142Lean.Bohr.chang_bogolyubov
#print axioms Erdos142Lean.KelleyMeka.croot_sisask_Lp
#print axioms Erdos142Lean.KelleyMeka.IsLpAlmostPeriod.add
#print axioms Erdos142Lean.KelleyMeka.croot_sisask_Lp_nsmul
#print axioms Erdos142Lean.Bohr.chang_bohr
#print axioms Erdos142Lean.Bohr.sum_norm_sub_translate_le
#print axioms Erdos142Lean.Bohr.fhat_avgT
#print axioms Erdos142Lean.Bohr.bohr_invariance
#print axioms Erdos142Lean.KelleyMeka.sum_sub_avgTR_le
#print axioms Erdos142Lean.KelleyMeka.lp_sub_avgTR_iterate_le
#print axioms Erdos142Lean.KelleyMeka.croot_sisask_smoothing
#print axioms Erdos142Lean.KelleyMeka.bohr_almostPeriods_L2
#print axioms Erdos142Lean.KelleyMeka.exists_dense_bohr_translate
#print axioms Erdos142Lean.KelleyMeka.exists_dense_lowRank_bohr_translate
#print axioms Erdos142Lean.KelleyMeka.bohr_almostPeriods_Lp
#print axioms Erdos142Lean.KelleyMeka.exists_dense_bohr_translate_Lp
#print axioms Erdos142Lean.KelleyMeka.exists_dense_lowRank_bohr_translate_Lp
#print axioms Erdos142Lean.KelleyMeka.exists_dense_translate_of_levelSet
#print axioms Erdos142Lean.KelleyMeka.exists_levelSet_dense_translate
#print axioms Erdos142Lean.KelleyMeka.sum_avgConv_ge_of_pairs
#print axioms Erdos142Lean.KelleyMeka.km_increment_step
#print axioms Erdos142Lean.KelleyMeka.km_increment_step_clean
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_increment
#print axioms Erdos142Lean.KelleyMeka.card_good_samples_ge_rel
#print axioms Erdos142Lean.KelleyMeka.croot_sisask_rel
#print axioms Erdos142Lean.KelleyMeka.nsmul_subset_nsmul_of_subset
#print axioms Erdos142Lean.KelleyMeka.croot_sisask_rel_Lp_nsmul
#print axioms Erdos142Lean.Bohr.LocDissociatedOn.mono
#print axioms Erdos142Lean.Bohr.locDissociatedOn_empty
#print axioms Erdos142Lean.Bohr.prod_add_add_expand
#print axioms Erdos142Lean.Bohr.patt_empty
#print axioms Erdos142Lean.Bohr.local_chang
#print axioms Erdos142Lean.Bohr.norm_sub_one_mul_sum_le
#print axioms Erdos142Lean.Bohr.norm_patt
#print axioms Erdos142Lean.Bohr.norm_sub_one_le_of_large_sum
#print axioms Erdos142Lean.Bohr.local_chang_bohr
#print axioms Erdos142Lean.Bohr.local_chang_bohr_subset
#print axioms Erdos142Lean.Bohr.sum_exp_le_of_locDissociatedOn
#print axioms Erdos142Lean.Bohr.locChang_card_on
#print axioms Erdos142Lean.Bohr.local_chang_on
#print axioms Erdos142Lean.Bohr.sum_convMap_eq
#print axioms Erdos142Lean.Bohr.convSpace_dominates
#print axioms Erdos142Lean.Bohr.local_chang_bohr_poly
#print axioms Erdos142Lean.Bohr.local_chang_bohr_subset_poly
#print axioms Erdos142Lean.Bohr.LocalChangAt.mono_slack
#print axioms Erdos142Lean.Bohr.localChangAt_of_regular
#print axioms Erdos142Lean.Bohr.localChangAt_poly
#print axioms Erdos142Lean.Bohr.local_bohr_invariance_of
#print axioms Erdos142Lean.Bohr.norm_sum_image_add
#print axioms Erdos142Lean.Bohr.local_bohr_invariance
#print axioms Erdos142Lean.KelleyMeka.wIter_succ
#print axioms Erdos142Lean.KelleyMeka.avgTR_iterate_eq_sum
#print axioms Erdos142Lean.KelleyMeka.avgTR_nonneg
#print axioms Erdos142Lean.KelleyMeka.wIter_nonneg
#print axioms Erdos142Lean.KelleyMeka.sum_wIter
#print axioms Erdos142Lean.KelleyMeka.wIter_support
#print axioms Erdos142Lean.KelleyMeka.sum_region_sub_iterate_le
#print axioms Erdos142Lean.KelleyMeka.local_croot_sisask_smoothing
#print axioms Erdos142Lean.KelleyMeka.sum_avgConv
#print axioms Erdos142Lean.KelleyMeka.local_bohr_almostPeriods_Lp
#print axioms Erdos142Lean.KelleyMeka.sum_sub_avgTR_le_holder_local
#print axioms Erdos142Lean.KelleyMeka.exists_levelSet_dense_translate_local
#print axioms Erdos142Lean.KelleyMeka.exists_dense_translate_of_levelSet_rel
#print axioms Erdos142Lean.KelleyMeka.local_dense_translate_of_correlation
#print axioms Erdos142Lean.KelleyMeka.density_iteration
#print axioms Erdos142Lean.KelleyMeka.steps_le_of_pow_mul_le_one
#print axioms Erdos142Lean.KelleyMeka.steps_le_41_log
#print axioms Erdos142Lean.KelleyMeka.card_bohr_ge_of_budget
#print axioms Erdos142Lean.KelleyMeka.autocorrR_pow_eq
#print axioms Erdos142Lean.KelleyMeka.sum_autocorrR_mul_pow_eq
#print axioms Erdos142Lean.KelleyMeka.sum_autocorrR_mul_pow_nonneg
#print axioms Erdos142Lean.KelleyMeka.sum_weight_abs_pow_le
#print axioms Erdos142Lean.KelleyMeka.unbalance_weighted
#print axioms Erdos142Lean.KelleyMeka.sum_pow_eq_sum_prod
#print axioms Erdos142Lean.KelleyMeka.sum_sum_mul_pow_sub
#print axioms Erdos142Lean.KelleyMeka.sum_P_sq
#print axioms Erdos142Lean.KelleyMeka.sum_Q_sq
#print axioms Erdos142Lean.KelleyMeka.sum_autocorrR_mul_convR_pow_eq
#print axioms Erdos142Lean.KelleyMeka.abs_sum_autocorrR_mul_convR_pow_le
#print axioms Erdos142Lean.KelleyMeka.relative_holder_lift
#print axioms Erdos142Lean.KelleyMeka.relSift
#print axioms Erdos142Lean.KelleyMeka.relSift_subset
#print axioms Erdos142Lean.KelleyMeka.ite_relSift
#print axioms Erdos142Lean.KelleyMeka.sum_card_relSift
#print axioms Erdos142Lean.KelleyMeka.sum_pairs_relSift
#print axioms Erdos142Lean.KelleyMeka.autocorrR_indR_zero
#print axioms Erdos142Lean.KelleyMeka.exists_relSift
#print axioms Erdos142Lean.KelleyMeka.card_filter_map_mem_ge
#print axioms Erdos142Lean.KelleyMeka.sum_indR_mul_indR
#print axioms Erdos142Lean.KelleyMeka.convR_sub_smul
#print axioms Erdos142Lean.KelleyMeka.relative_threeAP_holder
#print axioms Erdos142Lean.KelleyMeka.relative_balancedAutocorr_pow_ge
#print axioms Erdos142Lean.KelleyMeka.weighted_mean_pow_le
#print axioms Erdos142Lean.KelleyMeka.relative_unbalancing
#print axioms Erdos142Lean.KelleyMeka.sum_sum_mul_pow_sub₂
#print axioms Erdos142Lean.KelleyMeka.sum_cross_mul_convR_pow_eq
#print axioms Erdos142Lean.KelleyMeka.sq_sum_cross_mul_convR_pow_le
#print axioms Erdos142Lean.KelleyMeka.relative_count_abs_ge
#print axioms Erdos142Lean.KelleyMeka.relative_threeAP_holder₂
#print axioms Erdos142Lean.KelleyMeka.relative_balancedAutocorr_pow_ge₂
#print axioms Erdos142Lean.KelleyMeka.dblEquiv
#print axioms Erdos142Lean.KelleyMeka.dblEquiv_apply
#print axioms Erdos142Lean.KelleyMeka.halveChars
#print axioms Erdos142Lean.KelleyMeka.card_halveChars_le
#print axioms Erdos142Lean.KelleyMeka.add_self_mem_bohr_halve
#print axioms Erdos142Lean.KelleyMeka.image_add_self_bohr
#print axioms Erdos142Lean.KelleyMeka.card_bohr_halve
#print axioms Erdos142Lean.KelleyMeka.relative_step1_halved
#print axioms Erdos142Lean.KelleyMeka.autocorrR_sub_smul
#print axioms Erdos142Lean.KelleyMeka.sum_indR_mul_indR_add_ge
#print axioms Erdos142Lean.KelleyMeka.sum_indR_mul_indR_add_mem
#print axioms Erdos142Lean.KelleyMeka.sum_indR_swap
#print axioms Erdos142Lean.KelleyMeka.autocorrR_indR_ne_zero_mem
#print axioms Erdos142Lean.KelleyMeka.bohr_halve_subset
#print axioms Erdos142Lean.KelleyMeka.relative_unbalance_sift
#print axioms Erdos142Lean.KelleyMeka.sum_autocorrR_indR
#print axioms Erdos142Lean.KelleyMeka.relative_sift_of_moment
#print axioms Erdos142Lean.KelleyMeka.relative_sift_step
#print axioms Erdos142Lean.KelleyMeka.sum_avgConv_compl_ge
#print axioms Erdos142Lean.KelleyMeka.nsmul_sub_bohr_subset
#print axioms Erdos142Lean.KelleyMeka.exists_translate_of_levelSet_sub
#print axioms Erdos142Lean.KelleyMeka.relative_dense_translate_of_sift
#print axioms Erdos142Lean.KelleyMeka.sum_avgConv_compl_inter_ge
#print axioms Erdos142Lean.KelleyMeka.relative_increment_step
#print axioms Erdos142Lean.KelleyMeka.local_bohr_almostPeriods_Lp_loc
#print axioms Erdos142Lean.KelleyMeka.local_dense_translate_of_correlation_loc
#print axioms Erdos142Lean.KelleyMeka.relative_dense_translate_of_sift_loc
#print axioms Erdos142Lean.KelleyMeka.localized_increment_step
#print axioms Erdos142Lean.KelleyMeka.relative_dense_translate_of_sift_bs
#print axioms Erdos142Lean.KelleyMeka.localized_increment_step_bs
#print axioms Erdos142Lean.KelleyMeka.recenter_or_increment
#print axioms Erdos142Lean.KelleyMeka.km_hp
#print axioms Erdos142Lean.KelleyMeka.km_E_bs
#print axioms Erdos142Lean.KelleyMeka.km_core_step_gen
#print axioms Erdos142Lean.KelleyMeka.km_core_step_of
#print axioms Erdos142Lean.KelleyMeka.km_core_step
#print axioms Erdos142Lean.KelleyMeka.changSupply_of_regular
#print axioms Erdos142Lean.KelleyMeka.changSupply_poly
#print axioms Erdos142Lean.KelleyMeka.km_after_recenter_of
#print axioms Erdos142Lean.KelleyMeka.km_after_recenter
#print axioms Erdos142Lean.KelleyMeka.km_full_step_of
#print axioms Erdos142Lean.KelleyMeka.km_full_step
#print axioms Erdos142Lean.KelleyMeka.km_group_bound_of
#print axioms Erdos142Lean.KelleyMeka.km_group_bound
#print axioms Erdos142Lean.KelleyMeka.km_group_bound_poly
#print axioms Erdos142Lean.KelleyMeka.unbalance_weighted_moment
#print axioms Erdos142Lean.KelleyMeka.kmKK_le_two_pow
#print axioms Erdos142Lean.KelleyMeka.kmB_sq_le
#print axioms Erdos142Lean.KelleyMeka.kmM_sq_le_u
#print axioms Erdos142Lean.KelleyMeka.km_hkp
#print axioms Erdos142Lean.KelleyMeka.kmQ_le_u
#print axioms Erdos142Lean.KelleyMeka.kmKK_le_u
#print axioms Erdos142Lean.KelleyMeka.kmN_le_u
#print axioms Erdos142Lean.KelleyMeka.kmM_le_u
#print axioms Erdos142Lean.KelleyMeka.kmD_le_u
#print axioms Erdos142Lean.KelleyMeka.kmJ_le_exp
#print axioms Erdos142Lean.KelleyMeka.kmJ0_le_exp
#print axioms Erdos142Lean.KelleyMeka.kmLam_ge_exp
#print axioms Erdos142Lean.KelleyMeka.pow_le_exp_mul
#print axioms Erdos142Lean.KelleyMeka.kmB_le_u
#print axioms Erdos142Lean.KelleyMeka.kmM_le_u9
#print axioms Erdos142Lean.KelleyMeka.kmM_le_exp'
#print axioms Erdos142Lean.KelleyMeka.kmD_le_exp'
#print axioms Erdos142Lean.KelleyMeka.kmJ_le_exp'
#print axioms Erdos142Lean.KelleyMeka.kmJ0P_le_exp
#print axioms Erdos142Lean.KelleyMeka.kmR_ge_exp'
#print axioms Erdos142Lean.KelleyMeka.kmLamP_ge_exp
#print axioms Erdos142Lean.KelleyMeka.km_card_lt_exp_13
#print axioms Erdos142Lean.KelleyMeka.km_card_lt_exp_19
#print axioms Erdos142Lean.KelleyMeka.km_card_lt_exp_22
#print axioms Erdos142Lean.KelleyMeka.km_card_lt_exp_32
#print axioms Erdos142Lean.KelleyMeka.km_card_lt_exp
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_lt_km_pow
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_km_pow
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_km_13
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_km_19
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_km_22
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_km_32
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_km
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_isBigO_div_log_sq
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_isLittleO_div_log
#print axioms Erdos142Lean.Sampling.sum_rpow_abs_sum_le
#print axioms Erdos142Lean.KelleyMeka.exists_shift_set_of_good
#print axioms Erdos142Lean.KelleyMeka.lp_nsmul_of_base
#print axioms Erdos142Lean.KelleyMeka.sum_rpow_sampleErr_le
#print axioms Erdos142Lean.KelleyMeka.card_good_samples_moment
#print axioms Erdos142Lean.KelleyMeka.croot_sisask_rel_moment
#print axioms Erdos142Lean.KelleyMeka.croot_sisask_rel_Lp_nsmul_of_bound
#print axioms Erdos142Lean.KelleyMeka.km_hsample
#print axioms Erdos142Lean.KelleyMeka.kmN_le_u6
#print axioms Erdos142Lean.KelleyMeka.kmM_le_u8
#print axioms Erdos142Lean.KelleyMeka.km_card_lt_exp_12
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_km_12
#print axioms Erdos142Lean.kelley_meka_explicit_12
#print axioms Erdos142Lean.kelley_meka_group_12
#print axioms Erdos142Lean.KelleyMeka.km_card_lt_exp_10
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_km_10
#print axioms Erdos142Lean.kelley_meka_explicit_10
#print axioms Erdos142Lean.kelley_meka_group_10
#print axioms Erdos142Lean.KelleyMeka.km_card_lt_exp_9
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_km_9
#print axioms Erdos142Lean.kelley_meka_explicit_9
#print axioms Erdos142Lean.kelley_meka_group_9
#print axioms Erdos142Lean.KelleyMeka.km_card_lt_exp_7
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_km_7
#print axioms Erdos142Lean.kelley_meka_explicit_7
#print axioms Erdos142Lean.kelley_meka_group_7
#print axioms Erdos142Lean.KelleyMeka.km_card_lt_exp_6
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_km_6
#print axioms Erdos142Lean.kelley_meka_explicit_6
#print axioms Erdos142Lean.kelley_meka_group_6
#print axioms Erdos142Lean.KelleyMeka.km_group_bound_of6_exp3
#print axioms Erdos142Lean.KelleyMeka.km_card_lt_exp_5_exp3
#print axioms Erdos142Lean.kelley_meka_zmod3_5
#print axioms Erdos142Lean.KelleyMeka.km_group_bound_of_supply
#print axioms Erdos142Lean.KelleyMeka.kmStepSupply_six
#print axioms Erdos142Lean.KelleyMeka.km_card_lt_exp_5_of_supply
#print axioms Erdos142Lean.KelleyMeka.km_card_lt_exp_pow_of_supply
#print axioms Erdos142Lean.Bohr.card_univ_le_bohrW
#print axioms Erdos142Lean.Bohr.card_bohrW_ge
#print axioms Erdos142Lean.Bohr.norm_pow_sub_one_le
#print axioms Erdos142Lean.Bohr.bohr_div_subset_bohrW_pow
#print axioms Erdos142Lean.Barrier.int_sphere_threeAP
#print axioms Erdos142Lean.KelleyMeka.deficit_of_linf
#print axioms Erdos142Lean.KelleyMeka.exists_isRegularRadius2
#print axioms Erdos142Lean.KelleyMeka.km_core_step_gen6
#print axioms Erdos142Lean.KelleyMeka.km_full_step_of6
#print axioms Erdos142Lean.KelleyMeka.localized_increment_step_rg_d
#print axioms Erdos142Lean.KelleyMeka.localized_increment_step_rg
#print axioms Erdos142Lean.KelleyMeka.exists_iterated_sift
#print axioms Erdos142Lean.KelleyMeka.relative_dense_translate_of_sift_rg
#print axioms Erdos142Lean.Meshulam.exists_increment_of_count
#print axioms Erdos142Lean.NormGraph.graph_threeAPFree
#print axioms Erdos142Lean.NormGraph.graph_fiber_sq
#print axioms Erdos142Lean.NormGraph.exists_flat_cap
#print axioms Erdos142Lean.NormGraph.no_hyperplane_step
#print axioms Erdos142Lean.Isotropic.ternary_zero
#print axioms Erdos142Lean.Isotropic.exists_totallySingular
#print axioms Erdos142Lean.NormGraph.graph_increment
#print axioms Erdos142Lean.NormGraph.lev_increment
#print axioms Erdos142Lean.NormGraph.graph_sum_sq
#print axioms Erdos142Lean.Meshulam.coset_sq_bound
#print axioms Erdos142Lean.Meshulam.card_dual_eq
#print axioms Erdos142Lean.NormGraph.graph_coset_sq_bound
#print axioms Erdos142Lean.NormGraph.lev_coset_bound
#print axioms Erdos142Lean.Isotropic.exists_common_zero
#print axioms Erdos142Lean.NormGraph.finrank_le_two_mul
#print axioms Erdos142Lean.NormGraph.quadGraph_increment
#print axioms Erdos142Lean.Isotropic.exists_common_extend
#print axioms Erdos142Lean.Isotropic.exists_common_totallySingular
#print axioms Erdos142Lean.NormGraph.graph_increment_multi
#print axioms Erdos142Lean.NormGraph.quadGraph_increment_multi
#print axioms Erdos142Lean.Isotropic.bias_step
#print axioms Erdos142Lean.Isotropic.bias_le_card_totallySingular
#print axioms Erdos142Lean.Isotropic.exists_totallySingular_of_bias
#print axioms Erdos142Lean.NormGraph.sum_three_mul_zeros
#print axioms Erdos142Lean.NormGraph.deficientGraph_increment
#print axioms Erdos142Lean.Isotropic.levelSet_increment
#print axioms Erdos142Lean.Isotropic.biasedQuadric_increment
#print axioms Erdos142Lean.Isotropic.levelSet_increment_poly
#print axioms Erdos142Lean.Isotropic.biasedPoly_increment
#print axioms Erdos142Lean.Isotropic.noisyGraph_increment
#print axioms Erdos142Lean.Isotropic.radical_totallySingular
#print axioms Erdos142Lean.Isotropic.two_mul_finrank_le_radical
#print axioms Erdos142Lean.Isotropic.finrank_add_le_finrank_inf_add
#print axioms Erdos142Lean.Isotropic.finrank_common_radical
#print axioms Erdos142Lean.Isotropic.exists_common_totallySingular_of_bias
#print axioms Erdos142Lean.NormGraph.jointBias_increment
#print axioms Erdos142Lean.Isotropic.three_mul_card_pairs
#print axioms Erdos142Lean.Isotropic.three_mul_sum_sq_levels
#print axioms Erdos142Lean.Isotropic.sum_sq_levels
#print axioms Erdos142Lean.Isotropic.sq_card_le_sum_sq_levels
#print axioms Erdos142Lean.Isotropic.exists_level_bias
#print axioms Erdos142Lean.Isotropic.three_mul_card_pairs_poly
#print axioms Erdos142Lean.Isotropic.three_mul_sum_sq_levels_poly
#print axioms Erdos142Lean.Isotropic.three_mul_card_level_poly
#print axioms Erdos142Lean.Isotropic.levelBias_increment
#print axioms Erdos142Lean.Captured.le_tripleSum
#print axioms Erdos142Lean.Captured.sum_cosetCount
#print axioms Erdos142Lean.Captured.tripleSum_cosetCount
#print axioms Erdos142Lean.Captured.exists_coset_increment_of_captured
#print axioms Erdos142Lean.Captured.cosetTriple_le
#print axioms Erdos142Lean.Captured.sum_cosetTriple
#print axioms Erdos142Lean.Captured.exists_cosetTriple_deficient
#print axioms Erdos142Lean.Captured.le_tripleSum₃
#print axioms Erdos142Lean.Captured.exists_large_of_tripleSum₃_lt
#print axioms Erdos142Lean.Bookkeeping.card_low_mul_le
#print axioms Erdos142Lean.Bookkeeping.exists_le_of_weighted_mean

-- `MathlibReady`: general lemmas prepared for upstreaming to Mathlib.
#print axioms QuadraticMap.IsTotallySingular.two_mul_finrank_le
#print axioms QuadraticMap.IsTotallySingular.two_mul_finrank_le_finrank_radical
#print axioms QuadraticMap.exists_ne_zero_forall_eq_zero
#print axioms QuadraticMap.not_anisotropic_of_two_lt_finrank
#print axioms QuadraticMap.Anisotropic.finrank_le_two_mul
#print axioms QuadraticMap.exists_isTotallySingular_of_mul_add_le
#print axioms QuadraticMap.exists_isTotallySingular_finrank_eq
#print axioms LinearMap.card_mul_card_filter_eq_of_ne_zero
#print axioms QuadraticMap.card_mul_sum_card_filter_sq
#print axioms QuadraticMap.sum_card_mul_card_filter_sub_sq
#print axioms QuadraticMap.IsTotallySingular.card_sq_le
#print axioms Erdos142Lean.KelleyMeka.km_card_lt_exp_of_const_supply
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_of_logLogFreeStep
#print axioms Erdos142Lean.KelleyMeka.kmLamSix_le
#print axioms Erdos142Lean.KelleyMeka.sum_log_inv_ge_of_sum_le
#print axioms Erdos142Lean.KelleyMeka.kmStepSupplyPaid_of_supply
#print axioms Erdos142Lean.KelleyMeka.km_group_bound_of_paid_supply
#print axioms Erdos142Lean.KelleyMeka.km_card_lt_exp_of_paid_supply
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_of_logLogFreePaidStep
#print axioms Erdos142Lean.CapSet.threeAPFree_fibred
#print axioms Erdos142Lean.CapSet.exists_coset_card_mul_ge
#print axioms Erdos142Lean.KelleyMeka.kmStepSupplyPaid_of_supply_pow
#print axioms Erdos142Lean.CapSet.card_threeAP_le_card_schoen
#print axioms Erdos142Lean.CapSet.threeAPFree_of_val_lift
#print axioms Erdos142Lean.CapSet.threeAPFree_zmod_sphere
#print axioms Erdos142Lean.CapSet.diagMass_three
#print axioms Erdos142Lean.CapSet.schur_ordered
#print axioms Erdos142Lean.CapSet.diag_floor_three_aux
#print axioms Erdos142Lean.CapSet.diagMass_three_ge
#print axioms Erdos142Lean.CapSet.diagMass_three_half
#print axioms Erdos142Lean.CapSet.diagMass_ge_inv
#print axioms Erdos142Lean.CapSet.card_orbit_mul_le_sum
#print axioms Erdos142Lean.CapSet.sum_dot_perm
#print axioms Erdos142Lean.KelleyMeka.double_injective_of_odd_exponent
#print axioms Erdos142Lean.KelleyMeka.card_le_pow_mul_card_bohr
#print axioms Erdos142Lean.KelleyMeka.km_group_bound_of_bohr_pow
#print axioms Erdos142Lean.KelleyMeka.km_group_bound_oddExp
#print axioms Erdos142Lean.KelleyMeka.km_card_lt_pow_5_oddExp
#print axioms Erdos142Lean.KelleyMeka.km_card_lt_exp_5_oddExp
#print axioms Erdos142Lean.KelleyMeka.km_group_bound_exp3'
#print axioms Erdos142Lean.PrimeField.card_lt_pow_zmod
#print axioms Erdos142Lean.PrimeField.card_lt_pow_zmod3
#print axioms Erdos142Lean.PrimeField.card_lt_pow_ringChar
#print axioms Erdos142Lean.PrimeField.finrank_lt_of_threeAPFree
#print axioms Erdos142Lean.PrimeField.card_lt_of_le_finrank
#print axioms Erdos142Lean.PrimeField.dim_lt_of_threeAPFree_zmod
#print axioms Erdos142Lean.kelley_meka_finiteField_5
#print axioms Erdos142Lean.kelley_meka_zmod_5
