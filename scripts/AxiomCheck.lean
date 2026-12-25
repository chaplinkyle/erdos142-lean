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
#print axioms Erdos142Lean.kelley_meka_explicit_lt_sixth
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
#print axioms Erdos142Lean.CapSet.BigJump.exp_tail_le_halving
#print axioms Erdos142Lean.CapSet.BigJump.sum_exp_pos_le
#print axioms Erdos142Lean.CapSet.BigJump.sum_exp_neg_sq_int_le
#print axioms Erdos142Lean.CapSet.BigJump.sum_piFinset_exp_eq_prod
#print axioms Erdos142Lean.CapSet.BigJump.theta_tail_le
#print axioms Erdos142Lean.CapSet.BigJump.relation_dilate_iff
#print axioms Erdos142Lean.CapSet.BigJump.selfCorr_indicator
#print axioms Erdos142Lean.CapSet.BigJump.sum_coset_selfCorr_le
#print axioms Erdos142Lean.CapSet.BigJump.chain_cost_le
#print axioms Erdos142Lean.CapSet.BigJump.chain_cost_shrink_eq
#print axioms Erdos142Lean.CapSet.BigJump.km_card_lt_exp_of_paid_supply_polylog
#print axioms Erdos142Lean.CapSet.BigJump.overlap_le_of_shift
#print axioms Erdos142Lean.CapSet.BigJump.exists_ratio_ge_of_le
#print axioms Erdos142Lean.CapSet.BigJump.sum_shift_eq
#print axioms Erdos142Lean.CapSet.BigJump.exists_shift_posterior_ge
#print axioms Erdos142Lean.CapSet.BigJump.paid_iff
#print axioms Erdos142Lean.CapSet.BigJump.paid_posterior_iff
#print axioms Erdos142Lean.CapSet.BigJump.prod_shrink_ge_of_paid
#print axioms Erdos142Lean.CapSet.BigJump.prod_shrink_ge_sparse
#print axioms Erdos142Lean.CapSet.BigJump.sum_conv_mul_eq
#print axioms Erdos142Lean.CapSet.BigJump.piece_mean_mul_add_cov
#print axioms Erdos142Lean.CapSet.BigJump.exists_piece_mean_ge
#print axioms Erdos142Lean.CapSet.BigJump.exists_piece_increment
#print axioms Erdos142Lean.CapSet.BigJump.mehler_exponent_symm
#print axioms Erdos142Lean.CapSet.BigJump.sq_sub_le_of_shell
#print axioms Erdos142Lean.CapSet.BigJump.PieceSupply.exists_increment
#print axioms Erdos142Lean.CapSet.BigJump.sum_piece_mean_eq
#print axioms Erdos142Lean.CapSet.BigJump.sum_piece_means_eq_kernel
#print axioms Erdos142Lean.CapSet.BigJump.sum_within_cov_eq_kernel
#print axioms Erdos142Lean.CapSet.BigJump.sum_within_cov_self_nonneg
#print axioms Erdos142Lean.CapSet.BigJump.abs_sum_wmul_le
#print axioms Erdos142Lean.CapSet.BigJump.abs_sum_within_cov_le
#print axioms Erdos142Lean.CapSet.BigJump.sum_spectral_tail_le
#print axioms Erdos142Lean.CapSet.BigJump.PieceOrPaid.exists_paid
#print axioms Erdos142Lean.CapSet.BigJump.sq_sum_wmul_le
#print axioms Erdos142Lean.CapSet.BigJump.moment_sq_le
#print axioms Erdos142Lean.CapSet.BigJump.ratio_chain
#print axioms Erdos142Lean.CapSet.BigJump.pow_ratio_le
#print axioms Erdos142Lean.CapSet.BigJump.single_step_drop
#print axioms Erdos142Lean.CapSet.BigJump.sum_low_mul_le_drop
#print axioms Erdos142Lean.CapSet.BigJump.sum_high_mul_le_pow

-- Full coverage of Erdos142Lean/CapSet (every remaining public theorem, by module).
-- Erdos142Lean.CapSet.BiasIsotropic
#print axioms Erdos142Lean.Isotropic.card_filter_mem
#print axioms Erdos142Lean.Isotropic.card_submodule
#print axioms Erdos142Lean.Isotropic.map_add_smul_of_isotropic
#print axioms Erdos142Lean.Isotropic.zmod3_sq_of_ne
-- Erdos142Lean.CapSet.BigJumpBohr
#print axioms Erdos142Lean.CapSet.BigJump.card_pairDomain
#print axioms Erdos142Lean.CapSet.BigJump.paid_chain_le
#print axioms Erdos142Lean.CapSet.BigJump.selfOverlap_div_eq
#print axioms Erdos142Lean.CapSet.BigJump.sum_selfCorr_mul_eq
#print axioms Erdos142Lean.CapSet.BigJump.sum_selfCorr_mul_shift_le
#print axioms Erdos142Lean.CapSet.BigJump.sum_selfCorr_mul_smooth_le
#print axioms Erdos142Lean.CapSet.BigJump.threeAPFree_pairSet
-- Erdos142Lean.CapSet.BigJumpCoherence
#print axioms Erdos142Lean.CapSet.BigJump.card_add_card_le_of_noMidpoint
#print axioms Erdos142Lean.CapSet.BigJump.card_add_card_le_of_threeAPFree
#print axioms Erdos142Lean.CapSet.BigJump.card_filter_mem_sub
#print axioms Erdos142Lean.CapSet.BigJump.exists_shared_of_pairs
#print axioms Erdos142Lean.CapSet.BigJump.relative_step_of_translates
#print axioms Erdos142Lean.CapSet.BigJump.selfOverlap_image_add
#print axioms Erdos142Lean.CapSet.BigJump.threeAPFree_shear
-- Erdos142Lean.CapSet.BigJumpConfine
#print axioms Erdos142Lean.CapSet.BigJump.card_inter_add_card_coset_le
#print axioms Erdos142Lean.CapSet.BigJump.card_inter_add_card_sub_le
#print axioms Erdos142Lean.CapSet.BigJump.half_nsmul_double
#print axioms Erdos142Lean.CapSet.BigJump.sum_sq_translateOverlap_le
#print axioms Erdos142Lean.CapSet.BigJump.sum_translateOverlap_eq
-- Erdos142Lean.CapSet.BigJumpGeneral
#print axioms Erdos142Lean.CapSet.BigJump.card_filter_sub_mem
#print axioms Erdos142Lean.CapSet.BigJump.card_filter_sub_mem_and
#print axioms Erdos142Lean.CapSet.BigJump.card_mul_cosetCount_eq_sum
#print axioms Erdos142Lean.CapSet.BigJump.card_mul_selfOverlap_le
#print axioms Erdos142Lean.CapSet.BigJump.card_mul_sum_cosetCount_mul
#print axioms Erdos142Lean.CapSet.BigJump.card_sq_mul_le_selfOverlap
#print axioms Erdos142Lean.CapSet.BigJump.carrierFinset.congr_simp
#print axioms Erdos142Lean.CapSet.BigJump.carrierFinset_card_pos
#print axioms Erdos142Lean.CapSet.BigJump.chain_energy_jump
#print axioms Erdos142Lean.CapSet.BigJump.cosetCount.congr_simp
#print axioms Erdos142Lean.CapSet.BigJump.cosetCount_add_mem
#print axioms Erdos142Lean.CapSet.BigJump.energy.congr_simp
#print axioms Erdos142Lean.CapSet.BigJump.energy_le_card_div
#print axioms Erdos142Lean.CapSet.BigJump.energy_le_index
#print axioms Erdos142Lean.CapSet.BigJump.energy_le_index_mul
#print axioms Erdos142Lean.CapSet.BigJump.energy_mono
#print axioms Erdos142Lean.CapSet.BigJump.energy_top
#print axioms Erdos142Lean.CapSet.BigJump.exists_coset_density_ge_energy
#print axioms Erdos142Lean.CapSet.BigJump.exists_energy_ge_of_step
#print axioms Erdos142Lean.CapSet.BigJump.one_le_energy
#print axioms Erdos142Lean.CapSet.BigJump.selfOverlap.congr_simp
#print axioms Erdos142Lean.CapSet.BigJump.selfOverlap_le_card_mul
#print axioms Erdos142Lean.CapSet.BigJump.selfOverlap_mono
#print axioms Erdos142Lean.CapSet.BigJump.sq_wsum_le
#print axioms Erdos142Lean.CapSet.BigJump.sum_sq_cosetCount
#print axioms Erdos142Lean.CapSet.BigJump.sum_sq_smooth_le
#print axioms Erdos142Lean.CapSet.BigJump.sum_sq_sub_eq
-- Erdos142Lean.CapSet.BigJumpLabel
#print axioms Erdos142Lean.CapSet.BigJump.dim_lt_of_heavy_threeAPFree
#print axioms Erdos142Lean.CapSet.BigJump.sq_sum_le_four_mul_card_heavy
#print axioms Erdos142Lean.CapSet.BigJump.threeAPFree_graph
#print axioms Erdos142Lean.CapSet.BigJump.threeAPFree_of_fibres
-- Erdos142Lean.CapSet.BigJumpMixture
#print axioms Erdos142Lean.CapSet.BigJump.card_mul_card_le_card_mul_card_periods
#print axioms Erdos142Lean.CapSet.BigJump.conv_zero_eq
#print axioms Erdos142Lean.CapSet.BigJump.div_one_add_le
#print axioms Erdos142Lean.CapSet.BigJump.le_conv
#print axioms Erdos142Lean.CapSet.BigJump.local_gain_mono
#print axioms Erdos142Lean.CapSet.BigJump.mul_sum_le_sum_conv
#print axioms Erdos142Lean.CapSet.BigJump.relative_step_of_cover
-- Erdos142Lean.CapSet.BigJumpPair
#print axioms Erdos142Lean.CapSet.BigJump.crossOverlap.congr_simp
#print axioms Erdos142Lean.CapSet.BigJump.crossOverlap_sq_le
#print axioms Erdos142Lean.CapSet.BigJump.neg_mem_diffFibre
#print axioms Erdos142Lean.CapSet.BigJump.selfOverlap_eq_sum_fibre
#print axioms Erdos142Lean.CapSet.BigJump.sum_cosetCount_mul
#print axioms Erdos142Lean.CapSet.BigJump.threeAPFree_diffFibre
-- Erdos142Lean.CapSet.BigJumpRelative
#print axioms Erdos142Lean.CapSet.BigJump.card_filter_sub_mem_and'
#print axioms Erdos142Lean.CapSet.BigJump.card_levelSet_mul_add_ge
#print axioms Erdos142Lean.CapSet.BigJump.card_mul_cosetCount_sq_le
#print axioms Erdos142Lean.CapSet.BigJump.card_mul_selfOverlap_eq_sum
#print axioms Erdos142Lean.CapSet.BigJump.card_mul_translateOverlap_eq
#print axioms Erdos142Lean.CapSet.BigJump.relative_step_of_local
#print axioms Erdos142Lean.CapSet.BigJump.relative_step_of_local_avg
#print axioms Erdos142Lean.CapSet.BigJump.repCount.congr_simp
#print axioms Erdos142Lean.CapSet.BigJump.repCount_le
#print axioms Erdos142Lean.CapSet.BigJump.selfOverlap_eq_sum_repCount
#print axioms Erdos142Lean.CapSet.BigJump.selfOverlap_restrict_eq
#print axioms Erdos142Lean.CapSet.BigJump.sum_cosetCount
#print axioms Erdos142Lean.CapSet.BigJump.sum_sq_conv_le_l1
#print axioms Erdos142Lean.CapSet.BigJump.sum_sq_cosetCount_light_le
#print axioms Erdos142Lean.CapSet.BigJump.sum_weight_translateOverlap_le
#print axioms Erdos142Lean.CapSet.BigJump.translateOverlap.congr_simp
#print axioms Erdos142Lean.CapSet.BigJump.translateOverlap_le_selfOverlap
#print axioms Erdos142Lean.CapSet.BigJump.two_mul_sum_sq_light_le
-- Erdos142Lean.CapSet.CapturedDeficiency
#print axioms Erdos142Lean.Captured.card_filter_sub_mem_K
#print axioms Erdos142Lean.Captured.sum_sum_mul_neg_add
#print axioms Erdos142Lean.Captured.sum_sum_mul_neg_add'
#print axioms Erdos142Lean.Captured.sum_sum_neg_add
-- Erdos142Lean.CapSet.ChevalleyQuad
#print axioms Erdos142Lean.Isotropic.eval_coordPoly
#print axioms Erdos142Lean.Isotropic.totalDegree_coordPoly
-- Erdos142Lean.CapSet.CovariantPeriods
#print axioms Erdos142Lean.CapSet.BigJump.PieceSupply.cov
-- Erdos142Lean.CapSet.DichotomyD
#print axioms Erdos142Lean.CapSet.BigJump.card_energy_ge_mul_le
#print axioms Erdos142Lean.CapSet.BigJump.corr_det_le_one
#print axioms Erdos142Lean.CapSet.BigJump.exists_piece_ge_add
#print axioms Erdos142Lean.CapSet.BigJump.exists_piece_mul_sub_ge
#print axioms Erdos142Lean.CapSet.BigJump.exists_second_diff_nonpos
#print axioms Erdos142Lean.CapSet.BigJump.sum_mul_invariant_eq_avg
#print axioms Erdos142Lean.CapSet.BigJump.sum_second_diff_eq_zero
-- Erdos142Lean.CapSet.FourierIncrement
#print axioms Erdos142Lean.CapSet.BigJump.exists_phase_increment
#print axioms Erdos142Lean.CapSet.BigJump.exists_phase_increment_zmod
#print axioms Erdos142Lean.CapSet.BigJump.normaliser_sub_one_le
#print axioms Erdos142Lean.CapSet.BigJump.normaliser_sub_one_le_theta
#print axioms Erdos142Lean.CapSet.BigJump.one_ne_neg_one_zmod
#print axioms Erdos142Lean.CapSet.BigJump.sum_char_mul
#print axioms Erdos142Lean.CapSet.BigJump.sum_char_mulShift
#print axioms Erdos142Lean.CapSet.BigJump.sum_norm_sq_charSum
#print axioms Erdos142Lean.CapSet.BigJump.sum_norm_sq_charSum_ge
#print axioms Erdos142Lean.CapSet.BigJump.sum_sub_shift
#print axioms Erdos142Lean.CapSet.BigJump.sum_subgroup_char
#print axioms Erdos142Lean.CapSet.BigJump.twisted_periodization_pos
-- Erdos142Lean.CapSet.GaussianChang
#print axioms Erdos142Lean.CapSet.BigJump.avg_le_log_sum_exp_add
#print axioms Erdos142Lean.CapSet.BigJump.card_narrow_le
#print axioms Erdos142Lean.CapSet.BigJump.card_weight_le_of_sum
#print axioms Erdos142Lean.CapSet.BigJump.exp_avg_le_avg_exp
#print axioms Erdos142Lean.CapSet.BigJump.sum_sum_mul_kernel_le
-- Erdos142Lean.CapSet.GaussianChangIter
#print axioms Erdos142Lean.CapSet.BigJump.avg_period_le
#print axioms Erdos142Lean.CapSet.BigJump.card_good_ge
#print axioms Erdos142Lean.CapSet.BigJump.exists_phase_gain
#print axioms Erdos142Lean.CapSet.BigJump.exists_short_of_mass
#print axioms Erdos142Lean.CapSet.BigJump.exists_terminal_reachIn
#print axioms Erdos142Lean.CapSet.BigJump.isPeriodSet_mono
#print axioms Erdos142Lean.CapSet.BigJump.iter_count_le
#print axioms Erdos142Lean.CapSet.BigJump.one_sub_le_exp_neg
#print axioms Erdos142Lean.CapSet.BigJump.prod_const_shrink_ge
-- Erdos142Lean.CapSet.GaussianWidth
#print axioms Erdos142Lean.CapSet.BigJump.exists_translate_ge
#print axioms Erdos142Lean.CapSet.BigJump.gaussianReal_conv_list
#print axioms Erdos142Lean.CapSet.BigJump.gaussianReal_eq_conv_of_le
#print axioms Erdos142Lean.CapSet.BigJump.prod_one_add_inv_sq_le
#print axioms Erdos142Lean.CapSet.BigJump.sq_add_sum_sq_div_le
#print axioms Erdos142Lean.CapSet.BigJump.sum_inv_sq_le
#print axioms Erdos142Lean.CapSet.BigJump.sum_mul_conv_eq
-- Erdos142Lean.CapSet.GraphIncrement
#print axioms Erdos142Lean.NormGraph.card_filter_graph
#print axioms Erdos142Lean.NormGraph.normMap_add
#print axioms Erdos142Lean.NormGraph.normMap_smul
-- Erdos142Lean.CapSet.Isotropic
#print axioms Erdos142Lean.Isotropic.exists_extend
#print axioms Erdos142Lean.Isotropic.exists_zero_of_three_le
#print axioms Erdos142Lean.Isotropic.map_add'
#print axioms Erdos142Lean.Isotropic.map_three
-- Erdos142Lean.CapSet.LevelSetIncrement
#print axioms Erdos142Lean.Isotropic.card_filter_rsub_mem
#print axioms Erdos142Lean.Isotropic.card_filter_sub_mem
#print axioms Erdos142Lean.Isotropic.finrank_le_inf_ker_add_one
-- Erdos142Lean.CapSet.Meshulam
#print axioms Erdos142Lean.Meshulam.cap_triple
#print axioms Erdos142Lean.Meshulam.exists_cap_in_ker
#print axioms Erdos142Lean.Meshulam.exists_increment
#print axioms Erdos142Lean.Meshulam.fiber_sum
#print axioms Erdos142Lean.Meshulam.meshulam
#print axioms Erdos142Lean.Meshulam.meshulam_finrank
#print axioms Erdos142Lean.Meshulam.meshulam_iter_arith
#print axioms Erdos142Lean.Meshulam.meshulam_nat_div
#print axioms Erdos142Lean.Meshulam.meshulam_real
#print axioms Erdos142Lean.Meshulam.neg_three_mul_prod_le
#print axioms Erdos142Lean.Meshulam.pair_fiber
#print axioms Erdos142Lean.Meshulam.sum_dual_pair
#print axioms Erdos142Lean.Meshulam.sum_dual_triple
#print axioms Erdos142Lean.Meshulam.sum_fiberCard
#print axioms Erdos142Lean.Meshulam.three_mul_mul_add_le
#print axioms Erdos142Lean.Meshulam.three_pow_ge
#print axioms Erdos142Lean.Meshulam.triple_fiber
#print axioms Erdos142Lean.Meshulam.zmod_three_facts
-- Erdos142Lean.CapSet.NormGraph
#print axioms Erdos142Lean.NormGraph.card_graph
#print axioms Erdos142Lean.NormGraph.eq_zero_of_add_self
#print axioms Erdos142Lean.NormGraph.fiberCard_graph
#print axioms Erdos142Lean.NormGraph.sum_graph
#print axioms Erdos142Lean.NormGraph.three_mul_card_fiber
-- Erdos142Lean.CapSet.NormGraphGF
#print axioms Erdos142Lean.NormGraph.card_roots_le
#print axioms Erdos142Lean.NormGraph.frob_add
#print axioms Erdos142Lean.NormGraph.frob_smul
#print axioms Erdos142Lean.NormGraph.normMap.congr_simp
#print axioms Erdos142Lean.NormGraph.normMap_anis
#print axioms Erdos142Lean.NormGraph.normMap_flat
#print axioms Erdos142Lean.NormGraph.normMap_poly
#print axioms Erdos142Lean.NormGraph.pow_qq
#print axioms Erdos142Lean.NormGraph.relTrace.congr_simp
#print axioms Erdos142Lean.NormGraph.relTrace_surjective
-- Erdos142Lean.CapSet.RouteB
#print axioms Erdos142Lean.CapSet.BigJump.card_late_le
#print axioms Erdos142Lean.CapSet.BigJump.sq_div_le_sub_log_one_add
#print axioms Erdos142Lean.CapSet.BigJump.sub_log_one_add_le_sq
-- Erdos142Lean.CapSet.StatementZ
#print axioms Erdos142Lean.CapSet.BigJump.sum_cube_ge_add_var
#print axioms Erdos142Lean.CapSet.BigJump.exists_piece_local_deficit
#print axioms Erdos142Lean.CapSet.BigJump.exists_piece_local_deficit3
#print axioms Erdos142Lean.CapSet.BigJump.sum_loss_le_of_paid

-- Erdos142Lean.CapSet.AnnulusCost
#print axioms Erdos142Lean.CapSet.BigJump.sum_frame_quad_eq
#print axioms Erdos142Lean.CapSet.BigJump.captured_weight_le
#print axioms Erdos142Lean.CapSet.BigJump.trace_le_of_frame
#print axioms Erdos142Lean.CapSet.BigJump.sum_log_inv_diag_ge_of_frame
#print axioms Erdos142Lean.CapSet.BigJump.exists_shell_mass_ge

-- Erdos142Lean.CapSet.DiffuseAmortise
#print axioms Erdos142Lean.CapSet.BigJump.card_mul_le_of_potential
#print axioms Erdos142Lean.CapSet.BigJump.card_mul_log_le_of_growth
#print axioms Erdos142Lean.CapSet.BigJump.sum_kl_le_chi_sq
#print axioms Erdos142Lean.CapSet.BigJump.log_div_le_of_clear
#print axioms Erdos142Lean.CapSet.BigJump.card_le_of_cost

-- Erdos142Lean.CapSet.CountSplit
#print axioms Erdos142Lean.CapSet.BigJump.norm_sum_sq_mul_le
#print axioms Erdos142Lean.CapSet.BigJump.norm_count_sub_le_of_split
#print axioms Erdos142Lean.CapSet.BigJump.mul_le_deficit_iff
#print axioms Erdos142Lean.CapSet.BigJump.single_le_sum_conv
#print axioms Erdos142Lean.CapSet.BigJump.deficit_carried
#print axioms Erdos142Lean.CapSet.BigJump.sum_mul_mul_ge_of_no_mismatch
#print axioms Erdos142Lean.CapSet.BigJump.tbGw_pos
#print axioms Erdos142Lean.CapSet.BigJump.tbGw_neg
#print axioms Erdos142Lean.CapSet.BigJump.summable_tbGw
#print axioms Erdos142Lean.CapSet.BigJump.one_le_tbTheta
#print axioms Erdos142Lean.CapSet.BigJump.summable_tbPsi_term
#print axioms Erdos142Lean.CapSet.BigJump.tbPsi_nonneg
#print axioms Erdos142Lean.CapSet.BigJump.le_tbPsi
#print axioms Erdos142Lean.CapSet.BigJump.exp_le_tbPsi_one
#print axioms Erdos142Lean.CapSet.BigJump.exp_le_tbPsi_neg_one
#print axioms Erdos142Lean.CapSet.BigJump.tbPsi_neg
#print axioms Erdos142Lean.CapSet.BigJump.sum_tsum_residue
#print axioms Erdos142Lean.CapSet.BigJump.sum_tbPsi
#print axioms Erdos142Lean.CapSet.BigJump.tbPsi_zero_lt
#print axioms Erdos142Lean.CapSet.BigJump.stdAddChar_intCast_mul
#print axioms Erdos142Lean.CapSet.BigJump.tbFacC_eq_tsum
#print axioms Erdos142Lean.CapSet.BigJump.summable_shifted_gauss
#print axioms Erdos142Lean.CapSet.BigJump.tbFacC_poisson
#print axioms Erdos142Lean.CapSet.BigJump.ofReal_tbFac
#print axioms Erdos142Lean.CapSet.BigJump.tbFac_fourier
#print axioms Erdos142Lean.CapSet.BigJump.tbFac_pos
#print axioms Erdos142Lean.CapSet.BigJump.tbFac_le
#print axioms Erdos142Lean.CapSet.BigJump.ThetaData.wt_pos
#print axioms Erdos142Lean.CapSet.BigJump.ThetaData.sum_wt_pos
#print axioms Erdos142Lean.CapSet.BigJump.ThetaData.wt_birth
#print axioms Erdos142Lean.CapSet.BigJump.glcKappa0_pos
#print axioms Erdos142Lean.CapSet.BigJump.glcKappa0_le_one
#print axioms Erdos142Lean.CapSet.BigJump.relRatio_le_one
#print axioms Erdos142Lean.CapSet.BigJump.centred_sum_eq
#print axioms Erdos142Lean.CapSet.BigJump.glc_step
#print axioms Erdos142Lean.CapSet.BigJump.GLCSystem.reachIn_smooth
#print axioms Erdos142Lean.CapSet.BigJump.GLCSystem.step_gain
#print axioms Erdos142Lean.CapSet.BigJump.GLCSystem.glc_iterate
#print axioms Erdos142Lean.CapSet.BigJump.glc_final_radius
#print axioms Erdos142Lean.CapSet.BigJump.glc_assembled
#print axioms Erdos142Lean.CapSet.BigJump.exists_relRatio_ge_of_mixture
#print axioms Erdos142Lean.CapSet.BigJump.GLCQuotient.exists_good_comp

-- Erdos142Lean.CapSet.KmSpectrum
#print axioms Erdos142Lean.CapSet.BigJump.sum_pairs_siftSet_weight
#print axioms Erdos142Lean.CapSet.BigJump.sum_normSq_siftSet
#print axioms Erdos142Lean.CapSet.BigJump.sum_weight_le_of_markov
#print axioms Erdos142Lean.CapSet.BigJump.card_mul_le_of_mixture
#print axioms Erdos142Lean.CapSet.BigJump.sum_mul_mul_le_split

-- Erdos142Lean.CapSet.ThetaBohrSpectral
#print axioms Erdos142Lean.CapSet.BigJump.addChar_sum_eq_prod
#print axioms Erdos142Lean.CapSet.BigJump.sum_stdAddChar_mul
#print axioms Erdos142Lean.CapSet.BigJump.sum_wt_char
#print axioms Erdos142Lean.CapSet.BigJump.tbPsi_pos
#print axioms Erdos142Lean.CapSet.BigJump.one_le_tbPsi_zero
#print axioms Erdos142Lean.CapSet.BigJump.rpow_eq_mul_rpow_sub_one
#print axioms Erdos142Lean.CapSet.BigJump.tbPsi_rpow_le
#print axioms Erdos142Lean.CapSet.BigJump.tbP_pos
#print axioms Erdos142Lean.CapSet.BigJump.one_le_tbP_zero
#print axioms Erdos142Lean.CapSet.BigJump.tbP_rpow_le
#print axioms Erdos142Lean.CapSet.BigJump.zero_mem_tbCoset
#print axioms Erdos142Lean.CapSet.BigJump.tbP_le_tbT
#print axioms Erdos142Lean.CapSet.BigJump.norm_sum_wt_char_le
#print axioms Erdos142Lean.CapSet.BigJump.sum_wt_ge
#print axioms Erdos142Lean.CapSet.BigJump.sum_pf_char
#print axioms Erdos142Lean.CapSet.BigJump.sum_pf
#print axioms Erdos142Lean.CapSet.BigJump.tbT_le_zero
#print axioms Erdos142Lean.CapSet.BigJump.tbT_zero_pos
#print axioms Erdos142Lean.CapSet.BigJump.norm_nrmHat_wt_le
#print axioms Erdos142Lean.CapSet.BigJump.tbExt_restrict
#print axioms Erdos142Lean.CapSet.BigJump.tbQ_emb
#print axioms Erdos142Lean.CapSet.BigJump.exp_mul_tbQ_emb
#print axioms Erdos142Lean.CapSet.BigJump.sum_exp_tbQ
#print axioms Erdos142Lean.CapSet.BigJump.sum_exp_half_tbQ_le
#print axioms Erdos142Lean.CapSet.BigJump.nrmHat_pf
#print axioms Erdos142Lean.CapSet.BigJump.capture_pf
#print axioms Erdos142Lean.CapSet.BigJump.glc_assembled_theta
#print axioms Erdos142Lean.CapSet.BigJump.thetaGLCSpectral

-- Erdos142Lean.CapSet.ScaleProfile
#print axioms Erdos142Lean.CapSet.BigJump.prod_range_ratio
#print axioms Erdos142Lean.CapSet.BigJump.exists_level_ratio_ge
#print axioms Erdos142Lean.CapSet.BigJump.one_add_sum_le_prod

-- Erdos142Lean.CapSet.BlobTransfer
#print axioms Erdos142Lean.CapSet.BigJump.sum_mul_selfConv_eq
#print axioms Erdos142Lean.CapSet.BigJump.sum_mul_selfConv_ge
#print axioms Erdos142Lean.CapSet.BigJump.div_one_add_le_log_one_add
#print axioms Erdos142Lean.CapSet.BigJump.exp_sum_sub_sq_le_prod
#print axioms Erdos142Lean.CapSet.BigJump.le_or_le_of_mul_ge
#print axioms Erdos142Lean.CapSet.BigJump.final_radius_core
#print axioms Erdos142Lean.CapSet.BigJump.theta_final_radius
#print axioms Erdos142Lean.CapSet.BigJump.tbSmooth_phase_iff
#print axioms Erdos142Lean.CapSet.BigJump.ThetaQ.reachIn_val
#print axioms Erdos142Lean.CapSet.BigJump.glc_theta
#print axioms Erdos142Lean.CapSet.BigJump.ThetaQMix.exists_good
#print axioms Erdos142Lean.CapSet.BigJump.exists_relRatio_ge_of_tsum_mixture
#print axioms Erdos142Lean.CapSet.BigJump.tbG_pos
#print axioms Erdos142Lean.CapSet.BigJump.tbFac_eq_tbG
#print axioms Erdos142Lean.CapSet.BigJump.gauss_mul_gauss
#print axioms Erdos142Lean.CapSet.BigJump.tbG_mul_tbG

-- Erdos142Lean.CapSet.ThetaBohrGeneral
#print axioms Erdos142Lean.CapSet.BigJump.sum_char_of_expansion
#print axioms Erdos142Lean.CapSet.BigJump.GData.sum_wt_char
#print axioms Erdos142Lean.CapSet.BigJump.GData.norm_sum_wt_char_le
#print axioms Erdos142Lean.CapSet.BigJump.GData.sum_wt_ge
#print axioms Erdos142Lean.CapSet.BigJump.GData.gT_nonneg
#print axioms Erdos142Lean.CapSet.BigJump.GData.gT_zero_pos
#print axioms Erdos142Lean.CapSet.BigJump.GData.sum_pfwt_char
#print axioms Erdos142Lean.CapSet.BigJump.GData.sum_pfwt
#print axioms Erdos142Lean.CapSet.BigJump.GData.gT_le_zero
#print axioms Erdos142Lean.CapSet.BigJump.GData.nrmHat_pfwt
#print axioms Erdos142Lean.CapSet.BigJump.GData.exp_mul_gQ
#print axioms Erdos142Lean.CapSet.BigJump.GData.sum_exp_gQ
#print axioms Erdos142Lean.CapSet.BigJump.GData.norm_nrmHat_wt_le
#print axioms Erdos142Lean.CapSet.BigJump.GData.sum_exp_half_gQ_le
#print axioms Erdos142Lean.CapSet.BigJump.GData.capture
#print axioms Erdos142Lean.CapSet.BigJump.GData.sum_wt_pos
#print axioms Erdos142Lean.CapSet.BigJump.GData.final_radius
#print axioms Erdos142Lean.CapSet.BigJump.GQ.reachIn_val
#print axioms Erdos142Lean.CapSet.BigJump.glc_general
#print axioms Erdos142Lean.CapSet.BigJump.ThetaData.wt_expand
#print axioms Erdos142Lean.CapSet.BigJump.GData.ofTheta_wt
#print axioms Erdos142Lean.CapSet.BigJump.GData.ofTheta_smooth_iff
#print axioms Erdos142Lean.CapSet.BigJump.point_expansion
#print axioms Erdos142Lean.CapSet.BigJump.gPoint_smooth
#print axioms Erdos142Lean.CapSet.BigJump.relRatio_gPoint
#print axioms Erdos142Lean.CapSet.BigJump.relRatio_le_one'
#print axioms Erdos142Lean.CapSet.BigJump.glc_general_point
#print axioms Erdos142Lean.CapSet.BigJump.gColl_gPoint
#print axioms Erdos142Lean.CapSet.BigJump.GQSized.reachIn_size
#print axioms Erdos142Lean.CapSet.BigJump.glc_general_sized
#print axioms Erdos142Lean.CapSet.BigJump.summable_tbG_merge
#print axioms Erdos142Lean.CapSet.BigJump.tbG_prod_mixture

-- Erdos142Lean.CapSet.ThetaBohrForm
#print axioms Erdos142Lean.CapSet.BigJump.summable_gauss_shift
#print axioms Erdos142Lean.CapSet.BigJump.cexp_gauss_split
#print axioms Erdos142Lean.CapSet.BigJump.cexp_gauss_dual
#print axioms Erdos142Lean.CapSet.BigJump.norm_cexp_real
#print axioms Erdos142Lean.CapSet.BigJump.re_cexp_real
#print axioms Erdos142Lean.CapSet.BigJump.gauss_poisson_cos
#print axioms Erdos142Lean.CapSet.BigJump.gauss_shift_le
#print axioms Erdos142Lean.CapSet.BigJump.gq_cons
#print axioms Erdos142Lean.CapSet.BigJump.sum_cons_mul
#print axioms Erdos142Lean.CapSet.BigJump.summable_gq
#print axioms Erdos142Lean.CapSet.BigJump.norm_exp_mul_cos_le
#print axioms Erdos142Lean.CapSet.BigJump.tsum_gq_cos_nonneg
#print axioms Erdos142Lean.CapSet.BigJump.gq_zero
#print axioms Erdos142Lean.CapSet.BigJump.gq_neg
#print axioms Erdos142Lean.CapSet.BigJump.gq_smul
#print axioms Erdos142Lean.CapSet.BigJump.tsum_rpow_le
#print axioms Erdos142Lean.CapSet.BigJump.form_tail_le
#print axioms Erdos142Lean.CapSet.BigJump.im_cexp_real
#print axioms Erdos142Lean.CapSet.BigJump.summable_formP_term
#print axioms Erdos142Lean.CapSet.BigJump.formP_pos
#print axioms Erdos142Lean.CapSet.BigJump.formP_rpow_le
#print axioms Erdos142Lean.CapSet.BigJump.summable_formTermC
#print axioms Erdos142Lean.CapSet.BigJump.formTheta_eq_re
#print axioms Erdos142Lean.CapSet.BigJump.formTermC_im_neg
#print axioms Erdos142Lean.CapSet.BigJump.formThetaC_ofReal
#print axioms Erdos142Lean.CapSet.BigJump.formTheta_nonneg
#print axioms Erdos142Lean.CapSet.BigJump.summable_formCoeff_term
#print axioms Erdos142Lean.CapSet.BigJump.norm_formCoeff_le
#print axioms Erdos142Lean.CapSet.BigJump.re_formCoeff_zero
#print axioms Erdos142Lean.CapSet.BigJump.stdAddChar_int_sum
#print axioms Erdos142Lean.CapSet.BigJump.formTermC_shift
#print axioms Erdos142Lean.CapSet.BigJump.formTheta_expansion
#print axioms Erdos142Lean.CapSet.BigJump.formCoeff_zero_phase
#print axioms Erdos142Lean.CapSet.BigJump.GData.ofForm_wt

-- Erdos142Lean.CapSet.ThetaBohrCoord
#print axioms Erdos142Lean.CapSet.BigJump.intPairing_apply
#print axioms Erdos142Lean.CapSet.BigJump.exists_int_pairing_eq_gcd
#print axioms Erdos142Lean.CapSet.BigJump.exists_int_pairing_eq_one
#print axioms Erdos142Lean.CapSet.BigJump.gcd_eq_one_iff_exists_pairing
#print axioms Erdos142Lean.CapSet.BigJump.exists_basis_of_primitive
#print axioms Erdos142Lean.CapSet.BigJump.lowerInv_isLowerTriangular
#print axioms Erdos142Lean.CapSet.BigJump.lower_isLowerTriangular
#print axioms Erdos142Lean.CapSet.BigJump.lower_diag_ne_zero
#print axioms Erdos142Lean.CapSet.BigJump.lower_transpose_isUnit_det
#print axioms Erdos142Lean.CapSet.BigJump.realForm_eq_ldl
#print axioms Erdos142Lean.CapSet.BigJump.diagEntries_pos
#print axioms Erdos142Lean.CapSet.BigJump.formDiag_pos
#print axioms Erdos142Lean.CapSet.BigJump.sum_off_zero
#print axioms Erdos142Lean.CapSet.BigJump.sum_off_succ
#print axioms Erdos142Lean.CapSet.BigJump.gq_eq_sum
#print axioms Erdos142Lean.CapSet.BigJump.lower_transpose_mulVec
#print axioms Erdos142Lean.CapSet.BigJump.sum_formOff_eq
#print axioms Erdos142Lean.CapSet.BigJump.matrixForm_eq_gq
#print axioms Erdos142Lean.CapSet.BigJump.formTheta_fibre
#print axioms Erdos142Lean.CapSet.BigJump.formTheta_fibre_relation
#print axioms Erdos142Lean.CapSet.BigJump.tsum_gq_le_prod
#print axioms Erdos142Lean.CapSet.BigJump.form_tail_le_prod

-- Erdos142Lean.CapSet.MidTransfer
#print axioms Erdos142Lean.CapSet.BigJump.apCount_sub_eq
#print axioms Erdos142Lean.CapSet.BigJump.apCount_eq_sum_sum
#print axioms Erdos142Lean.CapSet.BigJump.abs_apCount_le
#print axioms Erdos142Lean.CapSet.BigJump.sum_sq_le_of_le_majorant
#print axioms Erdos142Lean.CapSet.BigJump.sum_mul_conv_eq_sum_sift

-- Erdos142Lean.CapSet.RelativeStep
#print axioms Erdos142Lean.CapSet.BigJump.sum_pow_le_of_le_majorant
#print axioms Erdos142Lean.CapSet.BigJump.sum_mul_le_of_le_majorant
#print axioms Erdos142Lean.CapSet.BigJump.sum_pow_four_le_sq_mul
#print axioms Erdos142Lean.CapSet.BigJump.sum_sum_pow_eq
#print axioms Erdos142Lean.CapSet.BigJump.sum_mul_sub_sq_eq
#print axioms Erdos142Lean.CapSet.BigJump.exists_lt_of_lt_sum_mul

-- Erdos142Lean.CapSet.WeightedSifting
#print axioms Erdos142Lean.CapSet.BigJump.sum_pi_prod_eq_pow
#print axioms Erdos142Lean.CapSet.BigJump.sum_sub_eq
#print axioms Erdos142Lean.CapSet.BigJump.sum_wSift
#print axioms Erdos142Lean.CapSet.BigJump.sum_sub_mul_sub
#print axioms Erdos142Lean.CapSet.BigJump.sum_pairs_wSift
#print axioms Erdos142Lean.CapSet.BigJump.wSift_nonneg
#print axioms Erdos142Lean.CapSet.BigJump.exists_wSift
#print axioms Erdos142Lean.CapSet.BigJump.sum_add_eq
#print axioms Erdos142Lean.CapSet.BigJump.sum_wAc_mul_pow_eq
#print axioms Erdos142Lean.CapSet.BigJump.sum_wAc_mul_pow_nonneg
#print axioms Erdos142Lean.CapSet.BigJump.sum_pi_prod_mul_apply
#print axioms Erdos142Lean.CapSet.BigJump.sum_pi_prod_mul_mul_apply
#print axioms Erdos142Lean.CapSet.BigJump.sum_pi_prod_sq_sum_eq
#print axioms Erdos142Lean.CapSet.BigJump.sum_mul_cos_ge

-- Erdos142Lean.CapSet.EnergyRefine
#print axioms Erdos142Lean.CapSet.BigJump.sum_filter_pow_four_le
#print axioms Erdos142Lean.CapSet.BigJump.exists_ge_sum_sq_div
#print axioms Erdos142Lean.CapSet.BigJump.pow_mul_log_le
#print axioms Erdos142Lean.CapSet.BigJump.card_filter_mul_log_le
#print axioms Erdos142Lean.CapSet.BigJump.exists_le_of_sum_le

-- Erdos142Lean.CapSet.CascadeCombine
#print axioms Erdos142Lean.CapSet.BigJump.apCount_add
#print axioms Erdos142Lean.CapSet.BigJump.apCount_sum
#print axioms Erdos142Lean.CapSet.BigJump.one_add_le_one_add_div_pow
#print axioms Erdos142Lean.CapSet.BigJump.prod_one_add_le_pow_card
#print axioms Erdos142Lean.CapSet.BigJump.sum_mul_weighted_eq
#print axioms Erdos142Lean.CapSet.BigJump.sum_pow_filter_add

-- Erdos142Lean.CapSet.CascadeRank
#print axioms Erdos142Lean.CapSet.BigJump.exists_max_sum_card
#print axioms Erdos142Lean.CapSet.BigJump.sum_max_card_ge
#print axioms Erdos142Lean.CapSet.BigJump.Dissociated.subset
#print axioms Erdos142Lean.CapSet.BigJump.exists_relation_of_not_dissociated

-- Erdos142Lean.CapSet.DFullPaid
#print axioms Erdos142Lean.CapSet.BigJump.paid_uniform_two_pow
#print axioms Erdos142Lean.CapSet.BigJump.le_inv_iff_mul_le_one
#print axioms Erdos142Lean.CapSet.BigJump.paid_volume_two_pow
#print axioms Erdos142Lean.CapSet.BigJump.unpaid_volume_of_pow_lt
#print axioms Erdos142Lean.CapSet.BigJump.unpaid_volume_of_one_add_lt

-- Erdos142Lean.CapSet.RaghavanVolume
#print axioms Erdos142Lean.CapSet.BigJump.prod_succ_div_eq
#print axioms Erdos142Lean.CapSet.BigJump.paid_radius_chain
#print axioms Erdos142Lean.CapSet.BigJump.radius_chain_of_log_gain
#print axioms Erdos142Lean.CapSet.BigJump.volume_exp_eq
#print axioms Erdos142Lean.CapSet.BigJump.volume_exp_le_of_const_radius
#print axioms Erdos142Lean.CapSet.BigJump.volume_exp_le_of_log_radius
#print axioms Erdos142Lean.CapSet.BigJump.two_pow_neg_le_of_exp_pow_six
#print axioms Erdos142Lean.CapSet.BigJump.cs_xi_log_le
#print axioms Erdos142Lean.CapSet.BigJump.cs_xi_log_le_of_logK
#print axioms Erdos142Lean.CapSet.BigJump.rank_succ_le
#print axioms Erdos142Lean.CapSet.BigJump.rank_chain_geom_le
#print axioms Erdos142Lean.CapSet.BigJump.rank_add_const_le
#print axioms Erdos142Lean.CapSet.BigJump.one_add_mul_sq_pow_le
#print axioms Erdos142Lean.CapSet.BigJump.volume_exp_le_of_held_rank
#print axioms Erdos142Lean.CapSet.BigJump.two_pow_neg_le_of_exp_rpow
#print axioms Erdos142Lean.CapSet.BigJump.pow_dilate_ratio
#print axioms Erdos142Lean.CapSet.BigJump.pow_dilate_ratio_exp
#print axioms Erdos142Lean.CapSet.BigJump.pow_dilate_ratio_independent
#print axioms Erdos142Lean.CapSet.BigJump.pow_product_dilate_ratio
#print axioms Erdos142Lean.CapSet.BigJump.volume_exp_le_of_spectral_rank
#print axioms Erdos142Lean.CapSet.BigJump.volume_exp_le_of_full_rank_const
#print axioms Erdos142Lean.CapSet.BigJump.rank_add_pow_le_of_steps
#print axioms Erdos142Lean.CapSet.BigJump.volume_exp_le_of_bounded_radius
#print axioms Erdos142Lean.CapSet.BigJump.prod_width_ratio
#print axioms Erdos142Lean.CapSet.BigJump.reshape_volume_eq_of_prod
#print axioms Erdos142Lean.CapSet.BigJump.reshape_two_dir_balance
#print axioms Erdos142Lean.CapSet.BigJump.inherited_density_of_coarser
#print axioms Erdos142Lean.CapSet.BigJump.inherited_density_of_coarser_le
#print axioms Erdos142Lean.CapSet.BigJump.inherited_density_of_rank_drop
#print axioms Erdos142Lean.CapSet.BigJump.harmonic_all_dir_ratio
#print axioms Erdos142Lean.CapSet.BigJump.harmonic_all_dir_cost
#print axioms Erdos142Lean.CapSet.BigJump.harmonic_one_dir_ratio
#print axioms Erdos142Lean.CapSet.BigJump.sum_mul_pow_le_of_le
#print axioms Erdos142Lean.CapSet.BigJump.log_inv_measure_le_of_moment
#print axioms Erdos142Lean.CapSet.BigJump.box_rank_log_le_of_moment
#print axioms Erdos142Lean.CapSet.BigJump.rank_log_le_of_dilate_doubling
#print axioms Erdos142Lean.CapSet.BigJump.volume_exp_le_of_log_radius_small_rank
#print axioms Erdos142Lean.CapSet.BigJump.sum_rank_log_ge_of_shrink

-- Erdos142Lean.CapSet.SuperlevelBox
#print axioms Erdos142Lean.CapSet.BigJump.selfRep_le_card
#print axioms Erdos142Lean.CapSet.BigJump.sum_weight_selfRep_eq
#print axioms Erdos142Lean.CapSet.BigJump.exists_translate_weighted_ge
#print axioms Erdos142Lean.CapSet.BigJump.exists_translate_density_ge_of_mean
#print axioms Erdos142Lean.CapSet.BigJump.mean_ge_of_inner
#print axioms Erdos142Lean.CapSet.BigJump.superlevel_moment_ge
#print axioms Erdos142Lean.CapSet.BigJump.superlevel_weight_ge
#print axioms Erdos142Lean.CapSet.BigJump.window_log_cost_le
#print axioms Erdos142Lean.CapSet.BigJump.highpass_moment_ge
#print axioms Erdos142Lean.CapSet.BigJump.box_case_increment

-- Erdos142Lean.CapSet.HarmonicComb
#print axioms Erdos142Lean.CapSet.HarmonicComb.exp_tail_le
#print axioms Erdos142Lean.CapSet.HarmonicComb.comb_mass_le
#print axioms Erdos142Lean.CapSet.HarmonicComb.comb_numerator_ge
#print axioms Erdos142Lean.CapSet.HarmonicComb.comb_ratio_ge
#print axioms Erdos142Lean.CapSet.HarmonicComb.product_births
#print axioms Erdos142Lean.CapSet.HarmonicComb.exists_comb_births
#print axioms Erdos142Lean.CapSet.HarmonicComb.births_threshold_eq

-- Erdos142Lean.CapSet.ThetaBohrFormQ
#print axioms Erdos142Lean.CapSet.BigJump.funUnique_fin_one
#print axioms Erdos142Lean.CapSet.BigJump.formTheta_one
#print axioms Erdos142Lean.CapSet.BigJump.summable_formTheta1C
#print axioms Erdos142Lean.CapSet.BigJump.formTheta1_eq_re
#print axioms Erdos142Lean.CapSet.BigJump.cexp_gauss_eq
#print axioms Erdos142Lean.CapSet.BigJump.formTheta1_eq_tbFac
#print axioms Erdos142Lean.CapSet.BigJump.formTheta1_shift_term
#print axioms Erdos142Lean.CapSet.BigJump.stdAddChar_intCast_neg
#print axioms Erdos142Lean.CapSet.BigJump.formTheta1_eq_tbFac_shift
#print axioms Erdos142Lean.CapSet.BigJump.gq_cons_block
#print axioms Erdos142Lean.CapSet.BigJump.formTermC_cons_block
#print axioms Erdos142Lean.CapSet.BigJump.formTermC_one_funUnique
#print axioms Erdos142Lean.CapSet.BigJump.formTheta_block
#print axioms Erdos142Lean.CapSet.BigJump.FormData.appendL_zero_succ
#print axioms Erdos142Lean.CapSet.BigJump.FormData.wt_append
#print axioms Erdos142Lean.CapSet.BigJump.FormData.wt_birth
#print axioms Erdos142Lean.CapSet.BigJump.val_div_N_mem
#print axioms Erdos142Lean.CapSet.BigJump.tbFac_ge
#print axioms Erdos142Lean.CapSet.BigJump.gColl_le_one
#print axioms Erdos142Lean.CapSet.BigJump.GData.sum_wt_le
#print axioms Erdos142Lean.CapSet.BigJump.GData.sum_wt_sq_le_mass
#print axioms Erdos142Lean.CapSet.BigJump.gColl_ge_div_mass
#print axioms Erdos142Lean.CapSet.BigJump.formMass_le_prod
#print axioms Erdos142Lean.CapSet.BigJump.formDetSize_pos
#print axioms Erdos142Lean.CapSet.BigJump.prod_inv_sqrt_eq
#print axioms Erdos142Lean.CapSet.BigJump.formMass_le_det
#print axioms Erdos142Lean.CapSet.BigJump.FormData.wt_le_pack
#print axioms Erdos142Lean.CapSet.BigJump.FormData.gColl_ge_div_pack
#print axioms Erdos142Lean.CapSet.BigJump.birthCollK_eq
#print axioms Erdos142Lean.CapSet.BigJump.tbTheta_pos
#print axioms Erdos142Lean.CapSet.BigJump.birthCollK_pos
#print axioms Erdos142Lean.CapSet.BigJump.gColl_mul_ge
#print axioms Erdos142Lean.CapSet.BigJump.FormData.gColl_birth_ge
#print axioms Erdos142Lean.CapSet.BigJump.sum_formP
#print axioms Erdos142Lean.CapSet.BigJump.gT_ofForm_le_theta
#print axioms Erdos142Lean.CapSet.BigJump.FormData.theta_mass_le_of_packing
#print axioms Erdos142Lean.CapSet.BigJump.FormData.gSmooth_of_theta_mass
#print axioms Erdos142Lean.CapSet.BigJump.FormData.gSmooth_of_packing
#print axioms Erdos142Lean.CapSet.BigJump.FormData.dropFirst_γ
#print axioms Erdos142Lean.CapSet.BigJump.FormData.dropFirst_gT
#print axioms Erdos142Lean.CapSet.BigJump.FormData.dropFirst_gSmooth
#print axioms Erdos142Lean.CapSet.BigJump.FormData.exists_fibre_ratio_smooth

-- Erdos142Lean.CapSet.ThetaBohrBirthQ
#print axioms Erdos142Lean.CapSet.BigJump.cast_consEquiv
#print axioms Erdos142Lean.CapSet.BigJump.formP_block
#print axioms Erdos142Lean.CapSet.BigJump.FormData.append_c_pos
#print axioms Erdos142Lean.CapSet.BigJump.FormData.appendL_succ
#print axioms Erdos142Lean.CapSet.BigJump.FormData.P_append
#print axioms Erdos142Lean.CapSet.BigJump.FormData.gT_append
#print axioms Erdos142Lean.CapSet.BigJump.one_lt_tbPsi_zero
#print axioms Erdos142Lean.CapSet.BigJump.FormData.gT_append_split
#print axioms Erdos142Lean.CapSet.BigJump.FormData.gT_append_ge
#print axioms Erdos142Lean.CapSet.BigJump.FormData.append_not_smooth_of_tight
#print axioms Erdos142Lean.CapSet.BigJump.FormData.gSmooth_append_of_defect
#print axioms Erdos142Lean.CapSet.BigJump.FormData.gT_le_of_long
#print axioms Erdos142Lean.CapSet.BigJump.FormData.birthDefect_le_of_long
#print axioms Erdos142Lean.CapSet.BigJump.sum_wt_sq_pos_of_smooth
#print axioms Erdos142Lean.CapSet.BigJump.FormData.wt_birth_fun
#print axioms Erdos142Lean.CapSet.BigJump.glc_form_sized_births
#print axioms Erdos142Lean.CapSet.BigJump.FormData.gSmooth_append_of_long

-- Erdos142Lean.CapSet.BaselineCS
#print axioms Erdos142Lean.CapSet.BaselineCS.sum_conv_mul_conv
#print axioms Erdos142Lean.CapSet.BaselineCS.pair_sq_le
#print axioms Erdos142Lean.CapSet.BaselineCS.baseline_ge_of_pair
#print axioms Erdos142Lean.CapSet.BaselineCS.selfCorr_neg
#print axioms Erdos142Lean.CapSet.BaselineCS.pair_self_nonneg
#print axioms Erdos142Lean.CapSet.BaselineCS.pair_linear_ge

-- Erdos142Lean.CapSet.ThetaDivisible
#print axioms Erdos142Lean.CapSet.BigJump.pairTerm_nonneg
#print axioms Erdos142Lean.CapSet.BigJump.summable_pairTerm
#print axioms Erdos142Lean.CapSet.BigJump.tbPsi_mul_eq
#print axioms Erdos142Lean.CapSet.BigJump.offdiag_nonneg
#print axioms Erdos142Lean.CapSet.BigJump.tbPsi_add_le_mul
#print axioms Erdos142Lean.CapSet.BigJump.sq_ge_of_cast_eq
#print axioms Erdos142Lean.CapSet.BigJump.offdiag_le

-- Erdos142Lean.CapSet.ThetaBohrPlace
#print axioms Erdos142Lean.CapSet.BigJump.gqUpper_isUpperTriangular
#print axioms Erdos142Lean.CapSet.BigJump.gqUpper_diag
#print axioms Erdos142Lean.CapSet.BigJump.gqUpper_det
#print axioms Erdos142Lean.CapSet.BigJump.gqUpper_mulVec_injective
#print axioms Erdos142Lean.CapSet.BigJump.gqMatrix_posDef
#print axioms Erdos142Lean.CapSet.BigJump.gqUpper_mulVec
#print axioms Erdos142Lean.CapSet.BigJump.realForm_gqMatrix
#print axioms Erdos142Lean.CapSet.BigJump.matrixForm_gqMatrix
#print axioms Erdos142Lean.CapSet.BigJump.gq_single_zero
#print axioms Erdos142Lean.CapSet.BigJump.gq_eq_c0
#print axioms Erdos142Lean.CapSet.BigJump.basisMatℤ_det_isUnit
#print axioms Erdos142Lean.CapSet.BigJump.basisMat_det
#print axioms Erdos142Lean.CapSet.BigJump.basisMat_mulVec_injective
#print axioms Erdos142Lean.CapSet.BigJump.congrMat_posDef
#print axioms Erdos142Lean.CapSet.BigJump.basisMat_mulVec_single
#print axioms Erdos142Lean.CapSet.BigJump.matrixForm_congrMat
#print axioms Erdos142Lean.CapSet.BigJump.FormData.gram_posDef
#print axioms Erdos142Lean.CapSet.BigJump.FormData.rebasis_gamma0
#print axioms Erdos142Lean.CapSet.BigJump.FormData.exists_rebasis_relation
#print axioms Erdos142Lean.CapSet.BigJump.FormData.rebasis_c0
#print axioms Erdos142Lean.CapSet.BigJump.FormData.n_eq_pred_succ
#print axioms Erdos142Lean.CapSet.BigJump.formTheta_cast
#print axioms Erdos142Lean.CapSet.BigJump.formTheta_le_mass
#print axioms Erdos142Lean.CapSet.BigJump.wt_fibre_succ
#print axioms Erdos142Lean.CapSet.BigJump.FormData.dropFirst_c
#print axioms Erdos142Lean.CapSet.BigJump.FormData.dropFirst_L
#print axioms Erdos142Lean.CapSet.BigJump.Fin.cast_zero_of_eq
#print axioms Erdos142Lean.CapSet.BigJump.FormData.wt_fibre
#print axioms Erdos142Lean.CapSet.BigJump.FormData.exists_fibre_ratio
#print axioms Erdos142Lean.CapSet.BigJump.formDetSize_succ
#print axioms Erdos142Lean.CapSet.BigJump.formDetSize_drop
#print axioms Erdos142Lean.CapSet.BigJump.inv_sqrt_c_ge
#print axioms Erdos142Lean.CapSet.BigJump.formDetSize_cast
#print axioms Erdos142Lean.CapSet.BigJump.FormData.dropFirst_formDetSize
#print axioms Erdos142Lean.CapSet.BigJump.FormCoordQ.reachIn_val
#print axioms Erdos142Lean.CapSet.BigJump.FormCoordQ.reachIn_size
#print axioms Erdos142Lean.CapSet.BigJump.glc_form_sized

-- Erdos142Lean.CapSet.DustNeutral
#print axioms Erdos142Lean.CapSet.DustNeutral.odd_pow_eq_posPart_sub_negPart
#print axioms Erdos142Lean.CapSet.DustNeutral.even_pow_eq_posPart_add_negPart
#print axioms Erdos142Lean.CapSet.DustNeutral.posPart_le
#print axioms Erdos142Lean.CapSet.DustNeutral.negPart_odd_moment_le
#print axioms Erdos142Lean.CapSet.DustNeutral.pow_le_div_add
#print axioms Erdos142Lean.CapSet.DustNeutral.coarse_even_moment_le
#print axioms Erdos142Lean.CapSet.DustNeutral.deficit_transfer
#print axioms Erdos142Lean.CapSet.DustNeutral.sum_Ico_inv_sq_le
#print axioms Erdos142Lean.CapSet.DustNeutral.tail_sq_le
#print axioms Erdos142Lean.CapSet.DustNeutral.tail_sq_le_of_level
#print axioms Erdos142Lean.CapSet.DustNeutral.sum_shift
#print axioms Erdos142Lean.CapSet.DustNeutral.sum_double_shift
#print axioms Erdos142Lean.CapSet.DustNeutral.three_count_one_add

-- Erdos142Lean.CapSet.BigJumpLadder
#print axioms Erdos142Lean.CapSet.BigJumpLadder.card_big_mul_log_le
#print axioms Erdos142Lean.CapSet.BigJumpLadder.small_steps_exist
#print axioms Erdos142Lean.CapSet.BigJumpLadder.log_le_of_gain
#print axioms Erdos142Lean.CapSet.BigJumpLadder.unpaid_sum_le
#print axioms Erdos142Lean.CapSet.BigJumpLadder.high_level_moment_le
#print axioms Erdos142Lean.CapSet.BigJumpLadder.ladder_tail_le

-- Erdos142Lean.CapSet.DoublingLadder
#print axioms Erdos142Lean.CapSet.DoublingLadder.half_ladder_chang
#print axioms Erdos142Lean.CapSet.DoublingLadder.signed_binary_eq_zero
#print axioms Erdos142Lean.CapSet.DoublingLadder.selfRep_map_equiv
#print axioms Erdos142Lean.CapSet.DoublingLadder.sum_selfRep_pow_map

-- Erdos142Lean.CapSet.WeakPairs
#print axioms Erdos142Lean.CapSet.WeakPairs.sum_exp_weighted_le
#print axioms Erdos142Lean.CapSet.WeakPairs.chang_l2
#print axioms Erdos142Lean.CapSet.WeakPairs.dissociated_weak_mass_le
#print axioms Erdos142Lean.CapSet.WeakPairs.sum_sq_mul_le
#print axioms Erdos142Lean.CapSet.WeakPairs.mean_pow_le

-- Erdos142Lean.CapSet.BirthBudget
#print axioms Erdos142Lean.CapSet.BirthBudget.one_add_log_succ_le
#print axioms Erdos142Lean.CapSet.BirthBudget.volume_exp_le_of_mixed_births
#print axioms Erdos142Lean.CapSet.BirthBudget.births_le_of_raised_level
#print axioms Erdos142Lean.CapSet.BirthBudget.cos_combo_ge
#print axioms Erdos142Lean.CapSet.BirthBudget.sum_mul_ge_of_window

-- Erdos142Lean.CapSet.SiftedAmbient
#print axioms Erdos142Lean.CapSet.SiftedAmbient.exp_le_renyi
#print axioms Erdos142Lean.CapSet.SiftedAmbient.chang_renyi
#print axioms Erdos142Lean.CapSet.SiftedAmbient.chang_minentropy
#print axioms Erdos142Lean.CapSet.SiftedAmbient.fhat_shift_sub
#print axioms Erdos142Lean.CapSet.SiftedAmbient.sum_shift_parseval
#print axioms Erdos142Lean.CapSet.SiftedAmbient.norm_sub_one_sq
#print axioms Erdos142Lean.CapSet.SiftedAmbient.re_sum_eq
#print axioms Erdos142Lean.CapSet.SiftedAmbient.sum_filter_lt_half_le
#print axioms Erdos142Lean.CapSet.SiftedAmbient.sum_mul_le_split
#print axioms Erdos142Lean.CapSet.SiftedAmbient.cumulative_cost_le
#print axioms Erdos142Lean.CapSet.SiftedAmbient.measured_iteration_cost_le

-- Erdos142Lean.KelleyMeka.ExponentTradeoff
#print axioms Erdos142Lean.KelleyMeka.ExponentTradeoff.rpow_le_div_log_rpow
#print axioms Erdos142Lean.KelleyMeka.ExponentTradeoff.rothNumberNat_le_of_lt_sixth
#print axioms Erdos142Lean.KelleyMeka.ExponentTradeoff.volume_exp_le_of_partial_saving

-- Erdos142Lean.CapSet.LargeSpectrumGreedy
#print axioms Erdos142Lean.CapSet.LargeSpectrumGreedy.greedy_cover
#print axioms Erdos142Lean.CapSet.LargeSpectrumGreedy.exists_window
#print axioms Erdos142Lean.CapSet.LargeSpectrumGreedy.mass_lt_of_no_window
#print axioms Erdos142Lean.CapSet.LargeSpectrumGreedy.bloom_constant
#print axioms Erdos142Lean.CapSet.LargeSpectrumGreedy.pair_sum_le
#print axioms Erdos142Lean.CapSet.LargeSpectrumGreedy.pair_sum_le_of_le

-- Erdos142Lean.KelleyMeka.LogLogPaidGain
#print axioms Erdos142Lean.KelleyMeka.kmStepSupplyPaid_iff_gain
#print axioms Erdos142Lean.KelleyMeka.kmStepSupplyPaidGain_mono
#print axioms Erdos142Lean.KelleyMeka.exists_gain_nat
#print axioms Erdos142Lean.KelleyMeka.km_group_bound_of_paid_supply_gain
#print axioms Erdos142Lean.KelleyMeka.km_growth_gain
#print axioms Erdos142Lean.KelleyMeka.km_card_lt_exp_of_group_bound
#print axioms Erdos142Lean.KelleyMeka.km_card_lt_exp_of_paid_supply_gain
#print axioms Erdos142Lean.KelleyMeka.logLogFreePaidStepGain_one
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_of_logLogFreePaidStepGain
#print axioms Erdos142Lean.KelleyMeka.kappa_half_gain_fits

-- Erdos142Lean.CapSet.FaintPairs
#print axioms Erdos142Lean.CapSet.FaintPairs.sq_mul_le_cube
#print axioms Erdos142Lean.CapSet.FaintPairs.faint_pair_sum_le
#print axioms Erdos142Lean.CapSet.FaintPairs.faint_strong_le

-- Erdos142Lean.CapSet.BohrRankWindow
#print axioms Erdos142Lean.CapSet.BohrRankWindow.cos_l1_combo_ge
#print axioms Erdos142Lean.CapSet.BohrRankWindow.window_radius_paid
#print axioms Erdos142Lean.CapSet.BohrRankWindow.chang_l3
#print axioms Erdos142Lean.CapSet.BohrRankWindow.mass_le_card_mul_parts

-- Erdos142Lean.KelleyMeka.Ledger
#print axioms Erdos142Lean.KelleyMeka.ledger_iteration
#print axioms Erdos142Lean.KelleyMeka.ledger_rate
#print axioms Erdos142Lean.KelleyMeka.window_cost_le
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_of_card_bound
#print axioms Erdos142Lean.KelleyMeka.card_lt_of_ledgerSupply
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_of_ledgerSupply

-- Erdos142Lean.Bohr.WidthVector
#print axioms Erdos142Lean.Bohr.bohrW_mono
#print axioms Erdos142Lean.Bohr.zero_mem_bohrW
#print axioms Erdos142Lean.Bohr.bohrW_nonempty
#print axioms Erdos142Lean.Bohr.card_le_mul_cells
#print axioms Erdos142Lean.Bohr.cells_le_eleven
#print axioms Erdos142Lean.Bohr.card_bohrW_inter_ge
#print axioms Erdos142Lean.Bohr.card_bohrW_two_mul_le
#print axioms Erdos142Lean.Bohr.card_bohrW_le_pow
#print axioms Erdos142Lean.Bohr.card_bohrW_le_of_shrink
#print axioms Erdos142Lean.Bohr.exists_regular_scaleW

-- Erdos142Lean.KelleyMeka.WidthLedger
#print axioms Erdos142Lean.KelleyMeka.ledger_rate_iteration
#print axioms Erdos142Lean.KelleyMeka.exp_bound_of_rate
#print axioms Erdos142Lean.KelleyMeka.card_lt_of_ledgerRateSupply
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_of_ledgerRateSupply
#print axioms Erdos142Lean.KelleyMeka.ledgerRateSupply_of_ledgerSupply
#print axioms Erdos142Lean.KelleyMeka.card_le_of_widthStep
#print axioms Erdos142Lean.KelleyMeka.width_cost_le
#print axioms Erdos142Lean.KelleyMeka.pow81_eq
#print axioms Erdos142Lean.KelleyMeka.exists_widthLedger
#print axioms Erdos142Lean.KelleyMeka.card_lt_of_widthStepAt
#print axioms Erdos142Lean.KelleyMeka.widthRate_le
#print axioms Erdos142Lean.KelleyMeka.ledgerRateSupply_of_widthKMStep
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_of_widthKMStep

-- Erdos142Lean.CapSet.CosetSign
#print axioms Erdos142Lean.CapSet.CosetSign.sqrt3_mul_self
#print axioms Erdos142Lean.CapSet.CosetSign.omega3_sum
#print axioms Erdos142Lean.CapSet.CosetSign.omega3_cube
#print axioms Erdos142Lean.CapSet.CosetSign.re_coset_cube
#print axioms Erdos142Lean.CapSet.CosetSign.re_coset_cube_neg_iff

-- Erdos142Lean.KelleyMeka.WidthSplit
#print axioms Erdos142Lean.KelleyMeka.widthStepAt_of_split
#print axioms Erdos142Lean.KelleyMeka.widthStepAt_of_kmStepPolyAt
#print axioms Erdos142Lean.KelleyMeka.card_lt_of_kmStepPolyAt
#print axioms Erdos142Lean.KelleyMeka.widthRate_zero_eq
#print axioms Erdos142Lean.KelleyMeka.widthKMStep_of_split
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_of_split

-- Erdos142Lean.CapSet.ArcDependence
#print axioms Erdos142Lean.CapSet.ArcDependence.one_add_sum_le_prod
#print axioms Erdos142Lean.CapSet.ArcDependence.gain_of_pd
#print axioms Erdos142Lean.CapSet.ArcDependence.exists_level_ge
#print axioms Erdos142Lean.CapSet.ArcDependence.card_ge_of_level
#print axioms Erdos142Lean.CapSet.ArcDependence.card_ge_of_cube_level
#print axioms Erdos142Lean.CapSet.ArcDependence.sum_cube_le_of_le
#print axioms Erdos142Lean.CapSet.ArcDependence.card_filter_forall_ge
#print axioms Erdos142Lean.CapSet.ArcDependence.shell_box_gain_le
#print axioms Erdos142Lean.CapSet.ArcDependence.shell_box_gain_lt

-- Erdos142Lean.Bohr.Threshold
#print axioms Erdos142Lean.Bohr.mem_thr
#print axioms Erdos142Lean.Bohr.thr_anti
#print axioms Erdos142Lean.Bohr.sum_cosSum_eq_zero
#print axioms Erdos142Lean.Bohr.card_ge_of_mean_zero
#print axioms Erdos142Lean.Bohr.re_shift_le
#print axioms Erdos142Lean.Bohr.cosSum_shift_le
#print axioms Erdos142Lean.Bohr.thr_add_mem
#print axioms Erdos142Lean.Bohr.card_filter_abs_ge_mul_le
#print axioms Erdos142Lean.Bohr.card_cross_le
#print axioms Erdos142Lean.Bohr.re_sq_eq
#print axioms Erdos142Lean.Bohr.sum_sq_re_eq
#print axioms Erdos142Lean.Bohr.sum_sq_cosSum_shift_eq
#print axioms Erdos142Lean.Bohr.exists_ratio_le_thr
#print axioms Erdos142Lean.Bohr.exists_translate_ge_of_pairs
#print axioms Erdos142Lean.Bohr.log_vol_eq

-- Erdos142Lean.KelleyMeka.ThresholdStep
#print axioms Erdos142Lean.KelleyMeka.neg_mem_bohrW
#print axioms Erdos142Lean.KelleyMeka.widthStepAt_of_thresholdPairsAt
#print axioms Erdos142Lean.KelleyMeka.paidUpgradeAt_of_thresholdPairsAt
#print axioms Erdos142Lean.KelleyMeka.widthKMStep_of_thresholdPairs
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_of_thresholdPairs

-- Erdos142Lean.KelleyMeka.PairEnergy
#print axioms Erdos142Lean.KelleyMeka.card_pairs_singleton
#print axioms Erdos142Lean.KelleyMeka.sum_card_translate
#print axioms Erdos142Lean.KelleyMeka.exists_ge_sum_sq_div_sum
#print axioms Erdos142Lean.KelleyMeka.exists_translate_ge_of_energy
#print axioms Erdos142Lean.KelleyMeka.thresholdPairsAt_iff_paidTranslateAt
#print axioms Erdos142Lean.KelleyMeka.paidTranslateAt_of_energyStepAt
#print axioms Erdos142Lean.KelleyMeka.widthStepAt_of_energyStepAt

-- Erdos142Lean.KelleyMeka.EnergyCriteria
#print axioms Erdos142Lean.KelleyMeka.sum_sq_card_translate_eq
#print axioms Erdos142Lean.KelleyMeka.mem_add_of_card_ne_zero
#print axioms Erdos142Lean.KelleyMeka.sq_card_mul_le_card_sumset_mul_energy
#print axioms Erdos142Lean.KelleyMeka.energy_ge_of_small_sumset
#print axioms Erdos142Lean.KelleyMeka.nonempty_bohrW_widthsW
#print axioms Erdos142Lean.KelleyMeka.energyStepAt_of_sumsetStepAt
#print axioms Erdos142Lean.KelleyMeka.widthStepAt_of_sumsetStepAt
#print axioms Erdos142Lean.KelleyMeka.energyStepAt_of_avgEnergyStepAt
#print axioms Erdos142Lean.KelleyMeka.widthStepAt_of_avgEnergyStepAt
#print axioms Erdos142Lean.KelleyMeka.exists_ge_of_local_energy
#print axioms Erdos142Lean.KelleyMeka.paidTranslateAt_of_localEnergyStepAt
#print axioms Erdos142Lean.KelleyMeka.localEnergyStepAt_of_paidTranslateAt

-- Erdos142Lean.KelleyMeka.WeightedStep
#print axioms Erdos142Lean.KelleyMeka.sum_sq_weighted_eq
#print axioms Erdos142Lean.KelleyMeka.sum_mixture_translate
#print axioms Erdos142Lean.KelleyMeka.sum_mixture_mass
#print axioms Erdos142Lean.KelleyMeka.exists_of_weighted_sum_le
#print axioms Erdos142Lean.KelleyMeka.paidTranslateAt_of_weightedPaidTranslateAt
#print axioms Erdos142Lean.KelleyMeka.weightedPaidTranslateAt_of_paidTranslateAt
#print axioms Erdos142Lean.KelleyMeka.weightedPaidTranslateAt_of_weightedLocalEnergyStepAt
#print axioms Erdos142Lean.KelleyMeka.widthStepAt_of_weightedPaidTranslateAt
#print axioms Erdos142Lean.KelleyMeka.widthKMStep_of_weightedPaidTranslate
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_of_weightedPaidTranslate

-- Erdos142Lean.KelleyMeka.KernelStep
#print axioms Erdos142Lean.KelleyMeka.sum_kernel_transpose
#print axioms Erdos142Lean.KelleyMeka.sum_mul_kernel_eq_of_reversible
#print axioms Erdos142Lean.KelleyMeka.abs_sub_kernel_pairing_le
#print axioms Erdos142Lean.KelleyMeka.kernel_transfer
#print axioms Erdos142Lean.KelleyMeka.paidTranslateAt_of_kernelPaidTranslateAt
#print axioms Erdos142Lean.KelleyMeka.kernelPaidTranslateAt_of_paidTranslateAt
#print axioms Erdos142Lean.KelleyMeka.widthStepAt_of_kernelPaidTranslateAt
#print axioms Erdos142Lean.KelleyMeka.widthKMStep_of_kernelPaidTranslate
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_of_kernelPaidTranslate

-- Erdos142Lean.KelleyMeka.DoublingBarrier
#print axioms Erdos142Lean.KelleyMeka.piFinset_add_piFinset
#print axioms Erdos142Lean.KelleyMeka.card_piFinset_add
#print axioms Erdos142Lean.KelleyMeka.prod_le_card_piFinset_add
#print axioms Erdos142Lean.KelleyMeka.prod_doubling_le_card_piFinset_add
#print axioms Erdos142Lean.KelleyMeka.pow_doubling_le_card_piFinset_add
#print axioms Erdos142Lean.KelleyMeka.annulus_dichotomy

-- Erdos142Lean.KelleyMeka.EntropyDoubling
#print axioms Erdos142Lean.KelleyMeka.ent_prodPmf
#print axioms Erdos142Lean.KelleyMeka.sum_conv
#print axioms Erdos142Lean.KelleyMeka.conv_prodPmf
#print axioms Erdos142Lean.KelleyMeka.entDoubling_prodPmf
#print axioms Erdos142Lean.KelleyMeka.ent_eq_crossEnt_sub_relEnt
#print axioms Erdos142Lean.KelleyMeka.entDoubling_eq_drift_sub_relEnt

-- Erdos142Lean.KelleyMeka.DenseModel
#print axioms Erdos142Lean.KelleyMeka.wip_self_nonneg
#print axioms Erdos142Lean.KelleyMeka.wip_energy_step
#print axioms Erdos142Lean.KelleyMeka.weak_regularity
#print axioms Erdos142Lean.KelleyMeka.weak_regularity_ceil
#print axioms Erdos142Lean.KelleyMeka.paidTranslateAt_of_localFreqPaidTranslateAt
#print axioms Erdos142Lean.KelleyMeka.localFreqPaidTranslateAt_of_kernelPaidTranslateAt
#print axioms Erdos142Lean.KelleyMeka.localFreqPaidTranslateAt_iff_kernelPaidTranslateAt
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_of_localFreqPaidTranslate

-- Erdos142Lean.KelleyMeka.LocalDeficit
#print axioms Erdos142Lean.KelleyMeka.heavy_deficit
#print axioms Erdos142Lean.KelleyMeka.exists_deficit_centre
#print axioms Erdos142Lean.KelleyMeka.weighted_sum_le_of_forall
#print axioms Erdos142Lean.KelleyMeka.localFreqPaidTranslateAt_of_deficitCentres

-- Erdos142Lean.KelleyMeka.AverageControl
#print axioms Erdos142Lean.KelleyMeka.avgCtrl_nonneg
#print axioms Erdos142Lean.KelleyMeka.norm_one_sub_mul_le
#print axioms Erdos142Lean.KelleyMeka.avgCtrl_mul_le
#print axioms Erdos142Lean.KelleyMeka.avgCtrl_inv
#print axioms Erdos142Lean.KelleyMeka.avgCtrl_one
#print axioms Erdos142Lean.KelleyMeka.avgCtrl_prod_le
#print axioms Erdos142Lean.KelleyMeka.re_sum_ge_of_avgCtrl
#print axioms Erdos142Lean.KelleyMeka.avg_form_lemma52

-- Erdos142Lean.KelleyMeka.AlmostPeriodBarrier
#print axioms Erdos142Lean.KelleyMeka.sum_sub_mul_eq_sum_sub_mul_sub
#print axioms Erdos142Lean.KelleyMeka.chapman_robbins
#print axioms Erdos142Lean.KelleyMeka.chiSq_ge_of_drift
#print axioms Erdos142Lean.KelleyMeka.drift_le_tv

-- Erdos142Lean.KelleyMeka.ConvolutionAP
#print axioms Erdos142Lean.KelleyMeka.sum_symm_sub_eq_second_diff
#print axioms Erdos142Lean.KelleyMeka.abs_conv_sub_le_avg
#print axioms Erdos142Lean.KelleyMeka.weight_ge_third_of_avg_ge_half

-- Erdos142Lean.KelleyMeka.PairingTV
#print axioms Erdos142Lean.KelleyMeka.sum_conv_pairing
#print axioms Erdos142Lean.KelleyMeka.sum_filter_le_half_sum_abs
#print axioms Erdos142Lean.KelleyMeka.sum_filter_pos_eq_half_sum_abs
#print axioms Erdos142Lean.KelleyMeka.abs_conv_pairing_sub_le_tv
-- Erdos142Lean.KelleyMeka.WindowFrame
#print axioms Erdos142Lean.KelleyMeka.isParseval_delta
#print axioms Erdos142Lean.KelleyMeka.parseval_transport
#print axioms Erdos142Lean.KelleyMeka.sum_abs_le_sqrt_mass_mul
#print axioms Erdos142Lean.KelleyMeka.sum_abs_sq_sub_sq_le
#print axioms Erdos142Lean.KelleyMeka.tv_modulated_le
-- Erdos142Lean.KelleyMeka.LocalHKL
#print axioms Erdos142Lean.KelleyMeka.gibbs_sum_le
#print axioms Erdos142Lean.KelleyMeka.lee_upper_rel
#print axioms Erdos142Lean.KelleyMeka.kl_le_log_of_le
#print axioms Erdos142Lean.KelleyMeka.tv_conv_contract
#print axioms Erdos142Lean.KelleyMeka.affinity_avg_le_conv
-- Erdos142Lean.KelleyMeka.SamplingBarrier
#print axioms Erdos142Lean.KelleyMeka.sum_sub_shift_eq
#print axioms Erdos142Lean.KelleyMeka.sum_sq_sqrt_shift_eq
#print axioms Erdos142Lean.KelleyMeka.affinity_le_of_le
#print axioms Erdos142Lean.KelleyMeka.le_exp_mul_of_tilt
#print axioms Erdos142Lean.KelleyMeka.per_shift_forces_window_affinity
#print axioms Erdos142Lean.KelleyMeka.tv_mixture_le

-- Erdos142Lean.KelleyMeka.ConvCertificate
#print axioms Erdos142Lean.KelleyMeka.donsker_varadhan
#print axioms Erdos142Lean.KelleyMeka.kl_tilt_le_of_opt
#print axioms Erdos142Lean.KelleyMeka.tv_product_split
#print axioms Erdos142Lean.KelleyMeka.indicator_crossing
#print axioms Erdos142Lean.KelleyMeka.card_band_le_one
#print axioms Erdos142Lean.KelleyMeka.threshold_crossing_le

-- Erdos142Lean.KelleyMeka.RelativeOscillation
#print axioms Erdos142Lean.KelleyMeka.indicator_drop
#print axioms Erdos142Lean.KelleyMeka.exists_threshold_le
#print axioms Erdos142Lean.KelleyMeka.clip_level_iff
#print axioms Erdos142Lean.KelleyMeka.clip_sub_le
#print axioms Erdos142Lean.KelleyMeka.threshold_drop_le
#print axioms Erdos142Lean.KelleyMeka.level_mass_antitone
#print axioms Erdos142Lean.KelleyMeka.conv_le_of_le
#print axioms Erdos142Lean.KelleyMeka.kl_conv_le_log

-- Erdos142Lean.KelleyMeka.ConvWindow
#print axioms Erdos142Lean.KelleyMeka.mehlerJ_symm
#print axioms Erdos142Lean.KelleyMeka.sum_sub_right_eq
#print axioms Erdos142Lean.KelleyMeka.mehlerJ_marginal
#print axioms Erdos142Lean.KelleyMeka.mehlerJ_stationary
#print axioms Erdos142Lean.KelleyMeka.moved_measure_eq
#print axioms Erdos142Lean.KelleyMeka.moved_mass_eq
#print axioms Erdos142Lean.KelleyMeka.moved_loss_eq
#print axioms Erdos142Lean.KelleyMeka.conv_window_mass_eq
#print axioms Erdos142Lean.KelleyMeka.exists_slab_increment

-- Erdos142Lean.KelleyMeka.WeightedLedger
#print axioms Erdos142Lean.KelleyMeka.convW_nonneg
#print axioms Erdos142Lean.KelleyMeka.convW_sum
#print axioms Erdos142Lean.KelleyMeka.convW_assoc
#print axioms Erdos142Lean.KelleyMeka.convW_point
#print axioms Erdos142Lean.KelleyMeka.dens_le_one
#print axioms Erdos142Lean.KelleyMeka.exists_row_of_dens
#print axioms Erdos142Lean.KelleyMeka.phase_equidist
#print axioms Erdos142Lean.KelleyMeka.ledger_iterate
#print axioms Erdos142Lean.KelleyMeka.ledger_gain_le_one

-- Erdos142Lean.KelleyMeka.DegreeBudget
#print axioms Erdos142Lean.KelleyMeka.height_le_of_mgf
#print axioms Erdos142Lean.KelleyMeka.threshold_height_le
#print axioms Erdos142Lean.KelleyMeka.spread_var_coeff
#print axioms Erdos142Lean.KelleyMeka.spread_cov_coeff
#print axioms Erdos142Lean.KelleyMeka.mehler_rate_le
#print axioms Erdos142Lean.KelleyMeka.degree_budget
#print axioms Erdos142Lean.KelleyMeka.convW_eq_of_interior
#print axioms Erdos142Lean.KelleyMeka.convW_eq_zero_of_exterior
#print axioms Erdos142Lean.KelleyMeka.dens_close_of_agree
#print axioms Erdos142Lean.KelleyMeka.bohr_conv_dens_close

-- Erdos142Lean.KelleyMeka.LogLogLogPaid
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_of_paidStep_upTo
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_of_logLogLogPaidStep
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_of_card_bound_at
#print axioms Erdos142Lean.KelleyMeka.widthK_anti
#print axioms Erdos142Lean.KelleyMeka.rothNumberNat_le_of_widthLogKMStep

-- Erdos142Lean.KelleyMeka.SlabSplit
#print axioms Erdos142Lean.KelleyMeka.slab_tail_mass
#print axioms Erdos142Lean.KelleyMeka.slab_gain
#print axioms Erdos142Lean.KelleyMeka.exists_piece_ratio
#print axioms Erdos142Lean.KelleyMeka.paid_of_gain_ge_inv
#print axioms Erdos142Lean.KelleyMeka.eff_degree_split
#print axioms Erdos142Lean.KelleyMeka.pair_symm_identity
#print axioms Erdos142Lean.KelleyMeka.clip_sub_abs_le
#print axioms Erdos142Lean.KelleyMeka.clip_bounds
#print axioms Erdos142Lean.KelleyMeka.clip_of_mem
#print axioms Erdos142Lean.KelleyMeka.abs_exp_sub_exp_le
#print axioms Erdos142Lean.KelleyMeka.pair_split_pointwise
#print axioms Erdos142Lean.KelleyMeka.onesided_split

-- Erdos142Lean.KelleyMeka.PartialWindow
#print axioms Erdos142Lean.KelleyMeka.partialJ_symm
#print axioms Erdos142Lean.KelleyMeka.partialJ_marginal
#print axioms Erdos142Lean.KelleyMeka.partialJ_stationary
#print axioms Erdos142Lean.KelleyMeka.partialJ_moved
#print axioms Erdos142Lean.KelleyMeka.prodK_stationary
#print axioms Erdos142Lean.KelleyMeka.idK_stationary
#print axioms Erdos142Lean.KelleyMeka.loss_zero_of_fixed
#print axioms Erdos142Lean.KelleyMeka.ring_paid
#print axioms Erdos142Lean.KelleyMeka.pair_split_pointwise_eta
#print axioms Erdos142Lean.KelleyMeka.onesided_split_eta

-- Erdos142Lean.KelleyMeka.ThetaWindow
#print axioms Erdos142Lean.KelleyMeka.char_conv
#print axioms Erdos142Lean.KelleyMeka.theta_conv
#print axioms Erdos142Lean.KelleyMeka.theta_split_exact
#print axioms Erdos142Lean.KelleyMeka.theta_split_err
#print axioms Erdos142Lean.KelleyMeka.posChar_mul
#print axioms Erdos142Lean.KelleyMeka.posChar_one
#print axioms Erdos142Lean.KelleyMeka.posChar_pow
#print axioms Erdos142Lean.KelleyMeka.posChar_sum_nonneg
#print axioms Erdos142Lean.KelleyMeka.posChar_moment_nonneg
#print axioms Erdos142Lean.KelleyMeka.thetaW_posChar
#print axioms Erdos142Lean.KelleyMeka.dens_sub_le_l1
#print axioms Erdos142Lean.KelleyMeka.ledger_iterate_err
#print axioms Erdos142Lean.KelleyMeka.harnack_holder

-- Erdos142Lean.KelleyMeka.ThreeAP
#print axioms Erdos142Lean.KelleyMeka.pair_sum_le_pointwise
#print axioms Erdos142Lean.KelleyMeka.pair_sum_le
#print axioms Erdos142Lean.KelleyMeka.ap3_of_free
#print axioms Erdos142Lean.KelleyMeka.ap3_prod
#print axioms Erdos142Lean.KelleyMeka.autoc_prod
#print axioms Erdos142Lean.KelleyMeka.ap3_transplant
#print axioms Erdos142Lean.KelleyMeka.three_point_expand
#print axioms Erdos142Lean.KelleyMeka.pd_quadratic_nonneg

-- Erdos142Lean.KelleyMeka.Scheduler
#print axioms Erdos142Lean.KelleyMeka.fibre_exists
#print axioms Erdos142Lean.KelleyMeka.fibre_prod
#print axioms Erdos142Lean.KelleyMeka.ledger_paid_total
#print axioms Erdos142Lean.KelleyMeka.window_parseval_expand
#print axioms Erdos142Lean.KelleyMeka.window_parseval
#print axioms Erdos142Lean.KelleyMeka.coset_mass_conv

-- Erdos142Lean.KelleyMeka.ZoomStep
#print axioms Erdos142Lean.KelleyMeka.exists_point_increment
#print axioms Erdos142Lean.KelleyMeka.deficit_in_trilinear
#print axioms Erdos142Lean.KelleyMeka.deficit_trilinear_nonpos
#print axioms Erdos142Lean.KelleyMeka.char_pow_expand
#print axioms Erdos142Lean.KelleyMeka.window_moment_expand

-- Erdos142Lean.KelleyMeka.SoftLayer
#print axioms Erdos142Lean.KelleyMeka.autoc_selfconv_eq
#print axioms Erdos142Lean.KelleyMeka.autoc_selfconv_ge
#print axioms Erdos142Lean.KelleyMeka.perm_count_le
#print axioms Erdos142Lean.KelleyMeka.window_moment_le
#print axioms Erdos142Lean.KelleyMeka.he2_rate_le

-- Erdos142Lean.KelleyMeka.SmoothSift
#print axioms Erdos142Lean.KelleyMeka.ap3w_avg
#print axioms Erdos142Lean.KelleyMeka.smooth_transfer
#print axioms Erdos142Lean.KelleyMeka.conv_mass
#print axioms Erdos142Lean.KelleyMeka.multiplier_le
#print axioms Erdos142Lean.KelleyMeka.kl_uniform_eq
#print axioms Erdos142Lean.KelleyMeka.kl_prod_eq
#print axioms Erdos142Lean.KelleyMeka.layer_count_le

-- Erdos142Lean.KelleyMeka.FineDeficit
#print axioms Erdos142Lean.KelleyMeka.ap3w_telescope
#print axioms Erdos142Lean.KelleyMeka.ap3_le_sup_mul_sq
#print axioms Erdos142Lean.KelleyMeka.drc_moment
#print axioms Erdos142Lean.KelleyMeka.multiplier_le'
#print axioms Erdos142Lean.KelleyMeka.pd_error_le
#print axioms Erdos142Lean.KelleyMeka.energy_le_sup

-- Erdos142Lean.KelleyMeka.SiftEnergy
#print axioms Erdos142Lean.KelleyMeka.sift_pointwise
#print axioms Erdos142Lean.KelleyMeka.sift_avg
#print axioms Erdos142Lean.KelleyMeka.l1_of_onesided
#print axioms Erdos142Lean.KelleyMeka.ap3_flat
#print axioms Erdos142Lean.KelleyMeka.pow_sub_pow_le'
#print axioms Erdos142Lean.KelleyMeka.mix_shift_ge

-- Erdos142Lean.KelleyMeka.ScaleSelect
#print axioms Erdos142Lean.KelleyMeka.geom_restart
#print axioms Erdos142Lean.KelleyMeka.iter_step_ge
#print axioms Erdos142Lean.KelleyMeka.max_scale_marginal
#print axioms Erdos142Lean.KelleyMeka.potential_count
#print axioms Erdos142Lean.KelleyMeka.shift_tv_antitone
#print axioms Erdos142Lean.KelleyMeka.semigroup_annihilate

-- Erdos142Lean.KelleyMeka.FrameStep
#print axioms Erdos142Lean.KelleyMeka.net_gain
#print axioms Erdos142Lean.KelleyMeka.step_telescope
#print axioms Erdos142Lean.KelleyMeka.mix_annihilate
#print axioms Erdos142Lean.KelleyMeka.gauss_frac_pow
#print axioms Erdos142Lean.KelleyMeka.alias_ratio
#print axioms Erdos142Lean.KelleyMeka.select_regular

-- Erdos142Lean.KelleyMeka.LatticeAlias
#print axioms Erdos142Lean.KelleyMeka.coset_lower
#print axioms Erdos142Lean.KelleyMeka.sq_norm_le_shift
#print axioms Erdos142Lean.KelleyMeka.gauss_shift_le
#print axioms Erdos142Lean.KelleyMeka.gauss_shift_sum_le
#print axioms Erdos142Lean.KelleyMeka.alias_scale
#print axioms Erdos142Lean.KelleyMeka.flat_octave
#print axioms Erdos142Lean.KelleyMeka.octave_pigeonhole

-- Erdos142Lean.KelleyMeka.CosetPair
#print axioms Erdos142Lean.KelleyMeka.exp_add_exp_neg_ge
#print axioms Erdos142Lean.KelleyMeka.gauss_pair_ge
#print axioms Erdos142Lean.KelleyMeka.coset_ge
#print axioms Erdos142Lean.KelleyMeka.coset_ratio_ge
#print axioms Erdos142Lean.KelleyMeka.sum_log_le
#print axioms Erdos142Lean.KelleyMeka.mul_log_div_le

-- Erdos142Lean.KelleyMeka.SemiAlias
#print axioms Erdos142Lean.KelleyMeka.quad_split
#print axioms Erdos142Lean.KelleyMeka.gauss_split
#print axioms Erdos142Lean.KelleyMeka.sum_mul_le_mul_sum
#print axioms Erdos142Lean.KelleyMeka.semi_ratio
#print axioms Erdos142Lean.KelleyMeka.poisson_annihilate
#print axioms Erdos142Lean.KelleyMeka.card_large_mul_le

-- Erdos142Lean.KelleyMeka.PowerWindow
#print axioms Erdos142Lean.KelleyMeka.pow_annihilate
#print axioms Erdos142Lean.KelleyMeka.pow_core_le
#print axioms Erdos142Lean.KelleyMeka.atom_sq_le
#print axioms Erdos142Lean.KelleyMeka.one_sub_exp_neg_ge
#print axioms Erdos142Lean.KelleyMeka.poisson_core_le
#print axioms Erdos142Lean.KelleyMeka.decay_iter

-- Erdos142Lean.KelleyMeka.AbsorbGvN
#print axioms Erdos142Lean.KelleyMeka.ap3form_add_sub
#print axioms Erdos142Lean.KelleyMeka.abs_sum_mul3_le
#print axioms Erdos142Lean.KelleyMeka.spec_level
#print axioms Erdos142Lean.KelleyMeka.sum_sq_le_sup_mul_sum
#print axioms Erdos142Lean.KelleyMeka.absorbed_gap
#print axioms Erdos142Lean.KelleyMeka.alias_update
#print axioms Erdos142Lean.KelleyMeka.prod_one_add_le_exp

-- Erdos142Lean.KelleyMeka.EnergyZoom
#print axioms Erdos142Lean.KelleyMeka.EnergyZoom.exists_ge_energy_ratio
#print axioms Erdos142Lean.KelleyMeka.EnergyZoom.energy_mono
#print axioms Erdos142Lean.KelleyMeka.EnergyZoom.abs_sum_mul3_le_cs
#print axioms Erdos142Lean.KelleyMeka.EnergyZoom.paid_of_energy
#print axioms Erdos142Lean.KelleyMeka.EnergyZoom.unpaid_rank_le
#print axioms Erdos142Lean.KelleyMeka.EnergyZoom.aniso_alias_ge
#print axioms Erdos142Lean.KelleyMeka.EnergyZoom.geom_growth

-- Erdos142Lean.KelleyMeka.BandEnergy
#print axioms Erdos142Lean.KelleyMeka.BandEnergy.sq_sub_le_sq_sub_sq
#print axioms Erdos142Lean.KelleyMeka.BandEnergy.band_energy_le
#print axioms Erdos142Lean.KelleyMeka.BandEnergy.band_need
#print axioms Erdos142Lean.KelleyMeka.BandEnergy.band_telescope
#print axioms Erdos142Lean.KelleyMeka.BandEnergy.two_rpow_sub_one_le
#print axioms Erdos142Lean.KelleyMeka.BandEnergy.band_sum_le
#print axioms Erdos142Lean.KelleyMeka.BandEnergy.depth_lower

-- Erdos142Lean.KelleyMeka.CompoundSteps
#print axioms Erdos142Lean.KelleyMeka.CompoundSteps.energy_ratio_ge
#print axioms Erdos142Lean.KelleyMeka.CompoundSteps.one_add_sum_le_prod
#print axioms Erdos142Lean.KelleyMeka.CompoundSteps.sq_sum_le_card_mul'
#print axioms Erdos142Lean.KelleyMeka.CompoundSteps.log_one_add_ge_half
#print axioms Erdos142Lean.KelleyMeka.CompoundSteps.paid_block
#print axioms Erdos142Lean.KelleyMeka.CompoundSteps.unpaid_block_depth
#print axioms Erdos142Lean.KelleyMeka.CompoundSteps.potential_rounds

-- Erdos142Lean.KelleyMeka.VStep
#print axioms Erdos142Lean.KelleyMeka.VStep.avg_le_of_le
#print axioms Erdos142Lean.KelleyMeka.VStep.exists_ge_avg
#print axioms Erdos142Lean.KelleyMeka.VStep.balanced_pos_part
#print axioms Erdos142Lean.KelleyMeka.VStep.exists_ge_half_l1
#print axioms Erdos142Lean.KelleyMeka.VStep.abs_coeff_le_l1
#print axioms Erdos142Lean.KelleyMeka.VStep.roth_needs_C0
#print axioms Erdos142Lean.KelleyMeka.VStep.V_shift

-- Erdos142Lean.KelleyMeka.Intermediate
#print axioms Erdos142Lean.KelleyMeka.Intermediate.paid_each_of_max
#print axioms Erdos142Lean.KelleyMeka.Intermediate.quotient_paid
#print axioms Erdos142Lean.KelleyMeka.Intermediate.log_q_lt_log_inv
#print axioms Erdos142Lean.KelleyMeka.Intermediate.exp_neg_comb
#print axioms Erdos142Lean.KelleyMeka.Intermediate.comb_var_scale
#print axioms Erdos142Lean.KelleyMeka.Intermediate.energy_split

-- Erdos142Lean.KelleyMeka.JointSplit
#print axioms Erdos142Lean.KelleyMeka.JointSplit.norm_add_sq_of_orth
#print axioms Erdos142Lean.KelleyMeka.JointSplit.norm_sq_sum_orth
#print axioms Erdos142Lean.KelleyMeka.JointSplit.norm_sq_le_of_orth
#print axioms Erdos142Lean.KelleyMeka.JointSplit.joint_energy_ge
#print axioms Erdos142Lean.KelleyMeka.JointSplit.joint_margin
#print axioms Erdos142Lean.KelleyMeka.JointSplit.cube_le_max_mul_sq
#print axioms Erdos142Lean.KelleyMeka.JointSplit.exists_large_of_cubic
#print axioms Erdos142Lean.KelleyMeka.JointSplit.amgm_cubic
#print axioms Erdos142Lean.KelleyMeka.JointSplit.moment_mono
#print axioms Erdos142Lean.KelleyMeka.JointSplit.sift_paid_needs
#print axioms Erdos142Lean.KelleyMeka.JointSplit.quotient_paid_sharp
#print axioms Erdos142Lean.KelleyMeka.JointSplit.roth_below_frame

-- Erdos142Lean.KelleyMeka.CellShare
#print axioms Erdos142Lean.KelleyMeka.CellShare.pos_part_eq_half_abs
#print axioms Erdos142Lean.KelleyMeka.CellShare.exists_paid_cell
#print axioms Erdos142Lean.KelleyMeka.CellShare.mul_rpow_neg_sub
#print axioms Erdos142Lean.KelleyMeka.CellShare.paid_of_le_rpow
#print axioms Erdos142Lean.KelleyMeka.CellShare.sum_sqrt_le_card
#print axioms Erdos142Lean.KelleyMeka.CellShare.sum_sqrt_le_concentrated
#print axioms Erdos142Lean.KelleyMeka.CellShare.share_paid
#print axioms Erdos142Lean.KelleyMeka.CellShare.trim_paid
#print axioms Erdos142Lean.KelleyMeka.CellDivergence.lt_two_mul_of_unpaid_compl
#print axioms Erdos142Lean.KelleyMeka.CellDivergence.lower_of_unpaid_compl
#print axioms Erdos142Lean.KelleyMeka.CellDivergence.kl_le_entropy
#print axioms Erdos142Lean.KelleyMeka.CellDivergence.le_sqrt_of_perturb
#print axioms Erdos142Lean.KelleyMeka.CellDivergence.trilinear_ge
#print axioms Erdos142Lean.KelleyMeka.JointCell.exists_ratio_ge_energy
#print axioms Erdos142Lean.KelleyMeka.JointCell.energy_refine
#print axioms Erdos142Lean.KelleyMeka.JointCell.paid_iff_ratio
#print axioms Erdos142Lean.KelleyMeka.JointCell.paid_needs_of_le
#print axioms Erdos142Lean.KelleyMeka.JointCell.nontrim_paid_needs
#print axioms Erdos142Lean.KelleyMeka.JointCell.rank_log_cost
#print axioms Erdos142Lean.KelleyMeka.JointCell.box_mass_ge
#print axioms Erdos142Lean.KelleyMeka.JointCell.paid_of_depleted_compl
#print axioms Erdos142Lean.KelleyMeka.DepletedSlab.depleted_gain
#print axioms Erdos142Lean.KelleyMeka.DepletedSlab.bonferroni_count
#print axioms Erdos142Lean.KelleyMeka.DepletedSlab.bonferroni_weighted
#print axioms Erdos142Lean.KelleyMeka.DepletedSlab.union_balanced
#print axioms Erdos142Lean.KelleyMeka.DepletedSlab.prod_rpow_ge
#print axioms Erdos142Lean.KelleyMeka.DepletedSlab.steps_le
#print axioms Erdos142Lean.KelleyMeka.HybridLedger.hybrid_total
#print axioms Erdos142Lean.KelleyMeka.HybridLedger.hybrid_fraction
#print axioms Erdos142Lean.KelleyMeka.HybridLedger.hybrid_budget
#print axioms Erdos142Lean.KelleyMeka.HybridLedger.paid_with_overhead
#print axioms Erdos142Lean.KelleyMeka.HybridLedger.strip_gain_ge
#print axioms Erdos142Lean.KelleyMeka.HybridLedger.exists_small_increment
#print axioms Erdos142Lean.KelleyMeka.HybridLedger.soft_paid_of_sandwich
#print axioms Erdos142Lean.KelleyMeka.HybridLedger.union_depleted_of_slabs
#print axioms Erdos142Lean.KelleyMeka.kmStepSupplyHybrid_of_paid
#print axioms Erdos142Lean.KelleyMeka.km_group_bound_of_hybrid_supply
#print axioms Erdos142Lean.KelleyMeka.km_card_lt_exp_of_hybrid_supply
#print axioms Erdos142Lean.KelleyMeka.km_card_lt_exp_of_hybrid_budget
#print axioms Erdos142Lean.KelleyMeka.LowerTail.pos_sub_neg
#print axioms Erdos142Lean.KelleyMeka.LowerTail.deficit_eq_excess
#print axioms Erdos142Lean.KelleyMeka.LowerTail.abs_sum_eq_two_deficit
#print axioms Erdos142Lean.KelleyMeka.LowerTail.coeff_le_two_deficit
#print axioms Erdos142Lean.KelleyMeka.LowerTail.deficit_ge_of_depleted
#print axioms Erdos142Lean.KelleyMeka.LowerTail.deficit_le_tail
#print axioms Erdos142Lean.KelleyMeka.LowerTail.tail_depleted
#print axioms Erdos142Lean.KelleyMeka.LowerTail.dilution_no_tail
#print axioms Erdos142Lean.KelleyMeka.LowerTail.neg_part_ge_of_var
#print axioms Erdos142Lean.KelleyMeka.LowerTail.exists_pos_le_of_kernel
#print axioms Erdos142Lean.KelleyMeka.LowerTail.exists_large_of_rotation
#print axioms Erdos142Lean.KelleyMeka.LowerTail.sum_sdiff_eq_neg
#print axioms Erdos142Lean.KelleyMeka.LowerTail.exists_large_of_wiener
#print axioms Erdos142Lean.KelleyMeka.LowerTail.wiener_prod
#print axioms Erdos142Lean.KelleyMeka.AlignTail.slab_gain
#print axioms Erdos142Lean.KelleyMeka.AlignTail.deficit_eq_sum_filter
#print axioms Erdos142Lean.KelleyMeka.AlignTail.deficit_region_depleted
#print axioms Erdos142Lean.KelleyMeka.AlignTail.excess_le_cap
#print axioms Erdos142Lean.KelleyMeka.AlignTail.cap_concentrates_deficit
#print axioms Erdos142Lean.KelleyMeka.AlignTail.exists_dense_piece
#print axioms Erdos142Lean.KelleyMeka.AlignTail.km_card_lt_exp_sq_of_const_rank
#print axioms Erdos142Lean.KelleyMeka.AlignTail.slab_paid_pow
#print axioms Erdos142Lean.KelleyMeka.AlignTail.deficit_region_of_coeff
#print axioms Erdos142Lean.KelleyMeka.AlignTail.centred_box_eq
#print axioms Erdos142Lean.KelleyMeka.OffsetSlab.mem_offBox
#print axioms Erdos142Lean.KelleyMeka.OffsetSlab.norm_offset_add_le
#print axioms Erdos142Lean.KelleyMeka.OffsetSlab.offBox_add_mem
#print axioms Erdos142Lean.KelleyMeka.OffsetSlab.offBox_translate
#print axioms Erdos142Lean.KelleyMeka.OffsetSlab.offBox_sandwich_inner
#print axioms Erdos142Lean.KelleyMeka.OffsetSlab.offBox_sandwich_outer
#print axioms Erdos142Lean.KelleyMeka.OffsetSlab.shift_overlap_ge
#print axioms Erdos142Lean.KelleyMeka.OffsetSlab.exists_large_of_rotation_re
#print axioms Erdos142Lean.KelleyMeka.OffsetSlab.exists_neg_of_antiperiodic
#print axioms Erdos142Lean.KelleyMeka.OffsetSlab.offBox_sub_mem
#print axioms Erdos142Lean.KelleyMeka.OffsetSlab.kappa_accum
#print axioms Erdos142Lean.KelleyMeka.OffsetSlab.repairs_le_budget
#print axioms Erdos142Lean.KelleyMeka.OffsetFrame.offBox_double
#print axioms Erdos142Lean.KelleyMeka.OffsetFrame.midpoint_mem
#print axioms Erdos142Lean.KelleyMeka.OffsetFrame.offBox_card_two_mul_le
#print axioms Erdos142Lean.KelleyMeka.OffsetFrame.offBox_shift_overlap
#print axioms Erdos142Lean.KelleyMeka.OffsetFrame.pow_le_of_bernoulli
#print axioms Erdos142Lean.KelleyMeka.OffsetFrame.paid_of_depth
#print axioms Erdos142Lean.KelleyMeka.OffsetFrame.paid_of_coeff
#print axioms Erdos142Lean.KelleyMeka.OffsetFrame.paid_of_box_increment
#print axioms Erdos142Lean.KelleyMeka.OffsetFrame.coeff_or_wiener_large
#print axioms Erdos142Lean.KelleyMeka.Amortise.card_costly_mul_le
#print axioms Erdos142Lean.KelleyMeka.Amortise.costly_card_mul_le
#print axioms Erdos142Lean.KelleyMeka.Amortise.paid_iff_increment
#print axioms Erdos142Lean.KelleyMeka.Amortise.exists_le_ratio
#print axioms Erdos142Lean.KelleyMeka.Amortise.prod_ratio_telescope
#print axioms Erdos142Lean.KelleyMeka.Amortise.exists_factor_ge_root
#print axioms Erdos142Lean.KelleyMeka.Amortise.mixed_total
#print axioms Erdos142Lean.KelleyMeka.Amortise.mixed_budget
#print axioms Erdos142Lean.KelleyMeka.Amortise.slab_keep_gain
#print axioms Erdos142Lean.KelleyMeka.Amortise.slab_count_le_of_kappa
#print axioms Erdos142Lean.KelleyMeka.Amortise.slab_paid_shrink
#print axioms Erdos142Lean.KelleyMeka.Amortise.sum_b_le_of_big_gain
#print axioms Erdos142Lean.KelleyMeka.kmLamW7_eq_factors
#print axioms Erdos142Lean.KelleyMeka.log_inv_kmLamW7
#print axioms Erdos142Lean.KelleyMeka.kmLam6_factor_le
#print axioms Erdos142Lean.KelleyMeka.kmLam6_noChang_le
#print axioms Erdos142Lean.KelleyMeka.kmLam6_noChang_ge
#print axioms Erdos142Lean.KelleyMeka.card_mul_le_sum_of_ge
#print axioms Erdos142Lean.KelleyMeka.card_le_of_sum_le
#print axioms Erdos142Lean.KelleyMeka.ledger_potential_iteration
#print axioms Erdos142Lean.KelleyMeka.paid_mono
#print axioms Erdos142Lean.KelleyMeka.widthStepAt_mono
#print axioms Erdos142Lean.KelleyMeka.widthStepAt_of_unit_shrink
#print axioms Erdos142Lean.KelleyMeka.LocalChangSplitAt.toLocalChangAt
#print axioms Erdos142Lean.KelleyMeka.localChangSplitAt_poly
#print axioms Erdos142Lean.KelleyMeka.FloorSupply.cubic_term_le
#print axioms Erdos142Lean.KelleyMeka.FloorSupply.cubic_diff_le
#print axioms Erdos142Lean.KelleyMeka.FloorSupply.exists_coeff_ge_of_cubic_gap
#print axioms Erdos142Lean.KelleyMeka.FloorSupply.cubic_weight_le
#print axioms Erdos142Lean.KelleyMeka.FloorSupply.floor_supply
#print axioms Erdos142Lean.KelleyMeka.FloorSupply.floor_ge_of_density
#print axioms Erdos142Lean.KelleyMeka.costly_vol_le
#print axioms Erdos142Lean.KelleyMeka.card_lt_of_mixed
#print axioms Erdos142Lean.KelleyMeka.FloorSlab.level_sum_ge
#print axioms Erdos142Lean.KelleyMeka.FloorSlab.exists_slab_of_coeff
#print axioms Erdos142Lean.KelleyMeka.FloorSlab.slab_gain_of_coeff
#print axioms Erdos142Lean.KelleyMeka.FloorSlab.floor_slab_gain
#print axioms Erdos142Lean.KelleyMeka.FloorSlab.dry_density_lt
#print axioms Erdos142Lean.KelleyMeka.FloorSlab.log_dry_density
#print axioms Erdos142Lean.KelleyMeka.MidParity.mid_arc_iff
#print axioms Erdos142Lean.KelleyMeka.MidParity.card_same_class
#print axioms Erdos142Lean.KelleyMeka.MidParity.two_class_sq
#print axioms Erdos142Lean.KelleyMeka.MidParity.sum_sq_ge_of_classes
#print axioms Erdos142Lean.KelleyMeka.MidParity.sum_sq_le_max_mul
#print axioms Erdos142Lean.KelleyMeka.MidParity.exists_class_coeff_ge
#print axioms Erdos142Lean.KelleyMeka.SiftSplit.gap_split
#print axioms Erdos142Lean.KelleyMeka.SiftSplit.sift_term_le
#print axioms Erdos142Lean.KelleyMeka.SiftSplit.sift_dichotomy
#print axioms Erdos142Lean.KelleyMeka.SiftSplit.located_vacuous
#print axioms Erdos142Lean.KelleyMeka.SiftSplit.half_pow_le_of_log
#print axioms Erdos142Lean.KelleyMeka.TentLocal.exists_superlevel_ge
#print axioms Erdos142Lean.KelleyMeka.TentLocal.mixture_pigeonhole
#print axioms Erdos142Lean.KelleyMeka.TentLocal.gibbs_le
#print axioms Erdos142Lean.KelleyMeka.TentLocal.level1_slab
#print axioms Erdos142Lean.KelleyMeka.TentLocal.pair_region
#print axioms Erdos142Lean.KelleyMeka.LevelLedger.level1_slab_batch
#print axioms Erdos142Lean.KelleyMeka.LevelLedger.abs_sum_mul_le_coeffs
#print axioms Erdos142Lean.KelleyMeka.LevelLedger.level1_slab_saturated
#print axioms Erdos142Lean.KelleyMeka.LevelLedger.half_le_log_one_add
#print axioms Erdos142Lean.KelleyMeka.LevelLedger.exp_log_le_of_gain
#print axioms Erdos142Lean.KelleyMeka.LevelLedger.box_expand
#print axioms Erdos142Lean.KelleyMeka.LevelLedger.powerset_sum_split
#print axioms Erdos142Lean.KelleyMeka.LevelLedger.box_gain_of_levels
#print axioms Erdos142Lean.KelleyMeka.card_lt_of_box_slab
#print axioms Erdos142Lean.KelleyMeka.dry_gap_lt
#print axioms Erdos142Lean.KelleyMeka.RadiusLedger.card_calls_le
#print axioms Erdos142Lean.KelleyMeka.RadiusLedger.radius_budget
#print axioms Erdos142Lean.KelleyMeka.RadiusLedger.log_volume_le
#print axioms Erdos142Lean.KelleyMeka.RadiusLedger.card_lt_of_unit_cost
#print axioms Erdos142Lean.KelleyMeka.SiftCase.exists_local_lp_ge
#print axioms Erdos142Lean.KelleyMeka.SiftCase.box_sumset_card
#print axioms Erdos142Lean.KelleyMeka.SiftCase.box_doubling
#print axioms Erdos142Lean.KelleyMeka.SiftCase.local_lp_ge_peak
#print axioms Erdos142Lean.KelleyMeka.SiftCase.cotlar_split
#print axioms Erdos142Lean.KelleyMeka.GiantCotlar.two_tier_radius_budget
#print axioms Erdos142Lean.KelleyMeka.GiantCotlar.giant_step_radius_budget
#print axioms Erdos142Lean.KelleyMeka.GiantCotlar.few_costly_radius_budget
#print axioms Erdos142Lean.KelleyMeka.GiantCotlar.cotlar_geom_le
#print axioms Erdos142Lean.KelleyMeka.GiantCotlar.cotlar_geom_le_two
#print axioms Erdos142Lean.KelleyMeka.GiantCotlar.cotlar_floor_le
#print axioms Erdos142Lean.KelleyMeka.GiantCotlar.sigma_le_of_bounded_height
#print axioms Erdos142Lean.KelleyMeka.GiantLedger.coupled_giant_log_volume_le
#print axioms Erdos142Lean.KelleyMeka.GiantLedger.card_lt_of_coupled_giant
#print axioms Erdos142Lean.KelleyMeka.GiantLedger.giant_step_count_le
#print axioms Erdos142Lean.KelleyMeka.GiantLedger.rank0_slab_pricing
#print axioms Erdos142Lean.KelleyMeka.GiantLedger.wing_slab_gain
#print axioms Erdos142Lean.KelleyMeka.GiantLedger.l2_increment_le_of_bounded_height

#print axioms Erdos142Lean.KelleyMeka.QuadTilt.parallelogram_sq_sum
#print axioms Erdos142Lean.KelleyMeka.QuadTilt.hard_shell_step_le
#print axioms Erdos142Lean.KelleyMeka.QuadTilt.hard_shell_no_3ap_of_step_gt
#print axioms Erdos142Lean.KelleyMeka.QuadTilt.soft_tilt_3ap_ratio
#print axioms Erdos142Lean.KelleyMeka.QuadTilt.soft_tilt_3ap_distortion_ge
#print axioms Erdos142Lean.KelleyMeka.QuadTilt.iter_rank0_volume_le

#print axioms Erdos142Lean.KelleyMeka.CombinedLedger.rank1_slab_count_le
#print axioms Erdos142Lean.KelleyMeka.CombinedLedger.combined_rank_le
#print axioms Erdos142Lean.KelleyMeka.CombinedLedger.combined_log_volume_le
#print axioms Erdos142Lean.KelleyMeka.CombinedLedger.card_lt_of_combined_ledger
#print axioms Erdos142Lean.KelleyMeka.CombinedLedger.combined_sixth_exponent_budget
#print axioms Erdos142Lean.KelleyMeka.CombinedLedger.exists_u2_coeff_ge_of_trilinear

#print axioms Erdos142Lean.KelleyMeka.FlatSpectrum.flat_spectrum_moments
#print axioms Erdos142Lean.KelleyMeka.FlatSpectrum.flat_spectrum_l2_l3_l4_witness
#print axioms Erdos142Lean.KelleyMeka.FlatSpectrum.flat_spectrum_matches_u2_floor
#print axioms Erdos142Lean.KelleyMeka.FlatSpectrum.parseval_weighted_rms_le_of_bh
#print axioms Erdos142Lean.KelleyMeka.FlatSpectrum.l2_mass_above_threshold_le_of_bh
#print axioms Erdos142Lean.KelleyMeka.FlatSpectrum.l2_sum_le_of_pointwise_bh

#print axioms Erdos142Lean.KelleyMeka.BHConcentration.bh_card_sq_le
#print axioms Erdos142Lean.KelleyMeka.BHConcentration.bh_forbids_small_difference_concentration
#print axioms Erdos142Lean.KelleyMeka.BHConcentration.bh_carrier_density_ge
#print axioms Erdos142Lean.KelleyMeka.BHConcentration.bh_height_ge_of_small_diff
#print axioms Erdos142Lean.KelleyMeka.BHConcentration.shao_1d_3ap_ratio_le
#print axioms Erdos142Lean.KelleyMeka.BHConcentration.lp_sum_le_of_pointwise_bh
#print axioms Erdos142Lean.KelleyMeka.BHConcentration.exp_le_one_add_add_two_sq
#print axioms Erdos142Lean.KelleyMeka.BHConcentration.rpow_le_quadratic
#print axioms Erdos142Lean.KelleyMeka.BHConcentration.rpow_avg_le_quadratic
#print axioms Erdos142Lean.KelleyMeka.BHConcentration.shao_1d_lp_moment_le
#print axioms Erdos142Lean.KelleyMeka.BHConcentration.shao_product_3ap_and_lp_bounds
#print axioms Erdos142Lean.KelleyMeka.BHConcentration.shao_lp_barrier_at_sublinear_p

#print axioms Erdos142Lean.KelleyMeka.SumsetComplement.threeAPFree_double_disjoint_offDiag_sum
#print axioms Erdos142Lean.KelleyMeka.SumsetComplement.card_double_inter_le_sdiff
#print axioms Erdos142Lean.KelleyMeka.SumsetComplement.density_le_one_sub_coverage
#print axioms Erdos142Lean.KelleyMeka.SumsetComplement.density_increment_of_sumset_avoiding_in_twoK
#print axioms Erdos142Lean.KelleyMeka.SumsetComplement.bh_sumset_coverage_ge
#print axioms Erdos142Lean.KelleyMeka.SumsetComplement.twoK_slice_dilution_increment

#print axioms Erdos142Lean.KelleyMeka.SumsetComplement.asymmetric_sumset_card_ge_of_bh
#print axioms Erdos142Lean.KelleyMeka.SumsetComplement.partial_narrowing_le_two_pow_neg_d
#print axioms Erdos142Lean.KelleyMeka.SumsetComplement.partial_narrowing_lt_two_pow_neg_d
#print axioms Erdos142Lean.KelleyMeka.SumsetComplement.asymmetric_bohr_sumset_dilution

-- Erdos142Lean.KelleyMeka.HKLBarrier
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.signedSum_eq_card_sub_two_mul_hammingWeight
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.card_halfCube
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.sum_halfCube_signBit_add_eq_zero
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.sum_halfCube_signBit_eq_choose
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.avg_halfCube_signBit_eq_coordBias
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.choose_two_mul_succ
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.coordBias_succ
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.one_le_mul_coordBias_sq
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.coordBias_sq_ge
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.mul_coordBias_sq_le_one
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.coordBias_sq_le
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.sum_blockSet_prod
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.card_blockSet
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.blockSet_density
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.avg_blockSet_signBit
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.avg_blockSet_signBit_add_same_block
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.avg_blockSet_signBit_add_diff_block
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.avg_blockSet_signBit_add_bounds
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.conv2Avg_signedSum
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.conv2Avg_signedSum_var_le
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.conv2Avg_hklTest_ge
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.avg_submodule_signBit_add
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.card_pair_mem_dualAnnihilator_le
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.conv2AffineAvg_signedSum_sq_le
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.conv2AffineAvg_hklTest_le
#print axioms Erdos142Lean.KelleyMeka.HKLBarrier.hkl_twofold_ap_codim_barrier

-- Erdos142Lean.KelleyMeka.CantorBarrier
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.lpNorm_le_of_bound
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantor27_card
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantor27_density
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantor27_only_trivial_3ap
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantor27_threeAP_count
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantor27_lambda3_eq
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantor27_lambda3_lt_half
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantor27_convCount_le
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantor27_normConv_le
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantor27_normConv_lt_four
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantorProd_card
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantorProd_density
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantorProd_threeAP_count
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantorProd_lambda3_eq
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantorProd_lambda3_lt_half
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantorProd_convCount_eq
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantorProd_convCount_le
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantorProd_normConv_eq
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantorProd_normConv_nonneg
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantorProd_normConv_le
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantorProd_normConv_lt_four
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantorProd_normConv_lpNorm_le
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantorProd_normConv_lpNorm_lt_four
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.cantor_density_increment_barrier
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.stanleyCube_card
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.stanleyCube_density
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.zmod3_bit_3ap
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.stanleyCube_only_trivial_3ap
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.stanleyCube_threeAP_count
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.stanleyCube_lambda3_eq
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.stanleyCube_convCount_le
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.stanleyCube_normConv_le
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.stanleyProd_card
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.stanleyProd_density
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.stanleyProd_threeAP_count
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.stanleyProd_lambda3_eq
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.stanleyProd_convCount_eq
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.stanleyProd_convCount_le
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.stanleyProd_normConv_eq
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.stanleyProd_normConv_nonneg
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.stanleyProd_normConv_le
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.stanleyProd_normConv_lpNorm_le
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.stanleyDim_lambda3_lt
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.stanleyDim_lambda3_tendsto_zero
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.stanleyDim_normConv_bound_lt_rpow
#print axioms Erdos142Lean.KelleyMeka.CantorBarrier.generalized_cantor_super_increment_barrier
#print axioms Erdos142Lean.KelleyMeka.SliceRankBarrier.trilinEval_eq_zero_of_sliceDecomp
#print axioms Erdos142Lean.KelleyMeka.SliceRankBarrier.sliceDecomp_of_linear_pullback
#print axioms Erdos142Lean.KelleyMeka.SliceRankBarrier.mem_orthKernel_iff
#print axioms Erdos142Lean.KelleyMeka.SliceRankBarrier.finrank_orthKernel_ge
#print axioms Erdos142Lean.KelleyMeka.SliceRankBarrier.mem_maxPivotSet_iff
#print axioms Erdos142Lean.KelleyMeka.SliceRankBarrier.finrank_le_card_maxPivotSet
#print axioms Erdos142Lean.KelleyMeka.SliceRankBarrier.exists_mem_ne_zero_on_maxPivotSet
#print axioms Erdos142Lean.KelleyMeka.SliceRankBarrier.diagTensor_slice_rank_ge
#print axioms Erdos142Lean.KelleyMeka.SliceRankBarrier.simplexTensor_slice_rank_ge
#print axioms Erdos142Lean.KelleyMeka.SliceRankBarrier.diagTensor_eq_dft_pullback_cyclic3APTensor
#print axioms Erdos142Lean.KelleyMeka.SliceRankBarrier.cyclic3APTensor_slice_rank_ge
#print axioms Erdos142Lean.KelleyMeka.SliceRankBarrier.cyclic3APTensor_complex_slice_rank_ge
#print axioms Erdos142Lean.KelleyMeka.SliceRankBarrier.simplexTensor_eq_char_p_pullback_cyclic3APTensor
#print axioms Erdos142Lean.KelleyMeka.SliceRankBarrier.cyclic3APTensor_charP_slice_rank_ge
#print axioms Erdos142Lean.KelleyMeka.SliceRankBarrier.cyclic3APTensor_char_p_slice_rank_ge
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.base3Nat_lt
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.base3Nat_injective
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.base3Nat_surjective
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.base3Nat_eq_of_zmod_eq
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.salemSpencerEmbed_injective
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.salemSpencer_card
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.salemSpencer_threeAP_free
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.salemSpencer_full_sumset
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.salemSpencer_offdiag_disjoint_two_smul
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.salemSpencer_offdiag_sumset_eq
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.salemSpencer_offdiag_sumset_card
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.salemSpencer_full_sumset_and_offdiag_barrier
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.salemSpencer_disjoint_reflectionSet
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.salemSpencer_union_reflectionSet_eq_univ
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.salemSpencer_separator_eq_indicator
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.salemSpencer_dft_indicator_eq_prod
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.salemSpencer_dft_indicator_ne_zero
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.salemSpencer_circulant_reflection_full_fourier_support
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.lasserreMatrix_symm
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.lasserreMatrix_quadForm_eq
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.lasserreMatrix_psd
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.lasserreMatrix_threeAP_moment_le_one
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.lasserreMatrix_obj_eq
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.lasserre_level2_3ap_sdp_barrier
#print axioms Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers.multiscale_bohr_jensen_shrinkage_barrier
#print axioms Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers.brunn_minkowski_convex_shrinkage_barrier
#print axioms Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers.exp_le_one_add_two_mul
#print axioms Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers.epi_gaussian_shrinkage_barrier
#print axioms Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers.j_step_shrinkage_accumulation_barrier
#print axioms Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers.productLift
#print axioms Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers.normConv
#print axioms Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers.reflectionSet
#print axioms Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers.mem_productLift
#print axioms Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers.productLift_card
#print axioms Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers.productLift_density_eq
#print axioms Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers.productLift_normConv_card
#print axioms Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers.productLift_normConv_eq
#print axioms Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers.productLift_lp_moment_eq
#print axioms Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers.one_ne_zero_zmod
#print axioms Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers.productLift_subset_reflectionSet
#print axioms Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers.isUnit_neg_two_zmod
#print axioms Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers.isUnit_one_zmod
#print axioms Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers.productLift_lp_invariance_and_reflection_flip_barrier
#print axioms Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers.salemSpencer_productLift_lp_invariance_and_reflection_flip_barrier
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.matrix_rank_ge_of_diag_submatrix
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.V₂
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.mem_V₂
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.V₂_card
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.salemSpencer_val_mod_three_ne_two
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.two_mul_sub_val_mod_three_of_mem_V₂
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.two_mul_sub_mem_reflectionSet_of_mem_V₂
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.salemSpencer_noncirculant_haemers_minrank_ge
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.pair_threeAP_free_of_odd
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.independent_zero_pattern_contains_offdiag
#print axioms Erdos142Lean.KelleyMeka.SalemSpencerBarriers.independent_zero_pattern_rank_eq_card
