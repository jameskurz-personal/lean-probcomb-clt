module

public import ProbCombCLT

/-!
# Axiom & Signature Audit for `ProbCombCLT` (Lean 4.37.0)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT.

Audits every headline theorem across all 16 library modules of `ProbCombCLT`. Every declaration
must depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero `sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms.
-/

-- 1. Parameters.PowerOfTwo
#check @ProbCombCLT.PowerOfTwo.le_two_pow_of_exponent_le
#print axioms ProbCombCLT.PowerOfTwo.le_two_pow_of_exponent_le
#check @ProbCombCLT.PowerOfTwo.add_le_two_pow_max_add_one
#print axioms ProbCombCLT.PowerOfTwo.add_le_two_pow_max_add_one
#check @ProbCombCLT.PowerOfTwo.log_mul
#print axioms ProbCombCLT.PowerOfTwo.log_mul
#check @ProbCombCLT.PowerOfTwo.log_pow
#print axioms ProbCombCLT.PowerOfTwo.log_pow

-- 2. Parameters.BinaryLogarithms
#check @ProbCombCLT.BinaryLog.le_of
#print axioms ProbCombCLT.BinaryLog.le_of
#check @ProbCombCLT.BinaryLog.lt_of
#print axioms ProbCombCLT.BinaryLog.lt_of
#check @ProbCombCLT.BinaryLog.Up.add
#print axioms ProbCombCLT.BinaryLog.Up.add
#check @ProbCombCLT.BinaryLog.Up.div
#print axioms ProbCombCLT.BinaryLog.Up.div
#check @ProbCombCLT.BinaryLog.Up.polyLog
#print axioms ProbCombCLT.BinaryLog.Up.polyLog
#check @ProbCombCLT.BinaryLog.Lo.div
#print axioms ProbCombCLT.BinaryLog.Lo.div

-- 3. Parameters.GrowthScale
#check @ProbCombCLT.nat_add_one_pow_le_pow_self_mul_two_pow
#print axioms ProbCombCLT.nat_add_one_pow_le_pow_self_mul_two_pow
#check @ProbCombCLT.nat_le_of_le_mul_log_pow
#print axioms ProbCombCLT.nat_le_of_le_mul_log_pow
#check @ProbCombCLT.GrowthScale.encard_biUnion_le
#print axioms ProbCombCLT.GrowthScale.encard_biUnion_le
#check @ProbCombCLT.GrowthScale.Absorbs.pow_two_pow_sq_le
#print axioms ProbCombCLT.GrowthScale.Absorbs.pow_two_pow_sq_le
#check @ProbCombCLT.GrowthScale.DimAbsorbs.exists_growthScale_between_levels
#print axioms ProbCombCLT.GrowthScale.DimAbsorbs.exists_growthScale_between_levels

-- 4. Analysis.TensorPowerTrick
#check @ProbCombCLT.eventually_mul_log_add_le_mul
#print axioms ProbCombCLT.eventually_mul_log_add_le_mul
#check @ProbCombCLT.le_of_frequently_nat_mul_le_add_log
#print axioms ProbCombCLT.le_of_frequently_nat_mul_le_add_log
#check @ProbCombCLT.mul_log_eq_mul_log_of_pow_le_pow
#print axioms ProbCombCLT.mul_log_eq_mul_log_of_pow_le_pow
#check @ProbCombCLT.le_of_forall_pow_le_pow_mul_exp
#print axioms ProbCombCLT.le_of_forall_pow_le_pow_mul_exp

-- 5. Analysis.SumBounds
#check @ProbCombCLT.sum_exp_neg_pow_natAbs_le
#print axioms ProbCombCLT.sum_exp_neg_pow_natAbs_le
#check @ProbCombCLT.exp_neg_mul_mul_pow_le
#print axioms ProbCombCLT.exp_neg_mul_mul_pow_le
#check @ProbCombCLT.one_add_log_pow_le_rpow
#print axioms ProbCombCLT.one_add_log_pow_le_rpow
#check @ProbCombCLT.norm_tsum_sub_sum_le
#print axioms ProbCombCLT.norm_tsum_sub_sum_le
#check @ProbCombCLT.hasSum_pi_prod
#print axioms ProbCombCLT.hasSum_pi_prod

-- 6. Combinatorics.CardBound
#check @ProbCombCLT.CardLE.of_fibers
#print axioms ProbCombCLT.CardLE.of_fibers
#check @ProbCombCLT.CardLE.pi_pow
#print axioms ProbCombCLT.CardLE.pi_pow
#check @ProbCombCLT.abs_ncard_triangle_sub_le
#print axioms ProbCombCLT.abs_ncard_triangle_sub_le
#check @ProbCombCLT.exists_classes_mul_abs_sub_le
#print axioms ProbCombCLT.exists_classes_mul_abs_sub_le
#check @ProbCombCLT.mvPolynomial_eq_zero_of_eval_zero_at_prod_finset
#print axioms ProbCombCLT.mvPolynomial_eq_zero_of_eval_zero_at_prod_finset
#check @ProbCombCLT.mvPolynomial_cardLE_of_grid_subset
#print axioms ProbCombCLT.mvPolynomial_cardLE_of_grid_subset
#check @ProbCombCLT.monotone_exists_gap
#print axioms ProbCombCLT.monotone_exists_gap

-- 7. Combinatorics.MethodOfTypes
#check @ProbCombCLT.Discrete.card_image_le_of_comp_perm
#print axioms ProbCombCLT.Discrete.card_image_le_of_comp_perm
#check @ProbCombCLT.Discrete.Rearrangement.card_mul_prod_le
#print axioms ProbCombCLT.Discrete.Rearrangement.card_mul_prod_le
#check @ProbCombCLT.Discrete.sum_le_of_card_mul_prod_le
#print axioms ProbCombCLT.Discrete.sum_le_of_card_mul_prod_le

-- 8. Discrete.Balanced
#check @ProbCombCLT.Discrete.IsBalanced.of_comp
#print axioms ProbCombCLT.Discrete.IsBalanced.of_comp
#check @ProbCombCLT.Discrete.IsBalanced.exists_perm
#print axioms ProbCombCLT.Discrete.IsBalanced.exists_perm
#check @ProbCombCLT.Discrete.IsBalanced.of_surjective_addMonoidHom
#print axioms ProbCombCLT.Discrete.IsBalanced.of_surjective_addMonoidHom
#check @ProbCombCLT.Discrete.IsBalanced.expect_comp
#print axioms ProbCombCLT.Discrete.IsBalanced.expect_comp

-- 9. Discrete.SampleSpace
#check @ProbCombCLT.Discrete.exists_disjoint_pattern_equiv
#print axioms ProbCombCLT.Discrete.exists_disjoint_pattern_equiv
#check @ProbCombCLT.Discrete.exists_mem_localPermsOn_pattern
#print axioms ProbCombCLT.Discrete.exists_mem_localPermsOn_pattern

-- 10. Discrete.Independent
#check @ProbCombCLT.Discrete.uniform_pair_iff
#print axioms ProbCombCLT.Discrete.uniform_pair_iff
#check @ProbCombCLT.Discrete.IsLocal.exists_uniform_independent
#print axioms ProbCombCLT.Discrete.IsLocal.exists_uniform_independent
#check @ProbCombCLT.Discrete.Independent.exists_fixing_smul_left
#print axioms ProbCombCLT.Discrete.Independent.exists_fixing_smul_left
#check @ProbCombCLT.Discrete.Uniform.add_ker
#print axioms ProbCombCLT.Discrete.Uniform.add_ker
#check @ProbCombCLT.Discrete.Uniform.exists_mk_eq
#print axioms ProbCombCLT.Discrete.Uniform.exists_mk_eq

-- 11. Discrete.FinsetEntropy
#check @ProbCombCLT.Discrete.finEntropy_le_expect
#print axioms ProbCombCLT.Discrete.finEntropy_le_expect
#check @ProbCombCLT.Discrete.finEntropy_le_log_card
#print axioms ProbCombCLT.Discrete.finEntropy_le_log_card
#check @ProbCombCLT.Discrete.finEntropy_prod_add_le
#print axioms ProbCombCLT.Discrete.finEntropy_prod_add_le

-- 12. Discrete.Entropy
#check @ProbCombCLT.Discrete.entropy_pair_add_entropy_le
#print axioms ProbCombCLT.Discrete.entropy_pair_add_entropy_le
#check @ProbCombCLT.Discrete.Uniform.entropy_le_of_expect_abs_le
#print axioms ProbCombCLT.Discrete.Uniform.entropy_le_of_expect_abs_le
#check @ProbCombCLT.Discrete.Uniform.entropy_prodMap
#print axioms ProbCombCLT.Discrete.Uniform.entropy_prodMap
#check @ProbCombCLT.Discrete.Uniform.entropy_le_of_expect_sq_le
#print axioms ProbCombCLT.Discrete.Uniform.entropy_le_of_expect_sq_le

-- 13. Discrete.FibreResampling
#check @ProbCombCLT.Discrete.Table.isBalanced_diagonal
#print axioms ProbCombCLT.Discrete.Table.isBalanced_diagonal
#check @ProbCombCLT.Discrete.Table.bijective_lookUp
#print axioms ProbCombCLT.Discrete.Table.bijective_lookUp
#check @ProbCombCLT.Discrete.Uniform.card_mul_entropy_add
#print axioms ProbCombCLT.Discrete.Uniform.card_mul_entropy_add
#check @ProbCombCLT.Discrete.Uniform.entropy_pair_add_le
#print axioms ProbCombCLT.Discrete.Uniform.entropy_pair_add_le

-- 14. CLT.FejerKernel
#check @ProbCombCLT.CLT.fejerKernel_eq_fourier
#print axioms ProbCombCLT.CLT.fejerKernel_eq_fourier
#check @ProbCombCLT.CLT.abs_le_of_smoothed_le
#print axioms ProbCombCLT.CLT.abs_le_of_smoothed_le

-- 15. CLT.GaoWormaldCLT
#check @ProbCombCLT.CLT.pow_eq_sum_stirlingSecond_mul_fallingFact
#print axioms ProbCombCLT.CLT.pow_eq_sum_stirlingSecond_mul_fallingFact
#check @ProbCombCLT.CLT.map_pow_eq_sum_stirlingSecond
#print axioms ProbCombCLT.CLT.map_pow_eq_sum_stirlingSecond
#check @ProbCombCLT.CLT.expect_pow_eq_sum_stirlingSecond
#print axioms ProbCombCLT.CLT.expect_pow_eq_sum_stirlingSecond
#check @ProbCombCLT.CLT.central_sq_eq_fallingFact
#print axioms ProbCombCLT.CLT.central_sq_eq_fallingFact
#check @ProbCombCLT.CLT.central_cube_eq_fallingFact
#print axioms ProbCombCLT.CLT.central_cube_eq_fallingFact
#check @ProbCombCLT.CLT.central_fourth_eq_fallingFact
#print axioms ProbCombCLT.CLT.central_fourth_eq_fallingFact
#check @ProbCombCLT.CLT.binomial_shift_gaussRawMoment
#print axioms ProbCombCLT.CLT.binomial_shift_gaussRawMoment
#check @ProbCombCLT.CLT.sum_choose_neg_one_pow_mul_pow_eq_zero
#print axioms ProbCombCLT.CLT.sum_choose_neg_one_pow_mul_pow_eq_zero
#check @ProbCombCLT.CLT.tendsto_standardized_central_moment_of_raw_expansion
#print axioms ProbCombCLT.CLT.tendsto_standardized_central_moment_of_raw_expansion
#check @ProbCombCLT.CLT.tendsto_standardized_central_moment_of_factorial_expansion
#print axioms ProbCombCLT.CLT.tendsto_standardized_central_moment_of_factorial_expansion
#check @ProbCombCLT.CLT.tendsto_variance_ratio_of_factorial
#print axioms ProbCombCLT.CLT.tendsto_variance_ratio_of_factorial
#check @ProbCombCLT.CLT.card_abs_sub_ge_le_of_factorial
#print axioms ProbCombCLT.CLT.card_abs_sub_ge_le_of_factorial

-- 16. CLT.GaussianTransfer
#check @ProbCombCLT.CLT.hasDerivAt_stdNormalCDF
#print axioms ProbCombCLT.CLT.hasDerivAt_stdNormalCDF
#check @ProbCombCLT.CLT.stdNormalCDF_neg
#print axioms ProbCombCLT.CLT.stdNormalCDF_neg
#check @ProbCombCLT.CLT.tendsto_stdNormalCDF_atTop
#print axioms ProbCombCLT.CLT.tendsto_stdNormalCDF_atTop
#check @ProbCombCLT.CLT.tendsto_stdNormalCDF_atBot
#print axioms ProbCombCLT.CLT.tendsto_stdNormalCDF_atBot
#check @ProbCombCLT.CLT.stdNormalCDF_quantile
#print axioms ProbCombCLT.CLT.stdNormalCDF_quantile
#check @ProbCombCLT.CLT.stdNormalCDF_interval_le_symmetric
#print axioms ProbCombCLT.CLT.stdNormalCDF_interval_le_symmetric
#check @ProbCombCLT.CLT.minMassWidth_stdNormalCDF
#print axioms ProbCombCLT.CLT.minMassWidth_stdNormalCDF
#check @ProbCombCLT.CLT.tendsto_uniform_of_tendstoCDF
#print axioms ProbCombCLT.CLT.tendsto_uniform_of_tendstoCDF
#check @ProbCombCLT.CLT.tendsto_minMassWidth_of_tendstoCDF
#print axioms ProbCombCLT.CLT.tendsto_minMassWidth_of_tendstoCDF
#check @ProbCombCLT.CLT.tendsto_minMassWidth_rescaled
#print axioms ProbCombCLT.CLT.tendsto_minMassWidth_rescaled
#check @ProbCombCLT.CLT.tendsto_intIntervalWidth_of_tendstoCDF
#print axioms ProbCombCLT.CLT.tendsto_intIntervalWidth_of_tendstoCDF
#check @ProbCombCLT.CLT.tendstoCDF_of_slutsky_sandwich
#print axioms ProbCombCLT.CLT.tendstoCDF_of_slutsky_sandwich
#check @ProbCombCLT.CLT.tendstoCDF_of_measure_slutsky
#print axioms ProbCombCLT.CLT.tendstoCDF_of_measure_slutsky
#check @ProbCombCLT.CLT.tendsto_minMassWidth_of_measure_slutsky
#print axioms ProbCombCLT.CLT.tendsto_minMassWidth_of_measure_slutsky
#check @ProbCombCLT.CLT.tendstoCDF_stdNormal_of_fejer_smoothed
#print axioms ProbCombCLT.CLT.tendstoCDF_stdNormal_of_fejer_smoothed
