import Tier1C

/-! # Tier 1C: odd projected moments

Kernel audit of the exported theorems and the three explicit small-length bases. -/

-- Time-domain push and Fourier coordinates
#print axioms Tier1C.fold_reflect
#print axioms Tier1C.push_powerTensor
#print axioms Tier1C.push_fullMoment
#print axioms Tier1C.push_fullMixture
#print axioms Tier1C.dihedralView_mul
#print axioms Tier1C.fullMoment_group_average
#print axioms Tier1C.fullMoment_mem
#print axioms Tier1C.mixture_mem_invariantSpace
#print axioms Tier1C.mixture_fibers_of_injective
#print axioms Tier1C.positiveSite_val
#print axioms Tier1C.positiveSite_ne_zero
#print axioms Tier1C.neg_positiveSite_val
#print axioms Tier1C.sum_indexedSites
#print axioms Tier1C.foldDual_zero
#print axioms Tier1C.foldDual_positiveSite
#print axioms Tier1C.foldDual_neg_positiveSite
#print axioms Tier1C.foldDual_even
#print axioms Tier1C.mem_range_foldDual_iff
#print axioms Tier1C.positiveSite_inj
#print axioms Tier1C.neg_positiveSite_ne_positiveSite
#print axioms Tier1C.foldDual_eq_sum
#print axioms Tier1C.foldDual_pairing
#print axioms Tier1C.dft_foldDual_range_iff
#print axioms Tier1C.mixedContraction_synthesis
#print axioms Tier1C.eq_zero_of_spectralCoeff_zero
#print axioms Tier1C.spectralCoeff_neg
#print axioms Tier1C.spectralCoeff_perm
#print axioms Tier1C.spectralCoeff_zero_of_sum_ne
#print axioms Tier1C.mixedContraction_foldDual
#print axioms Tier1C.push_zero_iff_foldDual
#print axioms Tier1C.foldDual_tests_iff_fourier
#print axioms Tier1C.cosineWave_even
#print axioms Tier1C.cosineWave_at_zero
#print axioms Tier1C.cosineWave_zero_frequency
#print axioms Tier1C.cosineWave_sub_dc_mem_foldDual
#print axioms Tier1C.signed_freq_unique
#print axioms Tier1C.push_zero_iff_cosine_hyperplane
#print axioms Tier1C.wave_neg
#print axioms Tier1C.evenCoeff_signedFreq
#print axioms Tier1C.evenCoeff_perm
#print axioms Tier1C.evenCoeff_eq_sign_sum
#print axioms Tier1C.evenCoeff_zero_of_nonresonant
#print axioms Tier1C.spectralCoeff_zero_of_evenCoeff_zero
#print axioms Tier1C.cosine_difference
#print axioms Tier1C.eq_zero_of_evenCoeff
#print axioms Tier1C.kernel_difference

-- Cubic and quartic recovery
#print axioms Tier1C.cubic_injective
#print axioms Tier1C.quartic_injective_of_reduction
#print axioms Tier1C.quartic_large_reduction
#print axioms Tier1C.quartic_boundary_reduction
#print axioms Tier1C.quartic_large_injective
#print axioms Tier1C.quartic_injective
#print axioms Tier1C.cubic_mixture_fibers
#print axioms Tier1C.quartic_mixture_fibers

-- Finite kernels and the sharp threshold
#print axioms Tier1C.OrbitChart.finrank
#print axioms Tier1C.push_lift_rat
#print axioms Tier1C.independent_lifted_kernel
#print axioms Tier1C.kernel_finrank_lower_of_freeColumns
#print axioms Tier1C.auditBasis5_free
#print axioms Tier1C.auditBasis5_independent
#print axioms Tier1C.auditBasis7_free
#print axioms Tier1C.auditBasis7_independent
#print axioms Tier1C.auditBasis9_free
#print axioms Tier1C.auditBasis9_independent
#print axioms Tier1C.auditBasis5_outputs
#print axioms Tier1C.auditBasis7_outputs
#print axioms Tier1C.auditBasis9_outputs
#print axioms Tier1C.auditBasis5_lift_mem_ker
#print axioms Tier1C.auditBasis5_lift_independent
#print axioms Tier1C.quartic_kernel5_lower
#print axioms Tier1C.auditBasis7_lift_mem_ker
#print axioms Tier1C.auditBasis7_lift_independent
#print axioms Tier1C.quartic_kernel7_lower
#print axioms Tier1C.auditBasis9_lift_mem_ker
#print axioms Tier1C.auditBasis9_lift_independent
#print axioms Tier1C.quartic_kernel9_lower
#print axioms Tier1C.orbit_minor_rank
#print axioms Tier1C.quartic_rank_nullity_5
#print axioms Tier1C.quartic_kernel_dim_5
#print axioms Tier1C.quarticKernelBasis5_apply
#print axioms Tier1C.quartic_rank_nullity_7
#print axioms Tier1C.quartic_kernel_dim_7
#print axioms Tier1C.quarticKernelBasis7_apply
#print axioms Tier1C.quartic_rank_nullity_9
#print axioms Tier1C.quartic_kernel_dim_9
#print axioms Tier1C.quarticKernelBasis9_apply
#print axioms Tier1C.quartic_noninjective_length_one
#print axioms Tier1C.quartic_noninjective_length_three
#print axioms Tier1C.quartic_injective_iff

#print axioms Tier1C.quarticKernelBasis5
#print axioms Tier1C.quarticKernelBasis7
#print axioms Tier1C.quarticKernelBasis9
