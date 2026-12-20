/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BalancedSliceKurtosis

/-!
# Axiom Verification for `BalancedSliceKurtosis`

Explicit `#print axioms` audit for all 3 compared declarations plus all public supporting
theorems across `Defs`, `RowCentering`, `SliceMoments`, `TripleErrors`, `SpectralError`,
and `Main`.
-/

-- Compared theorems (3/3)
#print axioms BalancedSliceKurtosis.extremalMoment_two_pos
#print axioms BalancedSliceKurtosis.balanced_slice_quadratic_kurtosis_le
#print axioms BalancedSliceKurtosis.balanced_slice_quadratic_kurtosis_eq_iff

-- Supporting theorems: Defs
#print axioms BalancedSliceKurtosis.mem_balancedSlice
#print axioms BalancedSliceKurtosis.sq_eq_one_of_mem_balancedSlice
#print axioms BalancedSliceKurtosis.sum_signOfSubset
#print axioms BalancedSliceKurtosis.signOfSubset_mem_balancedSlice_iff
#print axioms BalancedSliceKurtosis.posSetOfSign_signOfSubset
#print axioms BalancedSliceKurtosis.signOfSubset_posSetOfSign
#print axioms BalancedSliceKurtosis.posSetOfSign_card
#print axioms BalancedSliceKurtosis.card_balancedSlice
#print axioms BalancedSliceKurtosis.sum_balancedSlice_eq_powersetCard
#print axioms BalancedSliceKurtosis.card_powersetCard_inter_eq
#print axioms BalancedSliceKurtosis.sliceExpect_halfSliceQuad_pow

-- Supporting theorems: RowCentering
#print axioms BalancedSliceKurtosis.symmOffDiag_symm
#print axioms BalancedSliceKurtosis.symmOffDiag_diag
#print axioms BalancedSliceKurtosis.centeredMatrix_symm
#print axioms BalancedSliceKurtosis.centeredMatrix_diag
#print axioms BalancedSliceKurtosis.sum_shiftU
#print axioms BalancedSliceKurtosis.centeredMatrix_rowSum
#print axioms BalancedSliceKurtosis.sum_symm_eq_two_mul_upper
#print axioms BalancedSliceKurtosis.sum_slice_kernel_offDiag
#print axioms BalancedSliceKurtosis.centeredQuadForm_eq_half_quad
#print axioms BalancedSliceKurtosis.matB_symm
#print axioms BalancedSliceKurtosis.rowSq_eq_sum_sq
#print axioms BalancedSliceKurtosis.matB_rowSum
#print axioms BalancedSliceKurtosis.invS_nonneg

-- Supporting theorems: SliceMoments
#print axioms BalancedSliceKurtosis.sliceV_pos
#print axioms BalancedSliceKurtosis.sliceV_ratio_3_4
#print axioms BalancedSliceKurtosis.sliceV_ratio_2_3
#print axioms BalancedSliceKurtosis.sliceExpect_quad_sq
#print axioms BalancedSliceKurtosis.sliceExpect_quad_pow_four_div

-- Supporting theorems: TripleErrors
#print axioms BalancedSliceKurtosis.errJ_nonneg
#print axioms BalancedSliceKurtosis.errJ_eq
#print axioms BalancedSliceKurtosis.errH_nonneg
#print axioms BalancedSliceKurtosis.errW_nonneg
#print axioms BalancedSliceKurtosis.errH_eq
#print axioms BalancedSliceKurtosis.errW_eq

-- Supporting theorems: SpectralError
#print axioms BalancedSliceKurtosis.extremalMatrix_symm
#print axioms BalancedSliceKurtosis.extremalMatrix_diag
#print axioms BalancedSliceKurtosis.extremalMatrix_offDiag
#print axioms BalancedSliceKurtosis.extremalMatrix_rowSum
#print axioms BalancedSliceKurtosis.eigenvalue_pair_residual
#print axioms BalancedSliceKurtosis.eigenvalue_single_exception_of_zero
#print axioms BalancedSliceKurtosis.spectral_decomp_on_onesOrtho
#print axioms BalancedSliceKurtosis.errZ_nonneg
#print axioms BalancedSliceKurtosis.rigidity_of_errZ_zero

-- Supporting theorems: Main
#print axioms BalancedSliceKurtosis.weightAlpha_pos
#print axioms BalancedSliceKurtosis.weightBeta_pos
#print axioms BalancedSliceKurtosis.weightGamma_pos
#print axioms BalancedSliceKurtosis.weightDelta_pos
#print axioms BalancedSliceKurtosis.master_fourth_moment_identity
#print axioms BalancedSliceKurtosis.extremalMatrix_quad_eq
#print axioms BalancedSliceKurtosis.extremalMatrix_errors_zero
#print axioms BalancedSliceKurtosis.bound_const_eq_extremal_kurtosis
