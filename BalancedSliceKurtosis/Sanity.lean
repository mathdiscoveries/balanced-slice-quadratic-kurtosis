/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BalancedSliceKurtosis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Sanity Theorems for `BalancedSliceKurtosis` (`Challenge.lean`)

Named theorems only, with zero `sorry` and zero `native_decide`:
1. One canonical hypothesis-satisfiability witness (`∃ ..., True`) for every compared theorem
   in `Challenge.lean` (3/3).
2. Affirmative and negative (planted-mutant) calibration tests exercising every public
   specification definition in `Challenge.lean` (`balancedSlice`, `sliceExpect`,
   `centeredQuadForm`, `sliceBlockVal`, `extremalMoment`, `halfSliceQuad`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace BalancedSliceKurtosis

/-! ### Internal Concrete Witness Helpers -/

noncomputable def witnessS4 : Finset (Fin (2 * 4)) :=
  Finset.univ.filter fun i : Fin (2 * 4) => i.val < 4

private theorem witnessS4_card : witnessS4.card = 4 := by
  have hbij : witnessS4.card = (Finset.univ : Finset (Fin 4)).card := by
    symm
    refine Finset.card_bij (fun k _ => (⟨k.1, by omega⟩ : Fin (2 * 4))) ?_ ?_ ?_
    · intro k _; simp [witnessS4, k.2]
    · intro k1 _ k2 _ h; exact Fin.ext (Fin.mk.inj h)
    · intro i hi
      have hlt : i.val < 4 := (Finset.mem_filter.mp hi).2
      exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

noncomputable def witnessA4 : Fin (2 * 4) → Fin (2 * 4) → ℝ :=
  fun i j => if i ∈ witnessS4 ∧ j ∈ witnessS4 then 2 else 0

private theorem witnessA4_quad_eq {x : Fin (2 * 4) → ℝ} (hx : x ∈ balancedSlice 4) :
    centeredQuadForm 4 witnessA4 x = halfSliceQuad 4 witnessS4 x := by
  have hx_sq : ∀ i : Fin (2 * 4), x i * x i = 1 := fun i => by
    rw [← sq]; exact sq_eq_one_of_mem_balancedSlice hx i
  have hsum_sq : (∑ i ∈ witnessS4, x i) ^ 2 =
      4 + ∑ i ∈ witnessS4, ∑ j ∈ witnessS4, if i ≠ j then x i * x j else 0 := by
    have hexp : (∑ i ∈ witnessS4, x i) ^ 2 =
        ∑ i ∈ witnessS4, ∑ j ∈ witnessS4, x i * x j := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hexp]
    have hsplit : ∀ i j : Fin (2 * 4), x i * x j =
        (if i = j then x i * x j else 0) + (if i ≠ j then x i * x j else 0) := by
      intro i j; by_cases h : i = j <;> simp [h]
    have hdiag : ∑ i ∈ witnessS4, ∑ j ∈ witnessS4, (if i = j then x i * x j else 0) = 4 := by
      have ht : ∀ i ∈ witnessS4, ∑ j ∈ witnessS4, (if i = j then x i * x j else 0) = 1 := by
        intro i hi; rw [Finset.sum_ite_eq, if_pos hi, hx_sq i]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, witnessS4_card, nsmul_eq_mul, mul_one]
      norm_num
    have hrew : ∑ i ∈ witnessS4, ∑ j ∈ witnessS4, x i * x j =
        (∑ i ∈ witnessS4, ∑ j ∈ witnessS4, if i = j then x i * x j else 0) +
        (∑ i ∈ witnessS4, ∑ j ∈ witnessS4, if i ≠ j then x i * x j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => hsplit i j
    rw [hrew, hdiag]
  have hQ_dbl : 2 * centeredQuadForm 4 witnessA4 x =
      ∑ i ∈ witnessS4, ∑ j ∈ witnessS4,
        if i ≠ j then 2 * (x i * x j + 1 / (2 * (4 : ℝ) - 1)) else 0 := by
    let F : Fin (2 * 4) → Fin (2 * 4) → ℝ := fun i j =>
      if i ≠ j ∧ i ∈ witnessS4 ∧ j ∈ witnessS4 then 2 * (x i * x j + 1 / (2 * (4 : ℝ) - 1)) else 0
    have hsymF : ∀ i j, F i j = F j i := fun i j => by
      dsimp only [F]
      by_cases hij : i = j
      · subst hij; simp
      · by_cases hi : i ∈ witnessS4 <;> by_cases hj : j ∈ witnessS4 <;>
          simp [hij, Ne.symm hij, hi, hj]; ring
    have hdiagF : ∀ i, F i i = 0 := fun i => by dsimp only [F]; simp
    have hup := sum_symm_eq_two_mul_upper F hsymF hdiagF
    have hQ : centeredQuadForm 4 witnessA4 x =
        ∑ i : Fin (2 * 4), ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * 4) => i < j), F i j := by
      unfold centeredQuadForm witnessA4; dsimp only [F]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      have hne : i ≠ j := ne_of_lt hij
      by_cases hmem : i ∈ witnessS4 ∧ j ∈ witnessS4 <;> simp [hne, hmem]
    rw [hQ, ← hup]
    have hrestrict : ∑ i : Fin (2 * 4), ∑ j : Fin (2 * 4), F i j =
        ∑ i ∈ witnessS4, ∑ j ∈ witnessS4,
          if i ≠ j then 2 * (x i * x j + 1 / (2 * (4 : ℝ) - 1)) else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ witnessS4)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_subset (Finset.subset_univ witnessS4)]
        · refine Finset.sum_congr rfl fun j hj => by dsimp only [F]; simp [hi, hj]
        · intro j _ hj; dsimp only [F]; simp [hj]
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => by dsimp only [F]; simp [hi]
    exact hrestrict
  have hconst_sum : ∑ i ∈ witnessS4, ∑ j ∈ witnessS4, (if i ≠ j then (1 : ℝ) else 0) = 12 := by
    have h1 : ∀ i ∈ witnessS4, ∑ j ∈ witnessS4, (if i ≠ j then (1 : ℝ) else 0) = 3 := by
      intro i hi
      have hsp : ∀ j : Fin (2 * 4), (if i ≠ j then (1 : ℝ) else 0) =
          (1 : ℝ) - (if i = j then (1 : ℝ) else 0) := by
        intro j; by_cases h : i = j <;> simp [h]
      simp_rw [hsp, Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos hi,
        Finset.sum_const, witnessS4_card, nsmul_eq_mul, mul_one]
      norm_num
    rw [Finset.sum_congr rfl h1, Finset.sum_const, witnessS4_card, nsmul_eq_mul]
    norm_num
  have hQ_eval : centeredQuadForm 4 witnessA4 x =
      (∑ i ∈ witnessS4, ∑ j ∈ witnessS4, if i ≠ j then x i * x j else 0) +
      12 / (2 * (4 : ℝ) - 1) := by
    have hsp : ∑ i ∈ witnessS4, ∑ j ∈ witnessS4,
        (if i ≠ j then 2 * (x i * x j + 1 / (2 * (4 : ℝ) - 1)) else 0) =
        2 * (∑ i ∈ witnessS4, ∑ j ∈ witnessS4, if i ≠ j then x i * x j else 0) +
        (2 / (2 * (4 : ℝ) - 1)) * (∑ i ∈ witnessS4, ∑ j ∈ witnessS4, if i ≠ j then (1 : ℝ) else 0) := by
      have ht : ∀ i j : Fin (2 * 4),
          (if i ≠ j then 2 * (x i * x j + 1 / (2 * (4 : ℝ) - 1)) else 0) =
          2 * (if i ≠ j then x i * x j else 0) +
          (2 / (2 * (4 : ℝ) - 1)) * (if i ≠ j then (1 : ℝ) else 0) := by
        intro i j; split_ifs <;> ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsp, hconst_sum] at hQ_dbl
    linarith
  unfold halfSliceQuad
  rw [hQ_eval, hsum_sq]
  ring

private theorem witnessA4_E2_pos :
    0 < sliceExpect 4 (fun x => (centeredQuadForm 4 witnessA4 x) ^ 2) := by
  have heq : sliceExpect 4 (fun x => (centeredQuadForm 4 witnessA4 x) ^ 2) =
      extremalMoment 4 2 := by
    rw [← sliceExpect_halfSliceQuad_pow witnessS4_card 2]
    unfold sliceExpect; congr 1
    refine Finset.sum_congr rfl fun x hx => by dsimp only; rw [witnessA4_quad_eq hx]
  rw [heq]
  exact extremalMoment_two_pos (by omega)

/-! ## 1. Canonical Hypothesis-Satisfiability Witnesses (3/3) -/

theorem extremalMoment_two_pos_nonvacuous :
    ∃ (m : ℕ) (_ : 4 ≤ m), True :=
  ⟨4, le_rfl, trivial⟩

theorem balanced_slice_quadratic_kurtosis_le_nonvacuous :
    ∃ (m : ℕ) (_ : 4 ≤ m) (a : Fin (2 * m) → Fin (2 * m) → ℝ)
      (_ : 0 < sliceExpect m (fun x => (centeredQuadForm m a x) ^ 2)), True :=
  ⟨4, le_rfl, witnessA4, witnessA4_E2_pos, trivial⟩

theorem balanced_slice_quadratic_kurtosis_eq_iff_nonvacuous :
    ∃ (m : ℕ) (_ : 4 ≤ m) (a : Fin (2 * m) → Fin (2 * m) → ℝ)
      (_ : 0 < sliceExpect m (fun x => (centeredQuadForm m a x) ^ 2)), True :=
  ⟨4, le_rfl, witnessA4, witnessA4_E2_pos, trivial⟩

/-! ## 2. Affirmative and Negative Definition Calibration Tests (6/6 Definitions) -/

theorem sanity_balancedSlice_pos :
    signOfSubset 1 ({0} : Finset (Fin (2 * 1))) ∈ balancedSlice 1 :=
  (signOfSubset_mem_balancedSlice_iff 1 {0}).mpr (Finset.card_singleton 0)

theorem sanity_balancedSlice_neg :
    ¬ ((fun _ : Fin (2 * 1) => (1 : ℝ)) ∈ balancedSlice 1) := by
  rw [mem_balancedSlice]
  rintro ⟨_, h0⟩
  simp at h0

theorem sanity_sliceExpect_pos :
    sliceExpect 1 (fun _ => (1 : ℝ)) = 1 := by
  unfold sliceExpect
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_balancedSlice]
  have h2 : Nat.choose (2 * 1) 1 = 2 := by decide
  rw [h2]; norm_num

theorem sanity_sliceExpect_neg :
    sliceExpect 1 (fun _ => (1 : ℝ)) ≠ 0 := by
  rw [sanity_sliceExpect_pos]; norm_num

theorem sanity_centeredQuadForm_pos :
    centeredQuadForm 4 (fun _ _ => 0) (signOfSubset 4 witnessS4) = 0 := by
  unfold centeredQuadForm; simp

theorem sanity_centeredQuadForm_neg :
    centeredQuadForm 4 witnessA4 (signOfSubset 4 witnessS4) ≠ 0 := by
  have hmem : signOfSubset 4 witnessS4 ∈ balancedSlice 4 :=
    (signOfSubset_mem_balancedSlice_iff 4 witnessS4).mpr witnessS4_card
  rw [witnessA4_quad_eq hmem]
  unfold halfSliceQuad
  rw [sum_signOfSubset, Finset.inter_self, witnessS4_card]
  norm_num

theorem sanity_sliceBlockVal_pos :
    sliceBlockVal 4 4 = 96 / 7 := by
  unfold sliceBlockVal; norm_num

theorem sanity_sliceBlockVal_neg :
    sliceBlockVal 4 4 ≠ 0 := by
  rw [sanity_sliceBlockVal_pos]; norm_num

theorem sanity_extremalMoment_pos :
    0 < extremalMoment 4 2 :=
  extremalMoment_two_pos (by omega)

theorem sanity_extremalMoment_neg :
    extremalMoment 4 2 ≠ 0 :=
  ne_of_gt (extremalMoment_two_pos (by omega))

theorem sanity_halfSliceQuad_pos :
    halfSliceQuad 4 witnessS4 (signOfSubset 4 witnessS4) = 96 / 7 := by
  unfold halfSliceQuad
  rw [sum_signOfSubset, Finset.inter_self, witnessS4_card]
  norm_num

theorem sanity_halfSliceQuad_neg :
    halfSliceQuad 4 witnessS4 (signOfSubset 4 witnessS4) ≠ 0 := by
  rw [sanity_halfSliceQuad_pos]; norm_num

end BalancedSliceKurtosis
