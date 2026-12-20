/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BalancedSliceKurtosis.RowCentering
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace BalancedSliceKurtosis

/-! ### Section 3 (Parts 1–3): Nonnegative Error Quantities `J`, `E_H`, `E_W` -/

/-- Row-norm variance `J = ∑_i (r_i - s / n)^2 = R - s^2 / n`. -/
noncomputable def errJ {n : ℕ} (A : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (rowSq A i - invS A / (n : ℝ)) ^ 2

theorem errJ_nonneg {n : ℕ} (A : Fin n → Fin n → ℝ) : 0 ≤ errJ A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem errJ_eq {n : ℕ} (hn : 0 < n) (A : Fin n → Fin n → ℝ) :
    errJ A = invR A - (invS A) ^ 2 / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
  unfold errJ invR
  have h1 : ∀ i : Fin n, (rowSq A i - invS A / (n : ℝ)) ^ 2 =
      (rowSq A i) ^ 2 - 2 * (invS A / (n : ℝ)) * rowSq A i + (invS A / (n : ℝ)) ^ 2 := by
    intro i; ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (∑ i : Fin n, rowSq A i ^ 2) - 2 * (invS A / (n : ℝ)) * invS A +
    (n : ℝ) * (invS A / (n : ℝ)) ^ 2 = (∑ i : Fin n, rowSq A i ^ 2) - invS A ^ 2 / (n : ℝ)
  field_simp; ring

/-- Off-diagonal array `D_{ij} = B_{ij} - 2 A_{ij}^2`. -/
def arrD {n : ℕ} (A : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  matB A i j - 2 * (A i j) ^ 2

/-- Off-diagonal array `G_{ij} = -B_{ij} - A_{ij}^2`. -/
def arrG {n : ℕ} (A : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  -matB A i j - (A i j) ^ 2

/-- Symmetric triple array `H_{ijk} = A_{ij} A_{ik} + A_{ij} A_{jk} + A_{ik} A_{jk}`. -/
def arrH {n : ℕ} (A : Fin n → Fin n → ℝ) (i j k : Fin n) : ℝ :=
  A i j * A i k + A i j * A j k + A i k * A j k

/-- Projected symmetric triple array `h_{ijk}`. -/
noncomputable def arrh {n : ℕ} (A : Fin n → Fin n → ℝ) (i j k : Fin n) : ℝ :=
  (arrD A i j + arrD A i k + arrD A j k) / ((n : ℝ) - 4) +
  3 * (rowSq A i + rowSq A j + rowSq A k) / (((n : ℝ) - 4) * ((n : ℝ) - 3)) -
  3 * invS A / (((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2))

/-- Antisymmetric triple array `W_{ijk} = A_{ij} (A_{ik} - A_{jk})`. -/
def arrW {n : ℕ} (A : Fin n → Fin n → ℝ) (i j k : Fin n) : ℝ :=
  A i j * (A i k - A j k)

/-- Projected antisymmetric triple array `w_{ijk} = (G_{ik} - G_{jk}) / (n - 1)`. -/
noncomputable def arrw {n : ℕ} (A : Fin n → Fin n → ℝ) (i j k : Fin n) : ℝ :=
  (arrG A i k - arrG A j k) / ((n : ℝ) - 1)

/-- Ordered pairwise-distinct triple sum `∑_* f(i, j, k)`. -/
def sumDistinctTriples {n : ℕ} (f : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i j k else 0

/-- Symmetric triple error `E_H = (1/3) ∑_* (H_{ijk} - h_{ijk})^2`. -/
noncomputable def errH {n : ℕ} (A : Fin n → Fin n → ℝ) : ℝ :=
  (1 / 3 : ℝ) * sumDistinctTriples fun i j k => (arrH A i j k - arrh A i j k) ^ 2

/-- Antisymmetric triple error `E_W = (1/2) ∑_* (W_{ijk} - w_{ijk})^2`. -/
noncomputable def errW {n : ℕ} (A : Fin n → Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * sumDistinctTriples fun i j k => (arrW A i j k - arrw A i j k) ^ 2

theorem errH_nonneg {n : ℕ} (A : Fin n → Fin n → ℝ) : 0 ≤ errH A := by
  unfold errH sumDistinctTriples
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

theorem errW_nonneg {n : ℕ} (A : Fin n → Fin n → ℝ) : 0 ≤ errW A := by
  unfold errW sumDistinctTriples
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-! ### Off-Diagonal Marginal Sums for `D`, `G`, `H`, `h`, `W`, `w` -/

private theorem sum_offDiag_matB {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hrow : ∀ i, ∑ j : Fin n, A i j = 0) (i : Fin n) :
    ∑ j : Fin n, (if i ≠ j then matB A i j else 0) = -rowSq A i := by
  have h0 := matB_rowSum hrow i
  have hsplit : ∑ j : Fin n, matB A i j =
      (∑ j : Fin n, if i ≠ j then matB A i j else 0) + matB A i i := by
    have : ∀ j : Fin n, matB A i j =
        (if i ≠ j then matB A i j else 0) + (if i = j then matB A i j else 0) := by
      intro j; by_cases h : i = j
      · subst h; rw [if_neg (not_not.mpr rfl), if_pos rfl, zero_add]
      · rw [if_pos h, if_neg h, add_zero]
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
  change _ = -matB A i i
  linarith

private theorem sum_offDiag_sq {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0) (i : Fin n) :
    ∑ j : Fin n, (if i ≠ j then (A i j) ^ 2 else 0) = rowSq A i := by
  rw [rowSq_eq_sum_sq hsym]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h; simp [hdiag]
  · simp [h]

private theorem sum_offDiag_arrD {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0)
    (hrow : ∀ i, ∑ j : Fin n, A i j = 0) (i : Fin n) :
    ∑ j : Fin n, (if i ≠ j then arrD A i j else 0) = -3 * rowSq A i := by
  have h1 : ∀ j : Fin n, (if i ≠ j then arrD A i j else 0) =
      (if i ≠ j then matB A i j else 0) - 2 * (if i ≠ j then (A i j) ^ 2 else 0) := by
    intro j; unfold arrD; split_ifs <;> ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_offDiag_matB hrow i, sum_offDiag_sq hsym hdiag i]; ring

private theorem sum_offDiag_arrG {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0)
    (hrow : ∀ i, ∑ j : Fin n, A i j = 0) (i : Fin n) :
    ∑ j : Fin n, (if i ≠ j then arrG A i j else 0) = 0 := by
  have h1 : ∀ j : Fin n, (if i ≠ j then arrG A i j else 0) =
      -(if i ≠ j then matB A i j else 0) - (if i ≠ j then (A i j) ^ 2 else 0) := by
    intro j; unfold arrG; split_ifs <;> ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [sum_offDiag_matB hrow i, sum_offDiag_sq hsym hdiag i]; ring

/-- For `i ≠ j`, `∑_{k ≠ i, j} H_{ijk} = D_{ij}`. -/
private theorem sum_k_arrH {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0)
    (hrow : ∀ i, ∑ j : Fin n, A i j = 0) {i j : Fin n} (hij : i ≠ j) :
    ∑ k : Fin n, (if i ≠ k ∧ j ≠ k then arrH A i j k else 0) = arrD A i j := by
  have h1 : ∀ k : Fin n, (if i ≠ k ∧ j ≠ k then arrH A i j k else 0) =
      arrH A i j k - (if k = i then arrH A i j k else 0) - (if k = j then arrH A i j k else 0) := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [hij, hij.symm]
    · by_cases hkj : k = j
      · subst hkj; simp [hij, hij.symm]
      · have hik : i ≠ k := Ne.symm hki
        have hjk : j ≠ k := Ne.symm hkj
        simp [hki, hkj, hik, hjk]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  have hHi : arrH A i j i = (A i j) ^ 2 := by
    unfold arrH; rw [hdiag, hsym j i]; ring
  have hHj : arrH A i j j = (A i j) ^ 2 := by
    unfold arrH; rw [hdiag]; ring
  have hsumH : ∑ k : Fin n, arrH A i j k = matB A i j := by
    unfold arrH matB
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hrow, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsym j k]
  rw [hsumH, hHi, hHj]
  unfold arrD; ring

/-- Helper: count of `k ≠ i, j` for `i ≠ j` is `n - 2`. -/
private theorem card_ne_two {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ((Finset.univ.filter (fun k : Fin n => i ≠ k ∧ j ≠ k)).card : ℝ) = (n : ℝ) - 2 := by
  have hset : Finset.univ.filter (fun k : Fin n => i ≠ k ∧ j ≠ k) =
      (Finset.univ.erase i).erase j := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase]
    exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h2, Ne.symm h1⟩, fun ⟨h2, h1⟩ => ⟨Ne.symm h1, Ne.symm h2⟩⟩
  rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have h2 : 2 ≤ n := by
    have hcard : ({i, j} : Finset (Fin n)).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    rw [Finset.card_pair hij, Fintype.card_fin] at hcard
    exact hcard
  rw [Nat.cast_sub (by omega : 1 ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast; ring

/-- For `i ≠ j`, `∑_{k ≠ i, j} h_{ijk} = D_{ij}`. -/
private theorem sum_k_arrh {n : ℕ} (hn : 8 ≤ n) {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0)
    (hrow : ∀ i, ∑ j : Fin n, A i j = 0) {i j : Fin n} (hij : i ≠ j) :
    ∑ k : Fin n, (if i ≠ k ∧ j ≠ k then arrh A i j k else 0) = arrD A i j := by
  have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h4 : (n : ℝ) - 4 ≠ 0 := by linarith
  have h3 : (n : ℝ) - 3 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hcard : ∑ k : Fin n, (if i ≠ k ∧ j ≠ k then (1 : ℝ) else 0) = (n : ℝ) - 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_ne_two hij]
  have hsumD_i : ∑ k : Fin n, (if i ≠ k ∧ j ≠ k then arrD A i k else 0) =
      -3 * rowSq A i - arrD A i j := by
    have h := sum_offDiag_arrD hsym hdiag hrow i
    have hsp : ∀ k : Fin n, (if i ≠ k then arrD A i k else 0) =
        (if i ≠ k ∧ j ≠ k then arrD A i k else 0) + (if k = j then arrD A i k else 0) := by
      intro k
      by_cases hkj : k = j
      · subst hkj; simp [hij]
      · simp [hkj, Ne.symm hkj]
    simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at h
    linarith
  have hsumD_j : ∑ k : Fin n, (if i ≠ k ∧ j ≠ k then arrD A j k else 0) =
      -3 * rowSq A j - arrD A i j := by
    have h := sum_offDiag_arrD hsym hdiag hrow j
    have hsp : ∀ k : Fin n, (if j ≠ k then arrD A j k else 0) =
        (if i ≠ k ∧ j ≠ k then arrD A j k else 0) + (if k = i then arrD A j k else 0) := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [hij.symm]
      · simp [hki, Ne.symm hki]
    simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at h
    have hDsym : arrD A j i = arrD A i j := by
      unfold arrD; rw [matB_symm hsym, hsym j i]
    linarith
  have hsumr : ∑ k : Fin n, (if i ≠ k ∧ j ≠ k then rowSq A k else 0) =
      invS A - rowSq A i - rowSq A j := by
    have hsp : ∀ k : Fin n, rowSq A k =
        (if i ≠ k ∧ j ≠ k then rowSq A k else 0) +
        (if k = i then rowSq A k else 0) + (if k = j then rowSq A k else 0) := by
      intro k
      by_cases hki : k = i
      · subst hki
        have h1 : ¬ (k ≠ k ∧ j ≠ k) := fun ⟨h, _⟩ => h rfl
        rw [if_neg h1, if_pos rfl, if_neg hij, zero_add, add_zero]
      · by_cases hkj : k = j
        · subst hkj
          have h1 : ¬ (i ≠ k ∧ k ≠ k) := fun ⟨_, h⟩ => h rfl
          rw [if_neg h1, if_neg hki, if_pos rfl, zero_add, zero_add]
        · have h1 : i ≠ k ∧ j ≠ k := ⟨Ne.symm hki, Ne.symm hkj⟩
          rw [if_pos h1, if_neg hki, if_neg hkj, add_zero, add_zero]
    have hs : invS A = ∑ k : Fin n, rowSq A k := rfl
    rw [Finset.sum_congr rfl fun k _ => hsp k] at hs
    simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at hs
    linarith
  have hterm : ∀ k : Fin n, (if i ≠ k ∧ j ≠ k then arrh A i j k else 0) =
      (arrD A i j / ((n : ℝ) - 4) +
        3 * (rowSq A i + rowSq A j) / (((n : ℝ) - 4) * ((n : ℝ) - 3)) -
        3 * invS A / (((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2))) *
        (if i ≠ k ∧ j ≠ k then (1 : ℝ) else 0) +
      (1 / ((n : ℝ) - 4)) * (if i ≠ k ∧ j ≠ k then arrD A i k else 0) +
      (1 / ((n : ℝ) - 4)) * (if i ≠ k ∧ j ≠ k then arrD A j k else 0) +
      (3 / (((n : ℝ) - 4) * ((n : ℝ) - 3))) *
        (if i ≠ k ∧ j ≠ k then rowSq A k else 0) := by
    intro k; unfold arrh; split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcard, hsumD_i, hsumD_j, hsumr]
  field_simp; ring

/-- Key `E_H` formula (Eq. 3). -/
theorem errH_eq {n : ℕ} (hn : 8 ≤ n) {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0)
    (hrow : ∀ i, ∑ j : Fin n, A i j = 0) :
    errH A = invR A - invF A + 2 * invT A -
      (invU A - invR A - 4 * invT A + 4 * invF A) / ((n : ℝ) - 4) +
      9 * invR A / (((n : ℝ) - 4) * ((n : ℝ) - 3)) -
      3 * (invS A) ^ 2 / (((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2)) := by
  have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h4 : (n : ℝ) - 4 ≠ 0 := by linarith
  have h3 : (n : ℝ) - 3 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  -- Symmetry of H and h
  have hH_sym12 : ∀ i j k, arrH A i j k = arrH A j i k := fun i j k => by
    unfold arrH; rw [hsym j i]; ring
  have hH_sym23 : ∀ i j k, arrH A i j k = arrH A i k j := fun i j k => by
    unfold arrH; rw [hsym k j]; ring
  have hD_sym : ∀ i j, arrD A i j = arrD A j i := fun i j => by
    unfold arrD; rw [matB_symm hsym, hsym j i]
  have hh_sym12 : ∀ i j k, arrh A i j k = arrh A j i k := fun i j k => by
    unfold arrh; rw [hD_sym j i]; ring
  have hh_sym23 : ∀ i j k, arrh A i j k = arrh A i k j := fun i j k => by
    unfold arrh; rw [hD_sym k j]; ring
  -- Orthogonality: ∑_* (H - h) * h = 0, so ∑_* (H - h)^2 = ∑_* H^2 - ∑_* H * h
  have horth : ∀ (g : Fin n → Fin n → ℝ),
      (sumDistinctTriples fun i j k => (arrH A i j k - arrh A i j k) * g i j) = 0 := by
    intro g
    unfold sumDistinctTriples
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · have hterm : ∀ k : Fin n,
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (arrH A i j k - arrh A i j k) * g i j else 0) =
          ((if i ≠ k ∧ j ≠ k then arrH A i j k else 0) -
           (if i ≠ k ∧ j ≠ k then arrh A i j k else 0)) * g i j := by
        intro k; by_cases hk : i ≠ k ∧ j ≠ k <;> simp [hij, hk]
      simp_rw [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib]
      rw [sum_k_arrH hsym hdiag hrow hij, sum_k_arrh hn hsym hdiag hrow hij, sub_self, zero_mul]
  -- By symmetry of (H - h), same holds for g i k and g j k
  have horth_ik : ∀ (g : Fin n → Fin n → ℝ),
      (sumDistinctTriples fun i j k => (arrH A i j k - arrh A i j k) * g i k) = 0 := by
    intro g
    have hsw : (sumDistinctTriples fun i j k => (arrH A i j k - arrh A i j k) * g i k) =
        (sumDistinctTriples fun i j k => (arrH A i j k - arrh A i j k) * g i j) := by
      unfold sumDistinctTriples
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have hcond : (i ≠ k ∧ i ≠ j ∧ k ≠ j) ↔ (i ≠ j ∧ i ≠ k ∧ j ≠ k) :=
        ⟨fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩, fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩⟩
      by_cases hc : i ≠ j ∧ i ≠ k ∧ j ≠ k
      · rw [if_pos (hcond.mpr hc), if_pos hc]; dsimp only; rw [hH_sym23, hh_sym23]
      · rw [if_neg (mt hcond.mp hc), if_neg hc]
    rw [hsw, horth]
  have horth_jk : ∀ (g : Fin n → Fin n → ℝ),
      (sumDistinctTriples fun i j k => (arrH A i j k - arrh A i j k) * g j k) = 0 := by
    intro g
    have hsw : (sumDistinctTriples fun i j k => (arrH A i j k - arrh A i j k) * g j k) =
        (sumDistinctTriples fun i j k => (arrH A i j k - arrh A i j k) * g i k) := by
      unfold sumDistinctTriples
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      have hcond : (j ≠ i ∧ j ≠ k ∧ i ≠ k) ↔ (i ≠ j ∧ i ≠ k ∧ j ≠ k) :=
        ⟨fun ⟨a, b, c⟩ => ⟨a.symm, c, b⟩, fun ⟨a, b, c⟩ => ⟨a.symm, c, b⟩⟩
      by_cases hc : i ≠ j ∧ i ≠ k ∧ j ≠ k
      · rw [if_pos (hcond.mpr hc), if_pos hc]; dsimp only; rw [hH_sym12, hh_sym12]
      · rw [if_neg (mt hcond.mp hc), if_neg hc]
    rw [hsw, horth_ik]
  have hHh_eq_hh : (sumDistinctTriples fun i j k => (arrH A i j k - arrh A i j k) * arrh A i j k) = 0 := by
    have hdecomp : ∀ i j k : Fin n,
        (arrH A i j k - arrh A i j k) * arrh A i j k =
        (arrH A i j k - arrh A i j k) *
          (arrD A i j / ((n : ℝ) - 4) +
            3 * rowSq A i / (((n : ℝ) - 4) * ((n : ℝ) - 3)) -
            3 * invS A / (((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2))) +
        (arrH A i j k - arrh A i j k) *
          (arrD A i k / ((n : ℝ) - 4) +
            3 * rowSq A k / (((n : ℝ) - 4) * ((n : ℝ) - 3))) +
        (arrH A i j k - arrh A i j k) *
          (arrD A j k / ((n : ℝ) - 4) +
            3 * rowSq A j / (((n : ℝ) - 4) * ((n : ℝ) - 3))) := by
      intro i j k; unfold arrh; ring
    have hsum_add : ∀ f1 f2 f3 : Fin n → Fin n → Fin n → ℝ,
        sumDistinctTriples (fun i j k => f1 i j k + f2 i j k + f3 i j k) =
        sumDistinctTriples f1 + sumDistinctTriples f2 + sumDistinctTriples f3 := by
      intro f1 f2 f3; unfold sumDistinctTriples
      simp_rw [ite_add_zero, Finset.sum_add_distrib]
    change sumDistinctTriples (fun i j k => (arrH A i j k - arrh A i j k) * arrh A i j k) = 0
    simp_rw [hdecomp]
    rw [hsum_add, horth, horth_ik, horth_jk]; ring
  -- Now errH = (1/3) (∑_* H^2 - ∑_* H * h)
  have herr_expand : errH A =
      (1 / 3 : ℝ) * (sumDistinctTriples fun i j k => (arrH A i j k) ^ 2) -
      (1 / 3 : ℝ) * (sumDistinctTriples fun i j k => arrH A i j k * arrh A i j k) := by
    have hdiff : ∀ i j k : Fin n, (arrH A i j k - arrh A i j k) ^ 2 =
        (arrH A i j k) ^ 2 - arrH A i j k * arrh A i j k -
        (arrH A i j k - arrh A i j k) * arrh A i j k := by intro i j k; ring
    unfold errH
    have hsp : sumDistinctTriples (fun i j k => (arrH A i j k - arrh A i j k) ^ 2) =
        sumDistinctTriples (fun i j k => (arrH A i j k) ^ 2) -
        sumDistinctTriples (fun i j k => arrH A i j k * arrh A i j k) -
        sumDistinctTriples (fun i j k => (arrH A i j k - arrh A i j k) * arrh A i j k) := by
      unfold sumDistinctTriples
      have hite : ∀ i j k : Fin n,
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (arrH A i j k - arrh A i j k) ^ 2 else 0) =
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (arrH A i j k) ^ 2 else 0) -
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then arrH A i j k * arrh A i j k else 0) -
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (arrH A i j k - arrh A i j k) * arrh A i j k else 0) := by
        intro i j k; split_ifs <;> [exact hdiff i j k; ring]
      simp_rw [hite, Finset.sum_sub_distrib]
    rw [hsp, hHh_eq_hh]; ring
  -- Evaluate ∑_* H^2 = 3 (R - F + 2 T)
  -- Since H_{ijk} = 0 whenever i = j or i = k or j = k? Wait: when i = j, H_{iik} = A_{ik}^2 != 0!
  -- Better: expand H^2 = (a_ij a_ik)^2 + (a_ij a_jk)^2 + (a_ik a_jk)^2 + 2 a_ij^2 a_ik a_jk + 2 a_ik^2 a_ij a_jk + 2 a_jk^2 a_ij a_ik
  -- By symmetry of (i, j, k), ∑_* H^2 = 3 ∑_* (a_ij^2 a_ik^2 + 2 a_ij^2 a_ik a_jk)
  have hsum_Hsq : sumDistinctTriples (fun i j k => (arrH A i j k) ^ 2) =
      3 * (invR A - invF A + 2 * invT A) := by
    have hperm1 : sumDistinctTriples (fun i j k => (A i j * A j k) ^ 2) =
        sumDistinctTriples (fun i j k => (A i j * A i k) ^ 2) := by
      unfold sumDistinctTriples; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      have hc : (j ≠ i ∧ j ≠ k ∧ i ≠ k) ↔ (i ≠ j ∧ i ≠ k ∧ j ≠ k) :=
        ⟨fun ⟨a, b, c⟩ => ⟨a.symm, c, b⟩, fun ⟨a, b, c⟩ => ⟨a.symm, c, b⟩⟩
      by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
      · rw [if_pos (hc.mpr h), if_pos h]; dsimp only; rw [hsym j i]
      · rw [if_neg (mt hc.mp h), if_neg h]
    have hperm2 : sumDistinctTriples (fun i j k => (A i k * A j k) ^ 2) =
        sumDistinctTriples (fun i j k => (A i j * A i k) ^ 2) := by
      unfold sumDistinctTriples
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (A i k * A j k) ^ 2 else 0)
          = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
              (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (A i k * A j k) ^ 2 else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (A i k * A j k) ^ 2 else 0) := Finset.sum_comm
        _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              (if k ≠ i ∧ k ≠ j ∧ i ≠ j then (A k i * A k j) ^ 2 else 0) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => ?_
            have hc : (i ≠ j ∧ i ≠ k ∧ j ≠ k) ↔ (k ≠ i ∧ k ≠ j ∧ i ≠ j) :=
              ⟨fun ⟨a, b, c⟩ => ⟨b.symm, c.symm, a⟩, fun ⟨a, b, c⟩ => ⟨c, a.symm, b.symm⟩⟩
            by_cases h : k ≠ i ∧ k ≠ j ∧ i ≠ j
            · rw [if_pos (hc.mpr h), if_pos h, hsym i k, hsym j k]
            · rw [if_neg (mt hc.mp h), if_neg h]
    have hcross1 : sumDistinctTriples (fun i j k => (A i k) ^ 2 * A i j * A j k) =
        sumDistinctTriples (fun i j k => (A i j) ^ 2 * A i k * A j k) := by
      unfold sumDistinctTriples
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have hc : (i ≠ k ∧ i ≠ j ∧ k ≠ j) ↔ (i ≠ j ∧ i ≠ k ∧ j ≠ k) :=
        ⟨fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩, fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩⟩
      by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
      · rw [if_pos (hc.mpr h), if_pos h]; dsimp only; rw [hsym k j]
      · rw [if_neg (mt hc.mp h), if_neg h]
    have hcross2 : sumDistinctTriples (fun i j k => (A j k) ^ 2 * A i j * A i k) =
        sumDistinctTriples (fun i j k => (A i j) ^ 2 * A i k * A j k) := by
      unfold sumDistinctTriples
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (A j k) ^ 2 * A i j * A i k else 0)
          = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
              (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (A j k) ^ 2 * A i j * A i k else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (A j k) ^ 2 * A i j * A i k else 0) := Finset.sum_comm
        _ = ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
              (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (A j k) ^ 2 * A i j * A i k else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
              (if k ≠ j ∧ k ≠ i ∧ j ≠ i then (A k j) ^ 2 * A k i * A j i else 0) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun i _ => ?_
            have hc : (i ≠ j ∧ i ≠ k ∧ j ≠ k) ↔ (k ≠ j ∧ k ≠ i ∧ j ≠ i) :=
              ⟨fun ⟨a, b, c⟩ => ⟨c.symm, b.symm, a.symm⟩, fun ⟨a, b, c⟩ => ⟨c.symm, b.symm, a.symm⟩⟩
            by_cases h : k ≠ j ∧ k ≠ i ∧ j ≠ i
            · rw [if_pos (hc.mpr h), if_pos h, hsym j k, hsym i k, hsym i j]; ring
            · rw [if_neg (mt hc.mp h), if_neg h]
    have hdiag_term : sumDistinctTriples (fun i j k => (A i j * A i k) ^ 2) = invR A - invF A := by
      unfold sumDistinctTriples invR invF
      have h1 : ∀ i j k : Fin n,
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (A i j * A i k) ^ 2 else 0) =
          (A i j) ^ 2 * (A i k) ^ 2 - (if j = k then (A i j) ^ 4 else 0) := by
        intro i j k
        by_cases hjk : j = k
        · subst hjk; simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]; ring
        · by_cases hij : i = j
          · subst hij; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, hdiag,
              zero_pow (by norm_num : 2 ≠ 0), zero_mul, hjk, sub_zero]
          · by_cases hik : i = k
            · subst hik; simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte,
                hdiag, zero_pow (by norm_num : 2 ≠ 0), mul_zero, hjk, sub_zero]
            · simp only [hij, hik, hjk, ne_eq, not_false_eq_true, and_self, ↓reduceIte, sub_zero]
              ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, ← rowSq_eq_sum_sq hsym, sq]
    have hcross_term : sumDistinctTriples (fun i j k => (A i j) ^ 2 * A i k * A j k) = invT A := by
      unfold sumDistinctTriples invT matB
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
      · rw [if_pos h]; dsimp only; rw [hsym j k]; ring
      · rw [if_neg h]
        have hzero : A i j = 0 ∨ A i k = 0 ∨ A k j = 0 := by
          by_cases hij : i = j
          · left; subst hij; exact hdiag i
          · by_cases hik : i = k
            · right; left; subst hik; exact hdiag i
            · right; right
              have hjk : j = k := by
                by_contra hne; exact h ⟨hij, hik, hne⟩
              subst hjk; exact hdiag j
        rcases hzero with h0 | h0 | h0 <;> simp [h0]
    have hexp : ∀ i j k : Fin n, (arrH A i j k) ^ 2 =
        (A i j * A i k) ^ 2 + (A i j * A j k) ^ 2 + (A i k * A j k) ^ 2 +
        2 * ((A i j) ^ 2 * A i k * A j k) + 2 * ((A i k) ^ 2 * A i j * A j k) +
        2 * ((A j k) ^ 2 * A i j * A i k) := by intro i j k; unfold arrH; ring
    have hsum_lin : sumDistinctTriples (fun i j k => (arrH A i j k) ^ 2) =
        sumDistinctTriples (fun i j k => (A i j * A i k) ^ 2) +
        sumDistinctTriples (fun i j k => (A i j * A j k) ^ 2) +
        sumDistinctTriples (fun i j k => (A i k * A j k) ^ 2) +
        2 * sumDistinctTriples (fun i j k => (A i j) ^ 2 * A i k * A j k) +
        2 * sumDistinctTriples (fun i j k => (A i k) ^ 2 * A i j * A j k) +
        2 * sumDistinctTriples (fun i j k => (A j k) ^ 2 * A i j * A i k) := by
      unfold sumDistinctTriples
      have hite : ∀ i j k : Fin n,
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (arrH A i j k) ^ 2 else 0) =
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (A i j * A i k) ^ 2 else 0) +
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (A i j * A j k) ^ 2 else 0) +
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (A i k * A j k) ^ 2 else 0) +
          2 * (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (A i j) ^ 2 * A i k * A j k else 0) +
          2 * (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (A i k) ^ 2 * A i j * A j k else 0) +
          2 * (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (A j k) ^ 2 * A i j * A i k else 0) := by
        intro i j k; split_ifs <;> [exact hexp i j k; ring]
      simp_rw [hite, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_lin, hperm1, hperm2, hcross1, hcross2, hdiag_term, hcross_term]; ring
  -- Evaluate ∑_* H * h = 3 * (∑_{i ≠ j} D_{ij}^2 / (n-4) - 9 R / ((n-4)(n-3)) + 3 s^2 / ((n-4)(n-3)(n-2)))
  have hsum_Dsq : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then (arrD A i j) ^ 2 else 0) =
      invU A - invR A - 4 * invT A + 4 * invF A := by
    have h1 : ∀ i j : Fin n, (if i ≠ j then (arrD A i j) ^ 2 else 0) =
        (matB A i j) ^ 2 - (if i = j then (rowSq A i) ^ 2 else 0) -
        4 * (A i j) ^ 2 * matB A i j + 4 * (A i j) ^ 4 := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [rowSq, hdiag]
      · simp [hij, arrD]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      if_pos (Finset.mem_univ _)]
    have hT : ∑ i : Fin n, ∑ j : Fin n, 4 * (A i j) ^ 2 * matB A i j = 4 * invT A := by
      unfold invT; simp_rw [mul_assoc, ← Finset.mul_sum]
    have hF : ∑ i : Fin n, ∑ j : Fin n, 4 * (A i j) ^ 4 = 4 * invF A := by
      unfold invF; simp_rw [← Finset.mul_sum]
    rw [hT, hF]; rfl
  have hsum_rD : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then rowSq A i * arrD A i j else 0) =
      -3 * invR A := by
    have h1 : ∀ i j : Fin n, (if i ≠ j then rowSq A i * arrD A i j else 0) =
        rowSq A i * (if i ≠ j then arrD A i j else 0) := by intro i j; split_ifs <;> ring
    simp_rw [h1, ← Finset.mul_sum, sum_offDiag_arrD hsym hdiag hrow]
    unfold invR; simp_rw [show ∀ i, rowSq A i * (-3 * rowSq A i) = -3 * (rowSq A i) ^ 2 from fun _ => by ring]
    rw [← Finset.mul_sum]
  have hsum_D : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then arrD A i j else 0) = -3 * invS A := by
    simp_rw [sum_offDiag_arrD hsym hdiag hrow, ← Finset.mul_sum]; rfl
  have hsum_Hh_pair : ∀ (g : Fin n → Fin n → ℝ),
      sumDistinctTriples (fun i j k => arrH A i j k * g i j) =
      ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then arrD A i j * g i j else 0 := by
    intro g; unfold sumDistinctTriples
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_pos hij]
      have ht : ∀ k : Fin n, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then arrH A i j k * g i j else 0) =
          (if i ≠ k ∧ j ≠ k then arrH A i j k else 0) * g i j := by
        intro k; by_cases hk : i ≠ k ∧ j ≠ k
        · have h1 : i ≠ j ∧ i ≠ k ∧ j ≠ k := ⟨hij, hk.1, hk.2⟩
          rw [if_pos h1, if_pos hk]
        · have hnot : ¬ (i ≠ j ∧ i ≠ k ∧ j ≠ k) := fun ⟨_, a, b⟩ => hk ⟨a, b⟩
          rw [if_neg hnot, if_neg hk, zero_mul]
      dsimp only
      simp_rw [ht, ← Finset.sum_mul, sum_k_arrH hsym hdiag hrow hij]
  have hsum_Hh : sumDistinctTriples (fun i j k => arrH A i j k * arrh A i j k) =
      3 * ((invU A - invR A - 4 * invT A + 4 * invF A) / ((n : ℝ) - 4) -
        9 * invR A / (((n : ℝ) - 4) * ((n : ℝ) - 3)) +
        3 * (invS A) ^ 2 / (((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2))) := by
    have hsw_ik : ∀ (g : Fin n → Fin n → ℝ),
        sumDistinctTriples (fun i j k => arrH A i j k * g i k) =
        sumDistinctTriples (fun i j k => arrH A i j k * g i j) := by
      intro g; unfold sumDistinctTriples
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have hc : (i ≠ k ∧ i ≠ j ∧ k ≠ j) ↔ (i ≠ j ∧ i ≠ k ∧ j ≠ k) :=
        ⟨fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩, fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩⟩
      by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
      · rw [if_pos (hc.mpr h), if_pos h]; dsimp only; rw [hH_sym23]
      · rw [if_neg (mt hc.mp h), if_neg h]
    have hsw_jk : ∀ (g : Fin n → Fin n → ℝ),
        sumDistinctTriples (fun i j k => arrH A i j k * g j k) =
        sumDistinctTriples (fun i j k => arrH A i j k * g i j) := by
      intro g
      rw [← hsw_ik g]; unfold sumDistinctTriples
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      have hc : (j ≠ i ∧ j ≠ k ∧ i ≠ k) ↔ (i ≠ j ∧ i ≠ k ∧ j ≠ k) :=
        ⟨fun ⟨a, b, c⟩ => ⟨a.symm, c, b⟩, fun ⟨a, b, c⟩ => ⟨a.symm, c, b⟩⟩
      by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
      · rw [if_pos (hc.mpr h), if_pos h]; dsimp only; rw [hH_sym12]
      · rw [if_neg (mt hc.mp h), if_neg h]
    have hdec : ∀ i j k : Fin n, arrH A i j k * arrh A i j k =
        (arrH A i j k * arrD A i j + arrH A i j k * arrD A i k + arrH A i j k * arrD A j k) /
          ((n : ℝ) - 4) +
        3 * (arrH A i j k * rowSq A i + arrH A i j k * rowSq A j + arrH A i j k * rowSq A k) /
          (((n : ℝ) - 4) * ((n : ℝ) - 3)) -
        3 * invS A * arrH A i j k / (((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2)) := by
      intro i j k; unfold arrh; ring
    have hlin : sumDistinctTriples (fun i j k => arrH A i j k * arrh A i j k) =
        (sumDistinctTriples (fun i j k => arrH A i j k * arrD A i j) +
         sumDistinctTriples (fun i j k => arrH A i j k * arrD A i k) +
         sumDistinctTriples (fun i j k => arrH A i j k * arrD A j k)) / ((n : ℝ) - 4) +
        3 * (sumDistinctTriples (fun i j k => arrH A i j k * rowSq A i) +
             sumDistinctTriples (fun i j k => arrH A i j k * rowSq A j) +
             sumDistinctTriples (fun i j k => arrH A i j k * rowSq A k)) /
          (((n : ℝ) - 4) * ((n : ℝ) - 3)) -
        3 * invS A * sumDistinctTriples (fun i j k => arrH A i j k * (1 : ℝ)) /
          (((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2)) := by
      unfold sumDistinctTriples
      have hite : ∀ i j k : Fin n,
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then arrH A i j k * arrh A i j k else 0) =
          ((if i ≠ j ∧ i ≠ k ∧ j ≠ k then arrH A i j k * arrD A i j else 0) +
           (if i ≠ j ∧ i ≠ k ∧ j ≠ k then arrH A i j k * arrD A i k else 0) +
           (if i ≠ j ∧ i ≠ k ∧ j ≠ k then arrH A i j k * arrD A j k else 0)) / ((n : ℝ) - 4) +
          3 * ((if i ≠ j ∧ i ≠ k ∧ j ≠ k then arrH A i j k * rowSq A i else 0) +
               (if i ≠ j ∧ i ≠ k ∧ j ≠ k then arrH A i j k * rowSq A j else 0) +
               (if i ≠ j ∧ i ≠ k ∧ j ≠ k then arrH A i j k * rowSq A k else 0)) /
            (((n : ℝ) - 4) * ((n : ℝ) - 3)) -
          3 * invS A * (if i ≠ j ∧ i ≠ k ∧ j ≠ k then arrH A i j k * 1 else 0) /
            (((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2)) := by
        intro i j k; split_ifs <;> [simpa [mul_one] using hdec i j k; ring]
      simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
        ← Finset.mul_sum, Finset.sum_add_distrib]
    have hDr_j : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then arrD A i j * rowSq A j else 0) =
        -3 * invR A := by
      rw [Finset.sum_comm]
      have hrew : ∀ j i : Fin n, (if i ≠ j then arrD A i j * rowSq A j else 0) =
          (if j ≠ i then rowSq A j * arrD A j i else 0) := by
        intro j i; by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h, hD_sym i j, mul_comm]
      simp_rw [hrew]; exact hsum_rD
    rw [hlin, hsw_ik (arrD A), hsw_jk (arrD A),
      hsw_ik (fun _ k => rowSq A k),
      hsum_Hh_pair (arrD A), hsum_Hh_pair (fun i _ => rowSq A i),
      hsum_Hh_pair (fun _ j => rowSq A j), hsum_Hh_pair (fun _ _ => (1 : ℝ))]
    have hDsq' : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then arrD A i j * arrD A i j else 0) =
        invU A - invR A - 4 * invT A + 4 * invF A := by
      simpa only [sq] using hsum_Dsq
    have hrD' : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then arrD A i j * rowSq A i else 0) =
        -3 * invR A := by
      simpa only [mul_comm] using hsum_rD
    have hD1' : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then arrD A i j * 1 else 0) = -3 * invS A := by
      simpa only [mul_one] using hsum_D
    rw [hDsq', hrD', hDr_j, hD1']
    field_simp; ring
  rw [herr_expand, hsum_Hsq, hsum_Hh]
  field_simp; ring

/-- For `i ≠ k`, `∑_{j ≠ i, k} W_{ijk} = G_{ik}`. -/
private theorem sum_j_arrW {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0)
    (hrow : ∀ i, ∑ j : Fin n, A i j = 0) {i k : Fin n} (hik : i ≠ k) :
    ∑ j : Fin n, (if i ≠ j ∧ j ≠ k then arrW A i j k else 0) = arrG A i k := by
  have h1 : ∀ j : Fin n, (if i ≠ j ∧ j ≠ k then arrW A i j k else 0) =
      arrW A i j k - (if j = i then arrW A i j k else 0) - (if j = k then arrW A i j k else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [hik, hik.symm]
    · by_cases hjk : j = k
      · subst hjk; simp [hik, hik.symm]
      · simp [hji, hjk, Ne.symm hji]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  have hWi : arrW A i i k = 0 := by unfold arrW; rw [hdiag, zero_mul]
  have hWk : arrW A i k k = (A i k) ^ 2 := by unfold arrW; rw [hdiag]; ring
  have hsumW : ∑ j : Fin n, arrW A i j k = -matB A i k := by
    unfold arrW matB
    have ht : ∀ j : Fin n, A i j * (A i k - A j k) = A i k * A i j - A i j * A j k := by
      intro j; ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hrow i, mul_zero, zero_sub]
  rw [hsumW, hWi, hWk]; unfold arrG; ring

/-- For `i ≠ k`, `∑_{j ≠ i, k} w_{ijk} = G_{ik}`. -/
private theorem sum_j_arrw {n : ℕ} (hn : 8 ≤ n) {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0)
    (hrow : ∀ i, ∑ j : Fin n, A i j = 0) {i k : Fin n} (hik : i ≠ k) :
    ∑ j : Fin n, (if i ≠ j ∧ j ≠ k then arrw A i j k else 0) = arrG A i k := by
  have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hcard : ∑ j : Fin n, (if i ≠ j ∧ j ≠ k then (1 : ℝ) else 0) = (n : ℝ) - 2 := by
    have heq : ∀ j : Fin n, (i ≠ j ∧ j ≠ k) ↔ (i ≠ j ∧ k ≠ j) := fun j =>
      ⟨fun ⟨a, b⟩ => ⟨a, b.symm⟩, fun ⟨a, b⟩ => ⟨a, b.symm⟩⟩
    simp_rw [heq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact card_ne_two hik
  have hGsym : ∀ a b, arrG A a b = arrG A b a := fun a b => by
    unfold arrG; rw [matB_symm hsym, hsym a b]
  have hsumG : ∑ j : Fin n, (if i ≠ j ∧ j ≠ k then arrG A j k else 0) = -arrG A i k := by
    have h0 := sum_offDiag_arrG hsym hdiag hrow k
    have hsp : ∀ j : Fin n, (if k ≠ j then arrG A k j else 0) =
        (if i ≠ j ∧ j ≠ k then arrG A j k else 0) + (if j = i then arrG A k j else 0) := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [hik, hik.symm]
      · by_cases hkj : k = j
        · subst hkj; simp [hik, hik.symm]
        · simp [hji, hkj, Ne.symm hji, Ne.symm hkj, hGsym k j]
    simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at h0
    rw [hGsym k i] at h0; linarith
  have ht : ∀ j : Fin n, (if i ≠ j ∧ j ≠ k then arrw A i j k else 0) =
      (arrG A i k / ((n : ℝ) - 1)) * (if i ≠ j ∧ j ≠ k then (1 : ℝ) else 0) -
      (1 / ((n : ℝ) - 1)) * (if i ≠ j ∧ j ≠ k then arrG A j k else 0) := by
    intro j; unfold arrw; split_ifs <;> ring
  simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hcard, hsumG]; field_simp; ring

/-- Key `E_W` formula (Eq. 4). -/
theorem errW_eq {n : ℕ} (hn : 8 ≤ n) {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0)
    (hrow : ∀ i, ∑ j : Fin n, A i j = 0) :
    errW A = invR A - invF A - invT A -
      (invU A - invR A + 2 * invT A + invF A) / ((n : ℝ) - 1) := by
  have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hW_anti : ∀ i j k, arrW A j i k = -arrW A i j k := fun i j k => by
    unfold arrW; rw [hsym j i]; ring
  have hw_anti : ∀ i j k, arrw A j i k = -arrw A i j k := fun i j k => by
    unfold arrw; ring
  have horth_ik : ∀ (g : Fin n → Fin n → ℝ),
      sumDistinctTriples (fun i j k => (arrW A i j k - arrw A i j k) * g i k) = 0 := by
    intro g; unfold sumDistinctTriples
    have hsw : ∀ i : Fin n,
        ∑ j : Fin n, ∑ k : Fin n,
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (arrW A i j k - arrw A i j k) * g i k else 0) =
        ∑ k : Fin n, ∑ j : Fin n,
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (arrW A i j k - arrw A i j k) * g i k else 0) :=
      fun _ => Finset.sum_comm
    simp_rw [hsw]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : i = k
    · subst hik; simp
    · have ht : ∀ j : Fin n,
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (arrW A i j k - arrw A i j k) * g i k else 0) =
          ((if i ≠ j ∧ j ≠ k then arrW A i j k else 0) -
           (if i ≠ j ∧ j ≠ k then arrw A i j k else 0)) * g i k := by
        intro j; by_cases hj : i ≠ j ∧ j ≠ k <;> simp [hik, hj]
      simp_rw [ht, ← Finset.sum_mul, Finset.sum_sub_distrib]
      rw [sum_j_arrW hsym hdiag hrow hik, sum_j_arrw hn hsym hdiag hrow hik, sub_self, zero_mul]
  have horth_jk : ∀ (g : Fin n → Fin n → ℝ),
      sumDistinctTriples (fun i j k => (arrW A i j k - arrw A i j k) * g j k) = 0 := by
    intro g
    have hsw : sumDistinctTriples (fun i j k => (arrW A i j k - arrw A i j k) * g j k) =
        -sumDistinctTriples (fun i j k => (arrW A i j k - arrw A i j k) * g i k) := by
      unfold sumDistinctTriples
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : (j ≠ i ∧ j ≠ k ∧ i ≠ k) ↔ (i ≠ j ∧ i ≠ k ∧ j ≠ k) :=
        ⟨fun ⟨a, b, c⟩ => ⟨a.symm, c, b⟩, fun ⟨a, b, c⟩ => ⟨a.symm, c, b⟩⟩
      by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
      · rw [if_pos (hc.mpr h), if_pos h]; dsimp only; rw [hW_anti, hw_anti]; ring
      · rw [if_neg (mt hc.mp h), if_neg h, neg_zero]
    rw [hsw, horth_ik, neg_zero]
  have hWw_orth : sumDistinctTriples (fun i j k => (arrW A i j k - arrw A i j k) * arrw A i j k) = 0 := by
    have hdec : ∀ i j k : Fin n, (arrW A i j k - arrw A i j k) * arrw A i j k =
        (arrW A i j k - arrw A i j k) * (arrG A i k / ((n : ℝ) - 1)) -
        (arrW A i j k - arrw A i j k) * (arrG A j k / ((n : ℝ) - 1)) := by
      intro i j k; unfold arrw; ring
    have hsp : sumDistinctTriples (fun i j k => (arrW A i j k - arrw A i j k) * arrw A i j k) =
        sumDistinctTriples (fun i j k => (arrW A i j k - arrw A i j k) * (arrG A i k / ((n : ℝ) - 1))) -
        sumDistinctTriples (fun i j k => (arrW A i j k - arrw A i j k) * (arrG A j k / ((n : ℝ) - 1))) := by
      unfold sumDistinctTriples
      have hite : ∀ i j k : Fin n,
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (arrW A i j k - arrw A i j k) * arrw A i j k else 0) =
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (arrW A i j k - arrw A i j k) * (arrG A i k / ((n : ℝ) - 1)) else 0) -
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (arrW A i j k - arrw A i j k) * (arrG A j k / ((n : ℝ) - 1)) else 0) := by
        intro i j k; split_ifs <;> [exact hdec i j k; ring]
      simp_rw [hite, Finset.sum_sub_distrib]
    rw [hsp, horth_ik, horth_jk, sub_self]
  have herr_expand : errW A =
      (1 / 2 : ℝ) * sumDistinctTriples (fun i j k => (arrW A i j k) ^ 2) -
      (1 / 2 : ℝ) * sumDistinctTriples (fun i j k => arrW A i j k * arrw A i j k) := by
    unfold errW
    have hsp : sumDistinctTriples (fun i j k => (arrW A i j k - arrw A i j k) ^ 2) =
        sumDistinctTriples (fun i j k => (arrW A i j k) ^ 2) -
        sumDistinctTriples (fun i j k => arrW A i j k * arrw A i j k) -
        sumDistinctTriples (fun i j k => (arrW A i j k - arrw A i j k) * arrw A i j k) := by
      unfold sumDistinctTriples
      have hite : ∀ i j k : Fin n,
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (arrW A i j k - arrw A i j k) ^ 2 else 0) =
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (arrW A i j k) ^ 2 else 0) -
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then arrW A i j k * arrw A i j k else 0) -
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (arrW A i j k - arrw A i j k) * arrw A i j k else 0) := by
        intro i j k; split_ifs <;> ring
      simp_rw [hite, Finset.sum_sub_distrib]
    rw [hsp, hWw_orth]; ring
  -- Evaluate ∑_* W^2 = 2 (R - F - T)
  have hsum_Wsq : sumDistinctTriples (fun i j k => (arrW A i j k) ^ 2) =
      2 * (invR A - invF A - invT A) := by
    have hperm : sumDistinctTriples (fun i j k => (A i j * A j k) ^ 2) =
        sumDistinctTriples (fun i j k => (A i j * A i k) ^ 2) := by
      unfold sumDistinctTriples; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      have hc : (j ≠ i ∧ j ≠ k ∧ i ≠ k) ↔ (i ≠ j ∧ i ≠ k ∧ j ≠ k) :=
        ⟨fun ⟨a, b, c⟩ => ⟨a.symm, c, b⟩, fun ⟨a, b, c⟩ => ⟨a.symm, c, b⟩⟩
      by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
      · rw [if_pos (hc.mpr h), if_pos h]; dsimp only; rw [hsym j i]
      · rw [if_neg (mt hc.mp h), if_neg h]
    have hdiag_term : sumDistinctTriples (fun i j k => (A i j * A i k) ^ 2) = invR A - invF A := by
      unfold sumDistinctTriples invR invF
      have h1' : ∀ i j k : Fin n,
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (A i j * A i k) ^ 2 else 0) =
          (A i j) ^ 2 * (A i k) ^ 2 - (if j = k then (A i j) ^ 4 else 0) := by
        intro i j k
        by_cases hjk : j = k
        · subst hjk; simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]; ring
        · by_cases hij : i = j
          · subst hij; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, hdiag,
              zero_pow (by norm_num : 2 ≠ 0), zero_mul, hjk, sub_zero]
          · by_cases hik : i = k
            · subst hik; simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte,
                hdiag, zero_pow (by norm_num : 2 ≠ 0), mul_zero, hjk, sub_zero]
            · simp only [hij, hik, hjk, ne_eq, not_false_eq_true, and_self, ↓reduceIte, sub_zero]
              ring
      simp_rw [h1', Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, ← rowSq_eq_sum_sq hsym, sq]
    have hcross_term : sumDistinctTriples (fun i j k => (A i j) ^ 2 * A i k * A j k) = invT A := by
      unfold sumDistinctTriples invT matB
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
      · rw [if_pos h]; dsimp only; rw [hsym j k]; ring
      · rw [if_neg h]
        have hzero : A i j = 0 ∨ A i k = 0 ∨ A k j = 0 := by
          by_cases hij : i = j
          · left; subst hij; exact hdiag i
          · by_cases hik : i = k
            · right; left; subst hik; exact hdiag i
            · right; right
              have hjk : j = k := by by_contra hne; exact h ⟨hij, hik, hne⟩
              subst hjk; exact hdiag j
        rcases hzero with h0 | h0 | h0 <;> simp [h0]
    have hlin : sumDistinctTriples (fun i j k => (arrW A i j k) ^ 2) =
        sumDistinctTriples (fun i j k => (A i j * A i k) ^ 2) +
        sumDistinctTriples (fun i j k => (A i j * A j k) ^ 2) -
        2 * sumDistinctTriples (fun i j k => (A i j) ^ 2 * A i k * A j k) := by
      unfold sumDistinctTriples
      have hite : ∀ i j k : Fin n,
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (arrW A i j k) ^ 2 else 0) =
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (A i j * A i k) ^ 2 else 0) +
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (A i j * A j k) ^ 2 else 0) -
          2 * (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (A i j) ^ 2 * A i k * A j k else 0) := by
        intro i j k; unfold arrW; split_ifs <;> ring
      simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hlin, hperm, hdiag_term, hcross_term]; ring
  -- Evaluate ∑_* W * w = 2 ∑_{i ≠ k} G_{ik}^2 / (n - 1)
  have hsum_Gsq : ∑ i : Fin n, ∑ k : Fin n, (if i ≠ k then (arrG A i k) ^ 2 else 0) =
      invU A - invR A + 2 * invT A + invF A := by
    have h1' : ∀ i k : Fin n, (if i ≠ k then (arrG A i k) ^ 2 else 0) =
        (matB A i k) ^ 2 - (if i = k then (rowSq A i) ^ 2 else 0) +
        2 * (A i k) ^ 2 * matB A i k + (A i k) ^ 4 := by
      intro i k
      by_cases hik : i = k
      · subst hik; simp [rowSq, hdiag]
      · simp [hik, arrG]; ring
    simp_rw [h1', Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      if_pos (Finset.mem_univ _)]
    have hT : ∑ i : Fin n, ∑ k : Fin n, 2 * (A i k) ^ 2 * matB A i k = 2 * invT A := by
      unfold invT; simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hT]; rfl
  have hsum_Ww : sumDistinctTriples (fun i j k => arrW A i j k * arrw A i j k) =
      2 * (invU A - invR A + 2 * invT A + invF A) / ((n : ℝ) - 1) := by
    have hsw : sumDistinctTriples (fun i j k => arrW A i j k * arrG A j k) =
        -sumDistinctTriples (fun i j k => arrW A i j k * arrG A i k) := by
      unfold sumDistinctTriples
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : (j ≠ i ∧ j ≠ k ∧ i ≠ k) ↔ (i ≠ j ∧ i ≠ k ∧ j ≠ k) :=
        ⟨fun ⟨a, b, c⟩ => ⟨a.symm, c, b⟩, fun ⟨a, b, c⟩ => ⟨a.symm, c, b⟩⟩
      by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
      · rw [if_pos (hc.mpr h), if_pos h]; dsimp only; rw [hW_anti]; ring
      · rw [if_neg (mt hc.mp h), if_neg h, neg_zero]
    have hWG : sumDistinctTriples (fun i j k => arrW A i j k * arrG A i k) =
        ∑ i : Fin n, ∑ k : Fin n, if i ≠ k then (arrG A i k) ^ 2 else 0 := by
      unfold sumDistinctTriples
      have hcomm : ∀ i : Fin n,
          ∑ j : Fin n, ∑ k : Fin n,
            (if i ≠ j ∧ i ≠ k ∧ j ≠ k then arrW A i j k * arrG A i k else 0) =
          ∑ k : Fin n, ∑ j : Fin n,
            (if i ≠ j ∧ i ≠ k ∧ j ≠ k then arrW A i j k * arrG A i k else 0) :=
        fun _ => Finset.sum_comm
      simp_rw [hcomm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      by_cases hik : i = k
      · subst hik; simp
      · rw [if_pos hik]
        have ht : ∀ j : Fin n,
            (if i ≠ j ∧ i ≠ k ∧ j ≠ k then arrW A i j k * arrG A i k else 0) =
            (if i ≠ j ∧ j ≠ k then arrW A i j k else 0) * arrG A i k := by
          intro j; by_cases hj : i ≠ j ∧ j ≠ k
          · have h1 : i ≠ j ∧ i ≠ k ∧ j ≠ k := ⟨hj.1, hik, hj.2⟩
            rw [if_pos h1, if_pos hj]
          · have hnot : ¬ (i ≠ j ∧ i ≠ k ∧ j ≠ k) := fun ⟨a, _, c⟩ => hj ⟨a, c⟩
            rw [if_neg hnot, if_neg hj, zero_mul]
        simp_rw [ht, ← Finset.sum_mul, sum_j_arrW hsym hdiag hrow hik, sq]
    have hlin : sumDistinctTriples (fun i j k => arrW A i j k * arrw A i j k) =
        (sumDistinctTriples (fun i j k => arrW A i j k * arrG A i k) -
         sumDistinctTriples (fun i j k => arrW A i j k * arrG A j k)) / ((n : ℝ) - 1) := by
      unfold sumDistinctTriples
      have hite : ∀ i j k : Fin n,
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then arrW A i j k * arrw A i j k else 0) =
          ((if i ≠ j ∧ i ≠ k ∧ j ≠ k then arrW A i j k * arrG A i k else 0) -
           (if i ≠ j ∧ i ≠ k ∧ j ≠ k then arrW A i j k * arrG A j k else 0)) / ((n : ℝ) - 1) := by
        intro i j k; unfold arrw; split_ifs <;> ring
      simp_rw [hite, ← Finset.sum_div, Finset.sum_sub_distrib]
    rw [hlin, hsw, hWG, hsum_Gsq]; ring
  rw [herr_expand, hsum_Wsq, hsum_Ww]; ring

end BalancedSliceKurtosis
