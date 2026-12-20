/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BalancedSliceKurtosis.Defs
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

/-! ### Section 1: Removing the Row Sums and Matrix Invariants -/

/-- Symmetrized zero-diagonal matrix from upper-triangular coefficients `a i j` (`i < j`). -/
def symmOffDiag (m : ℕ) (a : Fin (2 * m) → Fin (2 * m) → ℝ) (i j : Fin (2 * m)) : ℝ :=
  if i < j then a i j else if j < i then a j i else 0

/-- Row sums of `symmOffDiag m a`. -/
def origRowSum (m : ℕ) (a : Fin (2 * m) → Fin (2 * m) → ℝ) (i : Fin (2 * m)) : ℝ :=
  ∑ j : Fin (2 * m), symmOffDiag m a i j

/-- Scalar `L = (∑ i, l_i) / (2(n - 1))`. -/
noncomputable def shiftL (m : ℕ) (a : Fin (2 * m) → Fin (2 * m) → ℝ) : ℝ :=
  (∑ i : Fin (2 * m), origRowSum m a i) / (2 * (2 * (m : ℝ) - 1))

/-- Row-centering shift `u_i = -(l_i - L) / (n - 2)`. -/
noncomputable def shiftU (m : ℕ) (a : Fin (2 * m) → Fin (2 * m) → ℝ) (i : Fin (2 * m)) : ℝ :=
  -(origRowSum m a i - shiftL m a) / (2 * (m : ℝ) - 2)

/-- Zero-diagonal symmetric zero-row-sum matrix representing `centeredQuadForm m a` on the slice. -/
noncomputable def centeredMatrix (m : ℕ) (a : Fin (2 * m) → Fin (2 * m) → ℝ)
    (i j : Fin (2 * m)) : ℝ :=
  if i = j then 0 else symmOffDiag m a i j + shiftU m a i + shiftU m a j

theorem symmOffDiag_symm (m : ℕ) (a : Fin (2 * m) → Fin (2 * m) → ℝ) (i j : Fin (2 * m)) :
    symmOffDiag m a i j = symmOffDiag m a j i := by
  unfold symmOffDiag
  by_cases h1 : i < j
  · have h2 : ¬ j < i := not_lt_of_gt h1
    simp [h1, h2]
  · by_cases h2 : j < i
    · simp [h1, h2]
    · simp [h1, h2]

theorem symmOffDiag_diag (m : ℕ) (a : Fin (2 * m) → Fin (2 * m) → ℝ) (i : Fin (2 * m)) :
    symmOffDiag m a i i = 0 := by
  unfold symmOffDiag; simp

theorem centeredMatrix_symm (m : ℕ) (a : Fin (2 * m) → Fin (2 * m) → ℝ) (i j : Fin (2 * m)) :
    centeredMatrix m a i j = centeredMatrix m a j i := by
  unfold centeredMatrix
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp only [h, h', ↓reduceIte]
    rw [symmOffDiag_symm]; ring

theorem centeredMatrix_diag (m : ℕ) (a : Fin (2 * m) → Fin (2 * m) → ℝ) (i : Fin (2 * m)) :
    centeredMatrix m a i i = 0 := by
  unfold centeredMatrix; simp

theorem sum_shiftU {m : ℕ} (hm : 4 ≤ m) (a : Fin (2 * m) → Fin (2 * m) → ℝ) :
    ∑ i : Fin (2 * m), shiftU m a i = -shiftL m a := by
  unfold shiftU shiftL
  have h4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn1 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : 2 * (m : ℝ) - 2 ≠ 0 := by linarith
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  rw [← Finset.sum_div]
  have hnum : ∑ i : Fin (2 * m), -(origRowSum m a i -
      (∑ k : Fin (2 * m), origRowSum m a k) / (2 * (2 * (m : ℝ) - 1))) =
      -((∑ k : Fin (2 * m), origRowSum m a k) -
        (2 * (m : ℝ)) * ((∑ k : Fin (2 * m), origRowSum m a k) / (2 * (2 * (m : ℝ) - 1)))) := by
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hnum]
  field_simp
  ring

theorem centeredMatrix_rowSum {m : ℕ} (hm : 4 ≤ m) (a : Fin (2 * m) → Fin (2 * m) → ℝ)
    (i : Fin (2 * m)) :
    ∑ j : Fin (2 * m), centeredMatrix m a i j = 0 := by
  have h4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn2 : 2 * (m : ℝ) - 2 ≠ 0 := by linarith
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have hsplit : ∑ j : Fin (2 * m), centeredMatrix m a i j =
      (∑ j : Fin (2 * m), (symmOffDiag m a i j + shiftU m a i + shiftU m a j)) -
        (symmOffDiag m a i i + shiftU m a i + shiftU m a i) := by
    have h1 : ∀ j : Fin (2 * m), centeredMatrix m a i j =
        (symmOffDiag m a i j + shiftU m a i + shiftU m a j) -
        (if i = j then symmOffDiag m a i j + shiftU m a i + shiftU m a j else 0) := by
      intro j; unfold centeredMatrix; split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
  rw [hsplit, symmOffDiag_diag, zero_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change origRowSum m a i + ↑(2 * m) * shiftU m a i + ∑ j : Fin (2 * m), shiftU m a j -
    (shiftU m a i + shiftU m a i) = 0
  rw [sum_shiftU hm a]
  have hcast : (↑(2 * m) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  rw [hcast]
  unfold shiftU
  field_simp
  ring

/-- Helper: splitting a symmetric zero-diagonal double sum into twice the upper triangle. -/
theorem sum_symm_eq_two_mul_upper {n : ℕ} (F : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, F i j = F j i) (hdiag : ∀ i, F i i = 0) :
    ∑ i : Fin n, ∑ j : Fin n, F i j =
      2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), F i j := by
  have hpart : ∀ i : Fin n, ∑ j : Fin n, F i j =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), F i j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), F i j) := by
    intro i
    have h1 : ∑ j : Fin n, F i j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), F i j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ i < j), F i j) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => i < j) (F i)).symm
    rw [h1]; congr 1
    have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ i < j), F i j =
        (∑ j ∈ (Finset.univ.filter (fun j : Fin n => ¬ i < j)).filter (fun j => j < i), F i j) +
        (∑ j ∈ (Finset.univ.filter (fun j : Fin n => ¬ i < j)).filter (fun j => ¬ j < i), F i j) :=
      (Finset.sum_filter_add_sum_filter_not _ (fun j => j < i) (F i)).symm
    rw [h2]
    have hf1 : (Finset.univ.filter (fun j : Fin n => ¬ i < j)).filter (fun j => j < i) =
        Finset.univ.filter (fun j : Fin n => j < i) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨not_lt_of_gt h, h⟩⟩
    have hf2 : ∑ j ∈ (Finset.univ.filter (fun j : Fin n => ¬ i < j)).filter (fun j => ¬ j < i),
        F i j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have heq : i = j := le_antisymm (le_of_not_gt hj.2) (le_of_not_gt hj.1)
      subst heq; exact hdiag i
    rw [hf1, hf2, add_zero]
  simp_rw [hpart]
  rw [Finset.sum_add_distrib]
  have hswap : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), F i j =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), F i j := by
    calc ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), F i j
        = ∑ i : Fin n, ∑ j : Fin n, if j < i then F i j else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_filter]
      _ = ∑ j : Fin n, ∑ i : Fin n, if j < i then F i j else 0 := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin n, if j < i then F j i else 0 := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [hsym i j]
      _ = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), F i j := by
          refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_filter]
  rw [hswap]; ring

/-- On the balanced slice, the off-diagonal sum of `x_i x_j + 1/(2m-1)` over `j ≠ i` vanishes. -/
theorem sum_slice_kernel_offDiag {m : ℕ} (hm : 4 ≤ m) {x : Fin (2 * m) → ℝ}
    (hx : x ∈ balancedSlice m) (i : Fin (2 * m)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) => j ≠ i),
      (x i * x j + 1 / (2 * (m : ℝ) - 1)) = 0 := by
  have h4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn1 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
  have hsum0 : ∑ j : Fin (2 * m), x j = 0 := (mem_balancedSlice.mp hx).2
  have hsq : x i ^ 2 = 1 := sq_eq_one_of_mem_balancedSlice hx i
  have hsplit : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) => j ≠ i), x j = -x i := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 * m) => j ≠ i) x
    have hf : Finset.univ.filter (fun j : Fin (2 * m) => ¬ j ≠ i) = {i} := by
      ext j; simp
    rw [hf, Finset.sum_singleton, hsum0] at h
    linarith
  have hcard : (Finset.univ.filter (fun j : Fin (2 * m) => j ≠ i)).card = 2 * m - 1 := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun j : Fin (2 * m) => j ≠ i)
    have hf : (Finset.univ.filter (fun j : Fin (2 * m) => ¬ j ≠ i)).card = 1 := by
      have hset : Finset.univ.filter (fun j : Fin (2 * m) => ¬ j ≠ i) = {i} := by ext j; simp
      rw [hset, Finset.card_singleton]
    rw [hf, Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsplit, Finset.sum_const, hcard, nsmul_eq_mul]
  have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
  rw [hcast]
  have hxx : x i * -x i = -(x i ^ 2) := by ring
  rw [hxx, hsq]
  field_simp
  ring

theorem centeredQuadForm_eq_half_quad {m : ℕ} (hm : 4 ≤ m)
    (a : Fin (2 * m) → Fin (2 * m) → ℝ) {x : Fin (2 * m) → ℝ} (hx : x ∈ balancedSlice m) :
    centeredQuadForm m a x =
      (1 / 2 : ℝ) * ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        centeredMatrix m a i j * x i * x j := by
  let K : Fin (2 * m) → Fin (2 * m) → ℝ := fun i j => x i * x j + 1 / (2 * (m : ℝ) - 1)
  have hKsym : ∀ i j, K i j = K j i := fun i j => by dsimp only [K]; ring
  -- Rewrite centeredQuadForm as (1/2) ∑ i j, symmOffDiag m a i j * K i j
  have hQ1 : 2 * centeredQuadForm m a x =
      ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), symmOffDiag m a i j * K i j := by
    have h := sum_symm_eq_two_mul_upper (fun i j => symmOffDiag m a i j * K i j)
      (fun i j => by rw [symmOffDiag_symm, hKsym])
      (fun i => by rw [symmOffDiag_diag, zero_mul])
    rw [h]
    congr 1
    unfold centeredQuadForm
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    unfold symmOffDiag; simp [hij, K]
  -- Off-diagonal shifts shiftU i + shiftU j contribute 0 on the slice
  have hshift0 : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
      (if i = j then 0 else shiftU m a i + shiftU m a j) * K i j = 0 := by
    have hsplit : ∀ i j : Fin (2 * m),
        (if i = j then 0 else shiftU m a i + shiftU m a j) * K i j =
        (if j ≠ i then shiftU m a i * K i j else 0) +
        (if i ≠ j then shiftU m a j * K i j else 0) := by
      intro i j
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := Ne.symm h
        simp [h, h']; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        (if j ≠ i then shiftU m a i * K i j else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_filter, ← Finset.mul_sum, sum_slice_kernel_offDiag hm hx i, mul_zero]
    have h2 : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        (if i ≠ j then shiftU m a j * K i j else 0) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hsym : ∀ i : Fin (2 * m),
          (if i ≠ j then shiftU m a j * K i j else 0) =
          (if i ≠ j then shiftU m a j * K j i else 0) := fun i => by rw [hKsym]
      simp_rw [hsym]
      rw [← Finset.sum_filter, ← Finset.mul_sum, sum_slice_kernel_offDiag hm hx j, mul_zero]
    rw [h1, h2, add_zero]
  -- Total sum of centeredMatrix vanishes, dropping the 1/(2m-1) constant
  have hA_total : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), centeredMatrix m a i j = 0 := by
    refine Finset.sum_eq_zero fun i _ => centeredMatrix_rowSum hm a i
  have hQ2 : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), centeredMatrix m a i j * K i j =
      ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), centeredMatrix m a i j * x i * x j := by
    have hterm : ∀ i j : Fin (2 * m),
        centeredMatrix m a i j * K i j =
        centeredMatrix m a i j * x i * x j +
        centeredMatrix m a i j * (1 / (2 * (m : ℝ) - 1)) := fun i j => by dsimp only [K]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hconst : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        centeredMatrix m a i j * (1 / (2 * (m : ℝ) - 1)) = 0 := by
      simp_rw [← Finset.sum_mul]
      rw [hA_total, zero_mul]
    rw [hconst, add_zero]
  have hcombine : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), centeredMatrix m a i j * K i j =
      (∑ i : Fin (2 * m), ∑ j : Fin (2 * m), symmOffDiag m a i j * K i j) +
      (∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        (if i = j then 0 else shiftU m a i + shiftU m a j) * K i j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold centeredMatrix
    by_cases h : i = j
    · subst h; rw [symmOffDiag_diag]; simp
    · simp [h]; ring
  rw [hshift0, add_zero] at hcombine
  linarith

/-! ### Matrix Invariants `B, r_i, s, R, U, F, T` -/

/-- Matrix square `B = A^2`. -/
def matB {n : ℕ} (A : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ k : Fin n, A i k * A k j

/-- Diagonal entry `r_i = B_{ii} = ∑_j A_{ij}^2` (for symmetric `A`). -/
def rowSq {n : ℕ} (A : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  matB A i i

/-- `s = ∑_i r_i = tr(A^2)`. -/
def invS {n : ℕ} (A : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, rowSq A i

/-- `R = ∑_i r_i^2`. -/
def invR {n : ℕ} (A : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (rowSq A i) ^ 2

/-- `U = ∑_{i,j} B_{ij}^2 = tr(A^4)`. -/
def invU {n : ℕ} (A : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (matB A i j) ^ 2

/-- `F = ∑_{i,j} A_{ij}^4`. -/
def invF {n : ℕ} (A : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 4

/-- `T = ∑_{i,j} A_{ij}^2 B_{ij}`. -/
def invT {n : ℕ} (A : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 * matB A i j

theorem matB_symm {n : ℕ} {A : Fin n → Fin n → ℝ} (hsym : ∀ i j, A i j = A j i)
    (i j : Fin n) : matB A i j = matB A j i := by
  unfold matB
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hsym i k, hsym k j, mul_comm]

theorem rowSq_eq_sum_sq {n : ℕ} {A : Fin n → Fin n → ℝ} (hsym : ∀ i j, A i j = A j i)
    (i : Fin n) : rowSq A i = ∑ j : Fin n, (A i j) ^ 2 := by
  unfold rowSq matB
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsym j i, sq]

theorem matB_rowSum {n : ℕ} {A : Fin n → Fin n → ℝ} (hrow : ∀ i, ∑ j : Fin n, A i j = 0)
    (i : Fin n) : ∑ j : Fin n, matB A i j = 0 := by
  unfold matB
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.mul_sum, hrow k, mul_zero]

theorem invS_nonneg {n : ℕ} {A : Fin n → Fin n → ℝ} (hsym : ∀ i j, A i j = A j i) :
    0 ≤ invS A := by
  unfold invS
  refine Finset.sum_nonneg fun i _ => ?_
  rw [rowSq_eq_sum_sq hsym]
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

end BalancedSliceKurtosis
