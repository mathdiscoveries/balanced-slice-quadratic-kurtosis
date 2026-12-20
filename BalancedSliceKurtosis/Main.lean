/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BalancedSliceKurtosis.Defs
public import BalancedSliceKurtosis.RowCentering
public import BalancedSliceKurtosis.SliceMoments
public import BalancedSliceKurtosis.SpectralError
public import BalancedSliceKurtosis.TripleErrors
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace BalancedSliceKurtosis

/-! ### Section 4: Positive Combination Weights and Master Fourth-Moment Identity (Eq. 6) -/

/-- Weight `α(n) > 0` on `E_H` for `n ≥ 8`. -/
noncomputable def weightAlpha (n : ℝ) : ℝ :=
  let u := n - 8
  2 * (u ^ 3 + 31 * u ^ 2 + 270 * u + 708) / (3 * n * (n - 6) * (n - 1))

/-- Weight `β(n) > 0` on `E_W` for `n ≥ 8`. -/
noncomputable def weightBeta (n : ℝ) : ℝ :=
  let u := n - 8
  4 * (u ^ 3 + 10 * u ^ 2 + 24 * u + 24) / (3 * n * (n - 6) * (n - 4))

/-- Weight `γ(n) > 0` on `E_Z` for `n ≥ 8`. -/
noncomputable def weightGamma (n : ℝ) : ℝ :=
  let u := n - 8
  (3 * u ^ 3 + 40 * u ^ 2 + 148 * u + 120) / (n * (n - 6) * (n - 4))

/-- Weight `δ(n) > 0` on `J` for `n ≥ 8`. -/
noncomputable def weightDelta (n : ℝ) : ℝ :=
  let u := n - 8
  2 * (2 * u ^ 5 + 55 * u ^ 4 + 587 * u ^ 3 + 2966 * u ^ 2 + 6740 * u + 4776) /
    (n * (n - 6) * (n - 4) * (n - 3) * (n - 1))

/-- Constant `C_n` in Eq. (6). -/
noncomputable def constC (n : ℝ) : ℝ :=
  let N := n - 1
  (3 / 4 : ℝ) -
    3 * weightAlpha n / ((n - 4) * (n - 3) * (n - 2)) +
    weightGamma n * ((N ^ 2 - 3 * N + 3) / (N * (N - 1))) -
    weightDelta n / n

theorem weightAlpha_pos {n : ℝ} (hn : 8 ≤ n) : 0 < weightAlpha n := by
  unfold weightAlpha
  have hu : 0 ≤ n - 8 := by linarith
  have h1 : 0 < n := by linarith
  have h2 : 0 < n - 6 := by linarith
  have h3 : 0 < n - 1 := by linarith
  positivity

theorem weightBeta_pos {n : ℝ} (hn : 8 ≤ n) : 0 < weightBeta n := by
  unfold weightBeta
  have hu : 0 ≤ n - 8 := by linarith
  have h1 : 0 < n := by linarith
  have h2 : 0 < n - 6 := by linarith
  have h3 : 0 < n - 4 := by linarith
  positivity

theorem weightGamma_pos {n : ℝ} (hn : 8 ≤ n) : 0 < weightGamma n := by
  unfold weightGamma
  have hu : 0 ≤ n - 8 := by linarith
  have h1 : 0 < n := by linarith
  have h2 : 0 < n - 6 := by linarith
  have h3 : 0 < n - 4 := by linarith
  positivity

theorem weightDelta_pos {n : ℝ} (hn : 8 ≤ n) : 0 < weightDelta n := by
  unfold weightDelta
  have hu : 0 ≤ n - 8 := by linarith
  have h1 : 0 < n := by linarith
  have h2 : 0 < n - 6 := by linarith
  have h3 : 0 < n - 4 := by linarith
  have h4 : 0 < n - 3 := by linarith
  have h5 : 0 < n - 1 := by linarith
  positivity

/-- Master fourth-moment identity (Eq. 6):
`E[((1/2) xᵀ A x)^4] / V_4 + α E_H + β E_W + γ E_Z + δ J = C_n * s^2`. -/
theorem master_fourth_moment_identity {m : ℕ} (hm : 4 ≤ m)
    {A : Fin (2 * m) → Fin (2 * m) → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0)
    (hrow : ∀ i, ∑ j : Fin (2 * m), A i j = 0) :
    let n : ℝ := 2 * (m : ℝ)
    sliceExpect m (fun x => ((1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j) ^ 4) / sliceV m 4 +
      weightAlpha n * errH A + weightBeta n * errW A +
      weightGamma n * errZ A + weightDelta n * errJ A =
    constC n * (invS A) ^ 2 := by
  intro n
  have hn8_nat : 8 ≤ 2 * m := by omega
  have hn_cast : ((2 * m : ℕ) : ℝ) = n := by dsimp only [n]; push_cast; ring
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn8 : 8 ≤ n := by dsimp only [n]; linarith
  have h1 : n ≠ 0 := by linarith
  have h2 : n - 1 ≠ 0 := by linarith
  have h3 : n - 2 ≠ 0 := by linarith
  have h4 : n - 3 ≠ 0 := by linarith
  have h5 : n - 4 ≠ 0 := by linarith
  have h6 : n - 6 ≠ 0 := by linarith
  have h62 : (n - 6) + 2 ≠ 0 := by linarith
  have hN1 : (n - 1) - 1 ≠ 0 := by linarith
  have hq4 := sliceExpect_quad_pow_four_div hm hsym hdiag hrow
  have hEH := errH_eq hn8_nat hsym hdiag hrow
  have hEW := errW_eq hn8_nat hsym hdiag hrow
  have hEJ := errJ_eq (by omega : 0 < 2 * m) A
  dsimp only at hq4
  rw [hq4, hEH, hEW, hEJ]
  unfold errZ constC weightAlpha weightBeta weightGamma weightDelta
  rw [hn_cast, show (2 : ℝ) * (m : ℝ) = n from rfl]
  dsimp only
  field_simp
  ring

/-! ### Section 5: Attainment on `A_0(σ)` and Exact Identification of `4 V_4 C_n / V_2^2 = M_4 / M_2^2` -/

/-- Slice value of `extremalMatrix m σ`:
`(1/2) xᵀ A_0(σ) x = 2 * halfSliceQuad m (posSetOfSign m σ) x` for all `x ∈ balancedSlice m`. -/
theorem extremalMatrix_quad_eq {m : ℕ} (hm : 4 ≤ m) {σ x : Fin (2 * m) → ℝ}
    (hσ : σ ∈ balancedSlice m) (hx : x ∈ balancedSlice m) :
    (1 / 2 : ℝ) * ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), extremalMatrix m σ i j * x i * x j =
      2 * halfSliceQuad m (posSetOfSign m σ) x := by
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn0 : 2 * (m : ℝ) ≠ 0 := by linarith
  have hn1 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
  have hx_sum : ∑ i : Fin (2 * m), x i = 0 := (mem_balancedSlice.mp hx).2
  have hx_sq : ∑ i : Fin (2 * m), x i * x i = 2 * (m : ℝ) := by
    have ht : ∀ i : Fin (2 * m), x i * x i = 1 := fun i => by
      rw [← sq]; exact sq_eq_one_of_mem_balancedSlice hx i
    simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  -- ∑ i, σ i * x i = 2 * ∑ i ∈ posSetOfSign m σ, x i
  have hdot : ∑ i : Fin (2 * m), σ i * x i = 2 * ∑ i ∈ posSetOfSign m σ, x i := by
    let S := posSetOfSign m σ
    have hσ_eq : σ = signOfSubset m S := (signOfSubset_posSetOfSign hσ).symm
    have hsplit : ∑ i : Fin (2 * m), σ i * x i =
        (∑ i ∈ S, x i) - (∑ i ∈ Finset.univ \ S, x i) := by
      have hun : (Finset.univ : Finset (Fin (2 * m))) = S ∪ (Finset.univ \ S) := by
        ext i; simp
      conv_lhs => rw [hun, Finset.sum_union Finset.disjoint_sdiff]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [hσ_eq]; unfold signOfSubset; simp [hi]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [hσ_eq]; unfold signOfSubset; simp [(Finset.mem_sdiff.mp hi).2]
    have hcomp : (∑ i ∈ S, x i) + (∑ i ∈ Finset.univ \ S, x i) = 0 := by
      have hun : (Finset.univ : Finset (Fin (2 * m))) = S ∪ (Finset.univ \ S) := by
        ext i; simp
      rw [← Finset.sum_union Finset.disjoint_sdiff, ← hun, hx_sum]
    linarith
  -- Compute ∑ i j, extremalMatrix m σ i j * x i * x j
  have hsum_quad : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), extremalMatrix m σ i j * x i * x j =
      (∑ i : Fin (2 * m), σ i * x i) ^ 2 -
      (2 * (m : ℝ) / (2 * (m : ℝ) - 1)) * (2 * (m : ℝ)) := by
    have ht : ∀ i j : Fin (2 * m),
        extremalMatrix m σ i j * x i * x j =
        (σ i * x i) * (σ j * x j) -
        (2 * (m : ℝ) / (2 * (m : ℝ) - 1)) * (if i = j then x i * x j else 0) +
        (1 / (2 * (m : ℝ) - 1)) * (x i * x j) := by
      intro i j; unfold extremalMatrix
      by_cases h : i = j
      · subst h; simp only [↓reduceIte]; field_simp; ring
      · simp only [h, ↓reduceIte]; field_simp; ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), (σ i * x i) * (σ j * x j) =
        (∑ i : Fin (2 * m), σ i * x i) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    have h2 : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        (2 * (m : ℝ) / (2 * (m : ℝ) - 1)) * (if i = j then x i * x j else 0) =
        (2 * (m : ℝ) / (2 * (m : ℝ) - 1)) * (2 * (m : ℝ)) := by
      simp_rw [← Finset.mul_sum, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), hx_sq]
    have h3 : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        (1 / (2 * (m : ℝ) - 1)) * (x i * x j) = 0 := by
      simp_rw [← Finset.mul_sum, hx_sum, mul_zero, Finset.sum_const_zero, mul_zero]
    rw [h1, h2, h3, add_zero]
  rw [hsum_quad, hdot]
  unfold halfSliceQuad
  field_simp

/-- Exact closed-form invariants and vanishing of all four errors on `extremalMatrix m σ`. -/
theorem extremalMatrix_errors_zero {m : ℕ} (hm : 4 ≤ m) {σ : Fin (2 * m) → ℝ}
    (hσ : σ ∈ balancedSlice m) :
    errH (extremalMatrix m σ) = 0 ∧ errW (extremalMatrix m σ) = 0 ∧
    errZ (extremalMatrix m σ) = 0 ∧ errJ (extremalMatrix m σ) = 0 := by
  let n : ℝ := 2 * (m : ℝ)
  let A₀ := extremalMatrix m σ
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn8 : 8 ≤ n := by dsimp only [n]; linarith
  have hn0 : n ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  have hn2 : n - 2 ≠ 0 := by linarith
  have hn3 : n - 3 ≠ 0 := by linarith
  have hn4 : n - 4 ≠ 0 := by linarith
  have hN1 : (n - 1) - 1 ≠ 0 := by linarith
  have hσ_sum : ∑ i : Fin (2 * m), σ i = 0 := (mem_balancedSlice.mp hσ).2
  have hσ_sq : ∀ i : Fin (2 * m), σ i * σ i = 1 := fun i => by
    rw [← sq]; exact sq_eq_one_of_mem_balancedSlice hσ i
  have hσ_sum_sq : ∑ i : Fin (2 * m), σ i * σ i = n := by
    simp_rw [hσ_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    dsimp only [n]; push_cast; ring
  have hcard_n : (↑(2 * m) : ℝ) = n := by dsimp only [n]; push_cast; ring
  -- Closed form for matB A₀ i j = (n(n-3)/(n-1)) σ_i σ_j + (n^2/(n-1)^2) ((i=j) - 1/n)
  have hB : ∀ i j : Fin (2 * m),
      matB A₀ i j = (n * (n - 3) / (n - 1)) * (σ i * σ j) +
        (n ^ 2 / (n - 1) ^ 2) * ((if i = j then (1 : ℝ) else 0) - 1 / n) := by
    intro i j
    unfold matB A₀ extremalMatrix
    -- Expand product for each k
    have hterm : ∀ k : Fin (2 * m),
        (σ i * σ k - n / (n - 1) * ((if i = k then (1 : ℝ) else 0) - 1 / n)) *
        (σ k * σ j - n / (n - 1) * ((if k = j then (1 : ℝ) else 0) - 1 / n)) =
        σ i * σ j * (σ k * σ k) -
        (n / (n - 1)) * (if i = k then σ k * σ j else 0) +
        (1 / (n - 1)) * σ j * σ k -
        (n / (n - 1)) * (if k = j then σ i * σ k else 0) +
        (1 / (n - 1)) * σ i * σ k +
        (n ^ 2 / (n - 1) ^ 2) * (if i = k ∧ k = j then (1 : ℝ) else 0) -
        (n / (n - 1) ^ 2) * (if i = k then (1 : ℝ) else 0) -
        (n / (n - 1) ^ 2) * (if k = j then (1 : ℝ) else 0) +
        1 / (n - 1) ^ 2 := by
      intro k
      by_cases hik : i = k
      · subst hik
        by_cases hkj : i = j
        · subst hkj; simp only [↓reduceIte, and_self]; field_simp; ring
        · simp only [hkj, ↓reduceIte, and_false]; field_simp; ring
      · by_cases hkj : k = j
        · subst hkj; simp only [hik, ↓reduceIte, false_and]; field_simp; ring
        · simp only [hik, hkj, ↓reduceIte, false_and]; field_simp; ring
    change ∑ k : Fin (2 * m),
      (σ i * σ k - n / (n - 1) * ((if i = k then (1 : ℝ) else 0) - 1 / n)) *
      (σ k * σ j - n / (n - 1) * ((if k = j then (1 : ℝ) else 0) - 1 / n)) = _
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [← Finset.mul_sum, Finset.sum_ite_eq, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _), hσ_sum, hσ_sum_sq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard_n]
    have hboth : ∑ k : Fin (2 * m), (if i = k ∧ k = j then (1 : ℝ) else 0) =
        if i = j then (1 : ℝ) else 0 := by
      have h1 : ∀ k : Fin (2 * m), (if i = k ∧ k = j then (1 : ℝ) else 0) =
          if i = k then (if i = j then (1 : ℝ) else 0) else 0 := by
        intro k; by_cases hik : i = k
        · subst hik; simp
        · simp [hik]
      simp_rw [h1, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    rw [hboth]
    by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> (field_simp; ring)
  -- rowSq A₀ i = n * (n - 2) / (n - 1)
  have hrowSq : ∀ i : Fin (2 * m), rowSq A₀ i = n * (n - 2) / (n - 1) := by
    intro i; unfold rowSq; rw [hB i i, if_pos rfl, hσ_sq i]; field_simp; ring
  have hinvS : invS A₀ = n ^ 2 * (n - 2) / (n - 1) := by
    unfold invS; simp_rw [hrowSq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hcard_n]; ring
  have hinvR : invR A₀ = n ^ 3 * (n - 2) ^ 2 / (n - 1) ^ 2 := by
    unfold invR; simp_rw [hrowSq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hcard_n]; field_simp
  -- Helper sums over off-diagonal pairs
  have hsum_off_1 : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), (if i ≠ j then (1 : ℝ) else 0) =
      n * (n - 1) := by
    have h1 : ∀ i j : Fin (2 * m), (if i ≠ j then (1 : ℝ) else 0) =
        (1 : ℝ) - (if i = j then (1 : ℝ) else 0) := by
      intro i j; by_cases h : i = j <;> simp [h]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard_n]
    ring
  have hsum_off_σ : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), (if i ≠ j then σ i * σ j else 0) = -n := by
    have h1 : ∀ i j : Fin (2 * m), (if i ≠ j then σ i * σ j else 0) =
        σ i * σ j - (if i = j then σ i * σ j else 0) := by
      intro i j; by_cases h : i = j <;> simp [h]
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hσ_sum, mul_zero,
      Finset.sum_ite_eq, if_pos (Finset.mem_univ _), hσ_sum_sq, Finset.sum_const_zero]
    ring
  -- invU A₀
  have hinvU : invU A₀ = n ^ 4 * ((n - 2) ^ 4 + (n - 2)) / (n - 1) ^ 4 := by
    unfold invU
    let a1 : ℝ := n * (n - 3) / (n - 1)
    let b1 : ℝ := n ^ 2 / (n - 1) ^ 2
    have hterm : ∀ i j : Fin (2 * m), (matB A₀ i j) ^ 2 =
        (if i = j then (n * (n - 2) / (n - 1)) ^ 2 else 0) +
        (a1 ^ 2 + b1 ^ 2 / n ^ 2) * (if i ≠ j then (1 : ℝ) else 0) -
        (2 * a1 * b1 / n) * (if i ≠ j then σ i * σ j else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, ne_eq, not_true_eq_false]
        have := hrowSq i; unfold rowSq at this; rw [this]; ring
      · simp only [hij, ↓reduceIte, ne_eq, not_false_eq_true]
        rw [hB i j, if_neg hij]
        have hsq2 : (σ i * σ j) ^ 2 = 1 := by
          calc (σ i * σ j) ^ 2 = (σ i * σ i) * (σ j * σ j) := by ring
            _ = 1 * 1 := by rw [hσ_sq i, hσ_sq j]
            _ = 1 := one_mul 1
        have hexp : (a1 * (σ i * σ j) + b1 * (0 - 1 / n)) ^ 2 =
            a1 ^ 2 * (σ i * σ j) ^ 2 + b1 ^ 2 / n ^ 2 - 2 * a1 * b1 / n * (σ i * σ j) := by ring
        change (a1 * (σ i * σ j) + b1 * (0 - 1 / n)) ^ 2 = _
        rw [hexp, hsq2]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hcard_n, hsum_off_1, hsum_off_σ]
    dsimp only [a1, b1]
    field_simp; ring
  -- invF A₀
  have hinvF : invF A₀ =
      n * (n - 1) * (1 + 6 / (n - 1) ^ 2 + 1 / (n - 1) ^ 4) -
      n * (4 / (n - 1) + 4 / (n - 1) ^ 3) := by
    unfold invF
    let c0 : ℝ := 1 / (n - 1)
    have hterm : ∀ i j : Fin (2 * m), (A₀ i j) ^ 4 =
        (1 + 6 * c0 ^ 2 + c0 ^ 4) * (if i ≠ j then (1 : ℝ) else 0) +
        (4 * c0 + 4 * c0 ^ 3) * (if i ≠ j then σ i * σ j else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
        rw [show A₀ i i = 0 from extremalMatrix_diag hm hσ i]; norm_num
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]
        rw [show A₀ i j = σ i * σ j + c0 from extremalMatrix_offDiag hm σ hij]
        have hsq2 : (σ i * σ j) ^ 2 = 1 := by
          calc (σ i * σ j) ^ 2 = (σ i * σ i) * (σ j * σ j) := by ring
            _ = 1 * 1 := by rw [hσ_sq i, hσ_sq j]
            _ = 1 := one_mul 1
        calc (σ i * σ j + c0) ^ 4
            = ((σ i * σ j) ^ 2) ^ 2 + 6 * c0 ^ 2 * (σ i * σ j) ^ 2 + c0 ^ 4 +
              (4 * c0 * (σ i * σ j) ^ 2 + 4 * c0 ^ 3) * (σ i * σ j) := by ring
          _ = 1 + 6 * c0 ^ 2 + c0 ^ 4 + (4 * c0 + 4 * c0 ^ 3) * (σ i * σ j) := by
              rw [hsq2]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_off_1, hsum_off_σ]
    dsimp only [c0]; field_simp; ring
  -- invT A₀
  have hinvT : invT A₀ =
      let c0 := 1 / (n - 1)
      let a1 := n * (n - 3) / (n - 1)
      let b1 := n ^ 2 / (n - 1) ^ 2
      n * (n - 1) * (2 * c0 * a1 - (1 + c0 ^ 2) * b1 / n) -
      n * ((1 + c0 ^ 2) * a1 - 2 * c0 * b1 / n) := by
    unfold invT
    let c0 : ℝ := 1 / (n - 1)
    let a1 : ℝ := n * (n - 3) / (n - 1)
    let b1 : ℝ := n ^ 2 / (n - 1) ^ 2
    have hterm : ∀ i j : Fin (2 * m), (A₀ i j) ^ 2 * matB A₀ i j =
        (2 * c0 * a1 - (1 + c0 ^ 2) * b1 / n) * (if i ≠ j then (1 : ℝ) else 0) +
        ((1 + c0 ^ 2) * a1 - 2 * c0 * b1 / n) * (if i ≠ j then σ i * σ j else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
        rw [show A₀ i i = 0 from extremalMatrix_diag hm hσ i]; ring
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]
        rw [show A₀ i j = σ i * σ j + c0 from extremalMatrix_offDiag hm σ hij,
          hB i j, if_neg hij]
        have hsq2 : (σ i * σ j) ^ 2 = 1 := by
          calc (σ i * σ j) ^ 2 = (σ i * σ i) * (σ j * σ j) := by ring
            _ = 1 * 1 := by rw [hσ_sq i, hσ_sq j]
            _ = 1 := one_mul 1
        change (σ i * σ j + c0) ^ 2 * (a1 * (σ i * σ j) + b1 * (0 - 1 / n)) = _
        calc (σ i * σ j + c0) ^ 2 * (a1 * (σ i * σ j) + b1 * (0 - 1 / n))
            = (2 * c0 * a1 * (σ i * σ j) ^ 2 - (1 + c0 ^ 2) * b1 / n) +
              (((σ i * σ j) ^ 2 + c0 ^ 2) * a1 - 2 * c0 * b1 / n) * (σ i * σ j) +
              (1 - (σ i * σ j) ^ 2) * (b1 / n) := by ring
          _ = (2 * c0 * a1 - (1 + c0 ^ 2) * b1 / n) +
              ((1 + c0 ^ 2) * a1 - 2 * c0 * b1 / n) * (σ i * σ j) := by
              rw [hsq2]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_off_1, hsum_off_σ]
    ring
  have hsym := extremalMatrix_symm m σ
  have hdiag := extremalMatrix_diag hm hσ
  have hrow := extremalMatrix_rowSum hm hσ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [errH_eq (by omega : 8 ≤ 2 * m) hsym hdiag hrow, hcard_n,
      hinvS, hinvR, hinvU, hinvF, hinvT]
    dsimp only; field_simp; ring
  · rw [errW_eq (by omega : 8 ≤ 2 * m) hsym hdiag hrow, hcard_n,
      hinvR, hinvU, hinvF, hinvT]
    dsimp only; field_simp; ring
  · unfold errZ
    rw [hcard_n, hinvS, hinvU]
    dsimp only; field_simp; ring
  · rw [errJ_eq (by omega : 0 < 2 * m) A₀, hcard_n, hinvS, hinvR]
    field_simp; ring

/-- Exact identification of the bound constant `4 V_4 C_n / V_2^2 = M_4 / M_2^2`. -/
theorem bound_const_eq_extremal_kurtosis {m : ℕ} (hm : 4 ≤ m) :
    4 * sliceV m 4 * constC (2 * (m : ℝ)) / (sliceV m 2) ^ 2 =
      extremalMoment m 4 / (extremalMoment m 2) ^ 2 := by
  -- Pick a concrete balanced subset S = {i : Fin (2m) | i.val < m}
  let S : Finset (Fin (2 * m)) := Finset.univ.filter (fun i : Fin (2 * m) => i.val < m)
  have hS_card : S.card = m := by
    have hbij : S.card = (Finset.univ : Finset (Fin m)).card := by
      symm
      refine Finset.card_bij (fun k _ => (⟨k.1, by omega⟩ : Fin (2 * m))) ?_ ?_ ?_
      · intro k _; simp [S, k.2]
      · intro k1 _ k2 _ h; exact Fin.ext (Fin.mk.inj h)
      · intro i hi
        have hlt : i.val < m := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  let σ : Fin (2 * m) → ℝ := signOfSubset m S
  have hσ : σ ∈ balancedSlice m := (signOfSubset_mem_balancedSlice_iff m S).mpr hS_card
  have hpos_S : posSetOfSign m σ = S := posSetOfSign_signOfSubset m S
  let A₀ := extremalMatrix m σ
  have hsym := extremalMatrix_symm m σ
  have hdiag := extremalMatrix_diag hm hσ
  have hrow := extremalMatrix_rowSum hm hσ
  have ⟨hEH, hEW, hEZ, hEJ⟩ := extremalMatrix_errors_zero hm hσ
  have hmaster := master_fourth_moment_identity hm hsym hdiag hrow
  dsimp only at hmaster
  rw [hEH, hEW, hEZ, hEJ, mul_zero, mul_zero, mul_zero, mul_zero,
    add_zero, add_zero, add_zero, add_zero] at hmaster
  have hsq := sliceExpect_quad_sq hm hsym hdiag hrow
  -- Connect moments of (1/2) xᵀ A₀ x to extremalMoment via extremalMatrix_quad_eq
  have hE2 : sliceExpect m (fun x => ((1 / 2 : ℝ) * ∑ i, ∑ j, A₀ i j * x i * x j) ^ 2) =
      4 * extremalMoment m 2 := by
    have hcongr : sliceExpect m (fun x => ((1 / 2 : ℝ) * ∑ i, ∑ j, A₀ i j * x i * x j) ^ 2) =
        sliceExpect m (fun x => 4 * (halfSliceQuad m S x) ^ 2) := by
      unfold sliceExpect; congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      dsimp only [A₀]; rw [extremalMatrix_quad_eq hm hσ hx, hpos_S]; ring
    rw [hcongr, ← sliceExpect_halfSliceQuad_pow hS_card 2]
    unfold sliceExpect; rw [← Finset.mul_sum, mul_div_assoc]
  have hE4 : sliceExpect m (fun x => ((1 / 2 : ℝ) * ∑ i, ∑ j, A₀ i j * x i * x j) ^ 4) =
      16 * extremalMoment m 4 := by
    have hcongr : sliceExpect m (fun x => ((1 / 2 : ℝ) * ∑ i, ∑ j, A₀ i j * x i * x j) ^ 4) =
        sliceExpect m (fun x => 16 * (halfSliceQuad m S x) ^ 4) := by
      unfold sliceExpect; congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      dsimp only [A₀]; rw [extremalMatrix_quad_eq hm hσ hx, hpos_S]; ring
    rw [hcongr, ← sliceExpect_halfSliceQuad_pow hS_card 4]
    unfold sliceExpect; rw [← Finset.mul_sum, mul_div_assoc]
  have hM2_pos : 0 < extremalMoment m 2 := extremalMoment_two_pos hm
  have hM2_ne : extremalMoment m 2 ≠ 0 := ne_of_gt hM2_pos
  have hV2_pos : 0 < sliceV m 2 := sliceV_pos (by omega : 2 ≤ m)
  have hV4_pos : 0 < sliceV m 4 := sliceV_pos (by omega : 4 ≤ m)
  have hV2_ne : sliceV m 2 ≠ 0 := ne_of_gt hV2_pos
  have hV4_ne : sliceV m 4 ≠ 0 := ne_of_gt hV4_pos
  have hs_ne : invS A₀ ≠ 0 := by
    intro hs0
    rw [hs0, mul_zero, zero_div] at hsq
    linarith
  have hE4_val : 16 * extremalMoment m 4 = sliceV m 4 * constC (2 * (m : ℝ)) * (invS A₀) ^ 2 := by
    rw [← hE4]
    have h1 := (div_eq_iff hV4_ne).mp hmaster
    linarith
  have hE2_val : 4 * extremalMoment m 2 = sliceV m 2 * invS A₀ / 2 := by
    rw [← hE2, hsq]
  -- Eliminate extremalMoment m 4 and extremalMoment m 2
  have hM4_eq : extremalMoment m 4 = sliceV m 4 * constC (2 * (m : ℝ)) * (invS A₀) ^ 2 / 16 := by
    linarith
  have hM2_eq : extremalMoment m 2 = sliceV m 2 * invS A₀ / 8 := by
    linarith
  rw [hM4_eq, hM2_eq]
  field_simp
  ring

/-! ### Main Compared Theorems -/

/-- Sharp kurtosis upper bound `E[Q(X)^4] / E[Q(X)^2]^2 ≤ M_4 / M_2^2` on the balanced sign slice. -/
theorem balanced_slice_quadratic_kurtosis_le {m : ℕ} (hm : 4 ≤ m)
    (a : Fin (2 * m) → Fin (2 * m) → ℝ)
    (hpos : 0 < sliceExpect m (fun x => (centeredQuadForm m a x) ^ 2)) :
    sliceExpect m (fun x => (centeredQuadForm m a x) ^ 4) /
        (sliceExpect m (fun x => (centeredQuadForm m a x) ^ 2)) ^ 2 ≤
      extremalMoment m 4 / (extremalMoment m 2) ^ 2 := by
  let A := centeredMatrix m a
  have hsym := centeredMatrix_symm m a
  have hdiag := centeredMatrix_diag m a
  have hrow := centeredMatrix_rowSum hm a
  have hE2_eq : sliceExpect m (fun x => (centeredQuadForm m a x) ^ 2) =
      sliceExpect m (fun x => ((1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j) ^ 2) := by
    unfold sliceExpect; congr 1
    refine Finset.sum_congr rfl fun x hx => by dsimp only [A]; rw [centeredQuadForm_eq_half_quad hm a hx]
  have hE4_eq : sliceExpect m (fun x => (centeredQuadForm m a x) ^ 4) =
      sliceExpect m (fun x => ((1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j) ^ 4) := by
    unfold sliceExpect; congr 1
    refine Finset.sum_congr rfl fun x hx => by dsimp only [A]; rw [centeredQuadForm_eq_half_quad hm a hx]
  have hV2_pos : 0 < sliceV m 2 := sliceV_pos (by omega : 2 ≤ m)
  have hV4_pos : 0 < sliceV m 4 := sliceV_pos (by omega : 4 ≤ m)
  have hsq : sliceExpect m (fun x => (centeredQuadForm m a x) ^ 2) = sliceV m 2 * invS A / 2 := by
    rw [hE2_eq, sliceExpect_quad_sq hm hsym hdiag hrow]
  have hs_pos : 0 < invS A := by
    rw [hsq] at hpos
    have : 0 < sliceV m 2 * invS A := by linarith
    exact pos_of_mul_pos_right this (le_of_lt hV2_pos)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn8 : 8 ≤ 2 * (m : ℝ) := by linarith
  have hmaster := master_fourth_moment_identity hm hsym hdiag hrow
  dsimp only at hmaster
  have hrem_nonneg : 0 ≤ weightAlpha (2 * (m : ℝ)) * errH A + weightBeta (2 * (m : ℝ)) * errW A +
      weightGamma (2 * (m : ℝ)) * errZ A + weightDelta (2 * (m : ℝ)) * errJ A := by
    have h1 := mul_nonneg (le_of_lt (weightAlpha_pos hn8)) (errH_nonneg A)
    have h2 := mul_nonneg (le_of_lt (weightBeta_pos hn8)) (errW_nonneg A)
    have h3 := mul_nonneg (le_of_lt (weightGamma_pos hn8)) (errZ_nonneg (by omega) hsym hdiag hrow)
    have h4 := mul_nonneg (le_of_lt (weightDelta_pos hn8)) (errJ_nonneg A)
    linarith
  have hE4_le : sliceExpect m (fun x => (centeredQuadForm m a x) ^ 4) / sliceV m 4 ≤
      constC (2 * (m : ℝ)) * (invS A) ^ 2 := by
    rw [hE4_eq]; linarith
  have hE4_le' : sliceExpect m (fun x => (centeredQuadForm m a x) ^ 4) ≤
      sliceV m 4 * constC (2 * (m : ℝ)) * (invS A) ^ 2 := by
    have := (div_le_iff₀ hV4_pos).mp hE4_le
    linarith
  rw [← bound_const_eq_extremal_kurtosis hm, hsq]
  have hden_pos : 0 < (sliceV m 2 * invS A / 2) ^ 2 := by positivity
  rw [div_le_iff₀ hden_pos]
  have hrhs : 4 * sliceV m 4 * constC (2 * (m : ℝ)) / (sliceV m 2) ^ 2 *
      (sliceV m 2 * invS A / 2) ^ 2 = sliceV m 4 * constC (2 * (m : ℝ)) * (invS A) ^ 2 := by
    have hV2_ne : sliceV m 2 ≠ 0 := ne_of_gt hV2_pos
    field_simp; ring
  rw [hrhs]
  exact hE4_le'

/-- Equality holds in the sharp kurtosis bound iff `Q` is a nonzero multiple of a centered
squared sum over a subset `S` of `m` coordinates at every point of `balancedSlice m`. -/
theorem balanced_slice_quadratic_kurtosis_eq_iff {m : ℕ} (hm : 4 ≤ m)
    (a : Fin (2 * m) → Fin (2 * m) → ℝ)
    (hpos : 0 < sliceExpect m (fun x => (centeredQuadForm m a x) ^ 2)) :
    sliceExpect m (fun x => (centeredQuadForm m a x) ^ 4) /
        (sliceExpect m (fun x => (centeredQuadForm m a x) ^ 2)) ^ 2 =
      extremalMoment m 4 / (extremalMoment m 2) ^ 2 ↔
      ∃ (S : Finset (Fin (2 * m))) (c : ℝ),
        S.card = m ∧ c ≠ 0 ∧
        ∀ x ∈ balancedSlice m,
          centeredQuadForm m a x = c * halfSliceQuad m S x := by
  constructor
  · intro heq
    let A := centeredMatrix m a
    have hsym := centeredMatrix_symm m a
    have hdiag := centeredMatrix_diag m a
    have hrow := centeredMatrix_rowSum hm a
    have hE2_eq : sliceExpect m (fun x => (centeredQuadForm m a x) ^ 2) =
        sliceExpect m (fun x => ((1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j) ^ 2) := by
      unfold sliceExpect; congr 1
      refine Finset.sum_congr rfl fun x hx => by dsimp only [A]; rw [centeredQuadForm_eq_half_quad hm a hx]
    have hE4_eq : sliceExpect m (fun x => (centeredQuadForm m a x) ^ 4) =
        sliceExpect m (fun x => ((1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j) ^ 4) := by
      unfold sliceExpect; congr 1
      refine Finset.sum_congr rfl fun x hx => by dsimp only [A]; rw [centeredQuadForm_eq_half_quad hm a hx]
    have hV2_pos : 0 < sliceV m 2 := sliceV_pos (by omega : 2 ≤ m)
    have hV4_pos : 0 < sliceV m 4 := sliceV_pos (by omega : 4 ≤ m)
    have hV2_ne : sliceV m 2 ≠ 0 := ne_of_gt hV2_pos
    have hV4_ne : sliceV m 4 ≠ 0 := ne_of_gt hV4_pos
    have hsq : sliceExpect m (fun x => (centeredQuadForm m a x) ^ 2) = sliceV m 2 * invS A / 2 := by
      rw [hE2_eq, sliceExpect_quad_sq hm hsym hdiag hrow]
    have hs_pos : 0 < invS A := by
      rw [hsq] at hpos
      have : 0 < sliceV m 2 * invS A := by linarith
      exact pos_of_mul_pos_right this (le_of_lt hV2_pos)
    rw [← bound_const_eq_extremal_kurtosis hm, hsq] at heq
    have hden_ne : (sliceV m 2 * invS A / 2) ^ 2 ≠ 0 := by positivity
    have hE4_exact : sliceExpect m (fun x => (centeredQuadForm m a x) ^ 4) / sliceV m 4 =
        constC (2 * (m : ℝ)) * (invS A) ^ 2 := by
      have hmul := (div_eq_iff hden_ne).mp heq
      rw [hmul]
      field_simp; ring
    have hmaster := master_fourth_moment_identity hm hsym hdiag hrow
    dsimp only at hmaster
    rw [← hE4_eq, hE4_exact] at hmaster
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hn8 : 8 ≤ 2 * (m : ℝ) := by linarith
    have h1 := mul_nonneg (le_of_lt (weightAlpha_pos hn8)) (errH_nonneg A)
    have h2 := mul_nonneg (le_of_lt (weightBeta_pos hn8)) (errW_nonneg A)
    have h3 := mul_nonneg (le_of_lt (weightGamma_pos hn8)) (errZ_nonneg (by omega) hsym hdiag hrow)
    have h4 := mul_nonneg (le_of_lt (weightDelta_pos hn8)) (errJ_nonneg A)
    have hγZ0 : weightGamma (2 * (m : ℝ)) * errZ A = 0 := by linarith
    have hZ0 : errZ A = 0 := (mul_eq_zero.mp hγZ0).resolve_left (ne_of_gt (weightGamma_pos hn8))
    obtain ⟨σ, c₀, hσ, hc₀, hA_eq⟩ := rigidity_of_errZ_zero hm hsym hdiag hrow hs_pos hZ0
    refine ⟨posSetOfSign m σ, 2 * c₀, posSetOfSign_card hσ, mul_ne_zero (by norm_num) hc₀, ?_⟩
    · intro x hx
      rw [centeredQuadForm_eq_half_quad hm a hx]
      have hscale : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), A i j * x i * x j =
          c₀ * ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), extremalMatrix m σ i j * x i * x j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [A]; rw [hA_eq i j]; ring
      rw [show (1 / 2 : ℝ) * ∑ i, ∑ j, centeredMatrix m a i j * x i * x j =
          c₀ * ((1 / 2 : ℝ) * ∑ i, ∑ j, extremalMatrix m σ i j * x i * x j) by
        change (1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j = _; rw [hscale]; ring]
      rw [extremalMatrix_quad_eq hm hσ hx]
      ring
  · rintro ⟨S, c, hS_card, hc_ne, hQ_eq⟩
    have hE2 : sliceExpect m (fun x => (centeredQuadForm m a x) ^ 2) =
        c ^ 2 * extremalMoment m 2 := by
      have h1 : sliceExpect m (fun x => (centeredQuadForm m a x) ^ 2) =
          sliceExpect m (fun x => c ^ 2 * (halfSliceQuad m S x) ^ 2) := by
        unfold sliceExpect; congr 1
        refine Finset.sum_congr rfl fun x hx => by dsimp only; rw [hQ_eq x hx]; ring
      rw [h1, ← sliceExpect_halfSliceQuad_pow hS_card 2]
      unfold sliceExpect; rw [← Finset.mul_sum, mul_div_assoc]
    have hE4 : sliceExpect m (fun x => (centeredQuadForm m a x) ^ 4) =
        c ^ 4 * extremalMoment m 4 := by
      have h1 : sliceExpect m (fun x => (centeredQuadForm m a x) ^ 4) =
          sliceExpect m (fun x => c ^ 4 * (halfSliceQuad m S x) ^ 4) := by
        unfold sliceExpect; congr 1
        refine Finset.sum_congr rfl fun x hx => by dsimp only; rw [hQ_eq x hx]; ring
      rw [h1, ← sliceExpect_halfSliceQuad_pow hS_card 4]
      unfold sliceExpect; rw [← Finset.mul_sum, mul_div_assoc]
    have hM2_ne : extremalMoment m 2 ≠ 0 := ne_of_gt (extremalMoment_two_pos hm)
    rw [hE2, hE4]
    field_simp

end BalancedSliceKurtosis
