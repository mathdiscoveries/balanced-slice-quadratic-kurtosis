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
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace BalancedSliceKurtosis

open scoped RealInnerProductSpace

/-! ### Section 3 (Part 4) & Section 5: Spectral Error `E_Z` and Rigidity -/

/-- Spectral error `E_Z(A) = ((N^2 - 3N + 3) / (N (N - 1))) s^2 - U` where `N = n - 1`. -/
noncomputable def errZ {n : ℕ} (A : Fin n → Fin n → ℝ) : ℝ :=
  let N : ℝ := (n : ℝ) - 1
  (N ^ 2 - 3 * N + 3) / (N * (N - 1)) * (invS A) ^ 2 - invU A

/-- Extremal zero-diagonal zero-row-sum matrix `A_0(σ) = σ σᵀ - (n/(n-1)) (I - 11ᵀ/n)`. -/
noncomputable def extremalMatrix (m : ℕ) (σ : Fin (2 * m) → ℝ) (i j : Fin (2 * m)) : ℝ :=
  let n : ℝ := 2 * (m : ℝ)
  σ i * σ j - (n / (n - 1)) * ((if i = j then (1 : ℝ) else 0) - 1 / n)

theorem extremalMatrix_symm (m : ℕ) (σ : Fin (2 * m) → ℝ) (i j : Fin (2 * m)) :
    extremalMatrix m σ i j = extremalMatrix m σ j i := by
  unfold extremalMatrix
  by_cases h : i = j
  · subst h; ring
  · simp [h, Ne.symm h]; ring

theorem extremalMatrix_diag {m : ℕ} (hm : 4 ≤ m) {σ : Fin (2 * m) → ℝ}
    (hσ : σ ∈ balancedSlice m) (i : Fin (2 * m)) :
    extremalMatrix m σ i i = 0 := by
  unfold extremalMatrix
  have h4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsq : σ i * σ i = 1 := by rw [← sq]; exact sq_eq_one_of_mem_balancedSlice hσ i
  have hn0 : 2 * (m : ℝ) ≠ 0 := by linarith
  have hn1 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
  simp only [↓reduceIte, hsq]
  field_simp; ring

theorem extremalMatrix_offDiag {m : ℕ} (hm : 4 ≤ m) (σ : Fin (2 * m) → ℝ)
    {i j : Fin (2 * m)} (hij : i ≠ j) :
    extremalMatrix m σ i j = σ i * σ j + 1 / (2 * (m : ℝ) - 1) := by
  unfold extremalMatrix
  have h4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn0 : 2 * (m : ℝ) ≠ 0 := by linarith
  have hn1 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
  simp only [hij, ↓reduceIte]
  field_simp; ring

theorem extremalMatrix_rowSum {m : ℕ} (hm : 4 ≤ m) {σ : Fin (2 * m) → ℝ}
    (hσ : σ ∈ balancedSlice m) (i : Fin (2 * m)) :
    ∑ j : Fin (2 * m), extremalMatrix m σ i j = 0 := by
  have h4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn0 : 2 * (m : ℝ) ≠ 0 := by linarith
  have hn1 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
  have hsumσ : ∑ j : Fin (2 * m), σ j = 0 := (mem_balancedSlice.mp hσ).2
  unfold extremalMatrix
  dsimp only
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsumσ, mul_zero]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hcast : (↑(2 * m) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  rw [hcast]
  field_simp; ring

/-! ### Pure Eigenvalue-Sum Inequality and Zero-Set Classification -/

/-- Additive spectral residual identity (Eq. 5) for any zero-sum real `N`-tuple `λ` (`N ≥ 7`). -/
theorem eigenvalue_pair_residual {N : ℕ} (hN : 7 ≤ N) (lam : Fin N → ℝ)
    (hsum : ∑ i : Fin N, lam i = 0) :
    let s : ℝ := ∑ i : Fin N, (lam i) ^ 2
    let U : ℝ := ∑ i : Fin N, (lam i) ^ 4
    let e : Fin N → ℝ := fun i => (-(lam i) ^ 2 + s / (2 * ((N : ℝ) - 1))) / ((N : ℝ) - 2)
    (((N : ℝ) - 2) / (N : ℝ)) *
      (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then (lam i * lam j - e i - e j) ^ 2 else 0) =
      (((N : ℝ) ^ 2 - 3 * (N : ℝ) + 3) / ((N : ℝ) * ((N : ℝ) - 1))) * s ^ 2 - U := by
  intro s U e
  have hN7 : (7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN2 : (N : ℝ) - 2 ≠ 0 := by linarith
  have hsum_e : ∑ i : Fin N, e i = -s / (2 * ((N : ℝ) - 1)) := by
    have ht : ∀ i : Fin N, e i = -(lam i) ^ 2 / ((N : ℝ) - 2) +
        s / (2 * ((N : ℝ) - 1) * ((N : ℝ) - 2)) := fun i => by
      dsimp only [e]; field_simp
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [s]
    field_simp; ring
  -- Off-diagonal marginal of y_{ij} = lam i * lam j is -lam i^2
  have hrow_y : ∀ i : Fin N, ∑ j : Fin N, (if i ≠ j then lam i * lam j else 0) = -(lam i) ^ 2 := by
    intro i
    have hsp : ∀ j : Fin N, (if i ≠ j then lam i * lam j else 0) =
        lam i * lam j - (if i = j then lam i * lam j else 0) := by
      intro j; by_cases h : i = j <;> simp [h]
    simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      if_pos (Finset.mem_univ _), hsum, mul_zero, zero_sub, sq]
  -- Off-diagonal marginal of e_i + e_j is -lam i^2
  have hrow_e : ∀ i : Fin N, ∑ j : Fin N, (if i ≠ j then e i + e j else 0) = -(lam i) ^ 2 := by
    intro i
    have hsp : ∀ j : Fin N, (if i ≠ j then e i + e j else 0) =
        e i + e j - (if i = j then e i + e j else 0) := by
      intro j; by_cases h : i = j <;> simp [h]
    simp_rw [hsp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq,
      if_pos (Finset.mem_univ _), hsum_e]
    dsimp only [e]
    field_simp; ring
  -- Expand ∑_{i ≠ j} (y - e_i - e_j)^2 = ∑_{i ≠ j} y^2 + 2 ∑_i e_i * lam_i^2
  -- because ∑_{i ≠ j} (y - e_i - e_j) (e_i + e_j) = 0
  have horth_i : ∑ i : Fin N, ∑ j : Fin N,
      (if i ≠ j then (lam i * lam j - e i - e j) * e i else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have ht : ∀ j : Fin N, (if i ≠ j then (lam i * lam j - e i - e j) * e i else 0) =
        ((if i ≠ j then lam i * lam j else 0) - (if i ≠ j then e i + e j else 0)) * e i := by
      intro j; split_ifs <;> ring
    simp_rw [ht, ← Finset.sum_mul, Finset.sum_sub_distrib, hrow_y i, hrow_e i, sub_self, zero_mul]
  have horth_j : ∑ i : Fin N, ∑ j : Fin N,
      (if i ≠ j then (lam i * lam j - e i - e j) * e j else 0) = 0 := by
    rw [Finset.sum_comm]
    have hsw : ∀ j i : Fin N,
        (if i ≠ j then (lam i * lam j - e i - e j) * e j else 0) =
        (if j ≠ i then (lam j * lam i - e j - e i) * e j else 0) := by
      intro j i; by_cases h : i = j
      · subst h; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      · simp only [h, Ne.symm h, ne_eq, not_false_eq_true, ↓reduceIte]; ring
    simp_rw [hsw]; exact horth_i
  have hsum_ysq : ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then (lam i * lam j) ^ 2 else 0) =
      s ^ 2 - U := by
    have hsp : ∀ i j : Fin N, (if i ≠ j then (lam i * lam j) ^ 2 else 0) =
        (lam i) ^ 2 * (lam j) ^ 2 - (if i = j then (lam i) ^ 4 else 0) := by
      intro i j; by_cases h : i = j
      · subst h; simp only [ne_eq, not_true_eq_false, ↓reduceIte]; ring
      · simp [h]; ring
    simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      if_pos (Finset.mem_univ _), ← Finset.sum_mul]
    change s * s - U = s ^ 2 - U
    ring
  have hsum_ye : ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then lam i * lam j * (e i + e j) else 0) =
      -2 * ∑ i : Fin N, e i * (lam i) ^ 2 := by
    have hsp : ∀ i j : Fin N, (if i ≠ j then lam i * lam j * (e i + e j) else 0) =
        (if i ≠ j then lam i * lam j else 0) * e i +
        (if i ≠ j then lam i * lam j else 0) * e j := by
      intro i j; split_ifs <;> ring
    simp_rw [hsp, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then lam i * lam j else 0) * e i =
        -∑ i : Fin N, e i * (lam i) ^ 2 := by
      simp_rw [← Finset.sum_mul, hrow_y]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then lam i * lam j else 0) * e j =
        -∑ i : Fin N, e i * (lam i) ^ 2 := by
      rw [Finset.sum_comm]
      have hsw : ∀ j i : Fin N, (if i ≠ j then lam i * lam j else 0) * e j =
          (if j ≠ i then lam j * lam i else 0) * e j := by
        intro j i; by_cases h : i = j
        · subst h; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        · simp only [h, Ne.symm h, ne_eq, not_false_eq_true, ↓reduceIte]; ring
      simp_rw [hsw]; exact h1
    rw [h1, h2]; ring
  have hsum_elam2 : ∑ i : Fin N, e i * (lam i) ^ 2 =
      (-U + s ^ 2 / (2 * ((N : ℝ) - 1))) / ((N : ℝ) - 2) := by
    have ht : ∀ i : Fin N, e i * (lam i) ^ 2 =
        (-(lam i) ^ 4 + (s / (2 * ((N : ℝ) - 1))) * (lam i) ^ 2) / ((N : ℝ) - 2) := fun i => by
      dsimp only [e]; ring
    simp_rw [ht, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
    dsimp only [s, U]; ring
  have hsq_exp : ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then (lam i * lam j - e i - e j) ^ 2 else 0) =
      (s ^ 2 - U) - (-2 * ∑ i : Fin N, e i * (lam i) ^ 2) := by
    have hite : ∀ i j : Fin N,
        (if i ≠ j then (lam i * lam j - e i - e j) ^ 2 else 0) =
        (if i ≠ j then (lam i * lam j) ^ 2 else 0) -
        (if i ≠ j then lam i * lam j * (e i + e j) else 0) -
        (if i ≠ j then (lam i * lam j - e i - e j) * e i else 0) -
        (if i ≠ j then (lam i * lam j - e i - e j) * e j else 0) := by
      intro i j; split_ifs <;> ring
    simp_rw [hite, Finset.sum_sub_distrib]
    rw [hsum_ysq, hsum_ye, horth_i, horth_j]; ring
  rw [hsq_exp, hsum_elam2]
  field_simp; ring

/-- If the eigenvalue pair residual vanishes on a zero-sum `N`-tuple (`N ≥ 7`) with `s > 0`,
then exactly one eigenvalue differs from the rest. -/
theorem eigenvalue_single_exception_of_zero {N : ℕ} (hN : 7 ≤ N) (lam : Fin N → ℝ)
    (hsum : ∑ i : Fin N, lam i = 0)
    (hs_pos : 0 < ∑ i : Fin N, (lam i) ^ 2)
    (hres : ∑ i : Fin N, ∑ j : Fin N,
      (if i ≠ j then
        (lam i * lam j -
          ((-(lam i) ^ 2 + (∑ k : Fin N, (lam k) ^ 2) / (2 * ((N : ℝ) - 1))) / ((N : ℝ) - 2)) -
          ((-(lam j) ^ 2 + (∑ k : Fin N, (lam k) ^ 2) / (2 * ((N : ℝ) - 1))) / ((N : ℝ) - 2))) ^ 2
       else 0) = 0) :
    ∃ (i₀ : Fin N) (a b : ℝ), a ≠ b ∧ lam i₀ = a ∧ ∀ i : Fin N, i ≠ i₀ → lam i = b := by
  let e : Fin N → ℝ := fun i =>
    (-(lam i) ^ 2 + (∑ k : Fin N, (lam k) ^ 2) / (2 * ((N : ℝ) - 1))) / ((N : ℝ) - 2)
  -- Every off-diagonal term vanishes: lam i * lam j = e i + e j
  have hadd : ∀ i j : Fin N, i ≠ j → lam i * lam j = e i + e j := by
    intro i j hij
    have houter : ∀ x ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ ∑ y : Fin N, if x ≠ y then (lam x * lam y - e x - e y) ^ 2 else 0 :=
      fun x _ => Finset.sum_nonneg fun y _ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
    have hrow0 : ∑ y : Fin N, (if i ≠ y then (lam i * lam y - e i - e y) ^ 2 else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg houter).mp hres i (Finset.mem_univ i)
    have hinner : ∀ y ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ (if i ≠ y then (lam i * lam y - e i - e y) ^ 2 else 0) :=
      fun y _ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
    have hterm0 : (if i ≠ j then (lam i * lam j - e i - e j) ^ 2 else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hinner).mp hrow0 j (Finset.mem_univ j)
    rw [if_pos hij, sq_eq_zero_iff] at hterm0
    linarith
  -- For any four distinct indices i, j, k, l: (lam i - lam j) * (lam k - lam l) = 0
  have hfour : ∀ i j k l : Fin N,
      i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      (lam i - lam j) * (lam k - lam l) = 0 := by
    intro i j k l _ hik hil hjk hjl _
    have h1 := hadd i k hik
    have h2 := hadd i l hil
    have h3 := hadd j k hjk
    have h4 := hadd j l hjl
    nlinarith
  -- Some pair i0 ≠ j0 has lam i0 ≠ lam j0 (else all equal 0, contradicting hs_pos)
  have hex_diff : ∃ i₀ j₀ : Fin N, lam i₀ ≠ lam j₀ := by
    by_contra hall
    push_neg at hall
    have h0 : Fin N := ⟨0, by omega⟩
    have hconst : ∀ i : Fin N, lam i = lam h0 := fun i => hall i h0
    have hsum' : (N : ℝ) * lam h0 = 0 := by
      have : ∑ i : Fin N, lam i = ∑ _i : Fin N, lam h0 := Finset.sum_congr rfl fun i _ => hconst i
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this.symm
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hlam0 : lam h0 = 0 := (mul_eq_zero.mp hsum').resolve_left hN0
    have hs0 : ∑ i : Fin N, (lam i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hconst i, hlam0]; ring
    linarith
  obtain ⟨i₀, j₀, hne_val⟩ := hex_diff
  have hij₀ : i₀ ≠ j₀ := fun h => hne_val (congrArg lam h)
  -- Pick two distinct indices k1, k2 outside {i₀, j₀} (possible since N ≥ 7)
  let rest : Finset (Fin N) := (Finset.univ.erase i₀).erase j₀
  have hrest_card : 2 ≤ rest.card := by
    dsimp only [rest]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij₀.symm, Finset.mem_univ j₀⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k₁, hk₁, k₂, hk₂, hk₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < rest.card)
  have hk₁_i : i₀ ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₁).2).1.symm
  have hk₁_j : j₀ ≠ k₁ := (Finset.mem_erase.mp hk₁).1.symm
  have hk₂_i : i₀ ≠ k₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₂).2).1.symm
  have hk₂_j : j₀ ≠ k₂ := (Finset.mem_erase.mp hk₂).1.symm
  let b : ℝ := lam k₁
  -- Every l ∈ rest satisfies lam l = b
  have hrest_eq : ∀ l : Fin N, l ≠ i₀ → l ≠ j₀ → lam l = b := by
    intro l hli hlj
    by_cases hlk : l = k₁
    · subst hlk; rfl
    · have hprod := hfour i₀ j₀ l k₁ hij₀ hli.symm hk₁_i hlj.symm hk₁_j hlk
      have hdiff : lam i₀ - lam j₀ ≠ 0 := sub_ne_zero.mpr hne_val
      have h0 : lam l - b = 0 := (mul_eq_zero.mp hprod).resolve_left hdiff
      linarith
  have hk₂_eq : lam k₂ = b := hrest_eq k₂ hk₂_i.symm hk₂_j.symm
  -- Pair (i₀, k₁) with (j₀, k₂): (lam i₀ - b) * (lam j₀ - b) = 0
  have hpair := hfour i₀ k₁ j₀ k₂ hk₁_i hij₀ hk₂_i hk₁_j.symm hk₁₂ hk₂_j
  rw [hk₂_eq] at hpair
  rcases mul_eq_zero.mp hpair with hi_eq | hj_eq
  · have hi_b : lam i₀ = b := sub_eq_zero.mp hi_eq
    refine ⟨j₀, lam j₀, b, fun h => hne_val (hi_b.trans h.symm), rfl, fun i hi => ?_⟩
    by_cases hii₀ : i = i₀
    · subst hii₀; exact hi_b
    · exact hrest_eq i hii₀ hi
  · have hj_b : lam j₀ = b := sub_eq_zero.mp hj_eq
    refine ⟨i₀, lam i₀, b, fun h => hne_val (h.trans hj_b.symm), rfl, fun i hi => ?_⟩
    by_cases hij : i = j₀
    · subst hij; exact hj_b
    · exact hrest_eq i hi hij

/-! ### Restricting Symmetric Zero-Row-Sum `A` to `1⊥` and Spectral Representation -/

/-- The all-ones vector in `EuclideanSpace ℝ (Fin n)`. -/
private noncomputable def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))

/-- Linear operator `x ↦ A x` on `EuclideanSpace ℝ (Fin n)`. -/
private noncomputable def matOp {n : ℕ} (A : Fin n → Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i => ∑ j : Fin n, A i j * x.ofLp j)
  map_add' x y := by
    ext i; simp only [WithLp.ofLp_toLp, WithLp.ofLp_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

private theorem matOp_isSymmetric {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) : (matOp A).IsSymmetric := by
  intro x y
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, matOp,
    LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hsym j i]; ring

private theorem matOp_onesVec {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hrow : ∀ i, ∑ j : Fin n, A i j = 0) : matOp A (onesVec n) = 0 := by
  ext i
  simp only [matOp, onesVec, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, WithLp.ofLp_zero,
    Pi.zero_apply, mul_one]
  exact hrow i

private theorem finrank_onesOrtho {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ ((Submodule.span ℝ ({onesVec n} : Set (EuclideanSpace ℝ (Fin n))))ᗮ) =
      n - 1 := by
  have h1ne : onesVec n ≠ 0 := by
    intro h0
    have hi : (onesVec n).ofLp ⟨0, by omega⟩ = (0 : EuclideanSpace ℝ (Fin n)).ofLp ⟨0, by omega⟩ :=
      congrArg (fun v : EuclideanSpace ℝ (Fin n) => v.ofLp ⟨0, by omega⟩) h0
    simp [onesVec] at hi
  have hspan : Module.finrank ℝ (Submodule.span ℝ ({onesVec n} : Set (EuclideanSpace ℝ (Fin n)))) = 1 :=
    finrank_span_singleton h1ne
  have hadd := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ ({onesVec n} : Set (EuclideanSpace ℝ (Fin n))))
  rw [hspan, finrank_euclideanSpace_fin] at hadd
  omega

/-- Spectral decomposition of a symmetric zero-diagonal zero-row-sum matrix `A` on `1⊥`. -/
theorem spectral_decomp_on_onesOrtho {n : ℕ} (hn : 8 ≤ n) {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0)
    (hrow : ∀ i, ∑ j : Fin n, A i j = 0) :
    ∃ (lam : Fin (n - 1) → ℝ) (v : Fin (n - 1) → Fin n → ℝ),
      (∀ k, ∑ i : Fin n, v k i = 0) ∧
      (∀ k l, ∑ i : Fin n, v k i * v l i = if k = l then 1 else 0) ∧
      (∀ i j, ∑ k : Fin (n - 1), v k i * v k j = (if i = j then (1 : ℝ) else 0) - 1 / (n : ℝ)) ∧
      (∀ i j, A i j = ∑ k : Fin (n - 1), lam k * v k i * v k j) ∧
      (∑ k : Fin (n - 1), lam k = 0) ∧
      (∑ k : Fin (n - 1), (lam k) ^ 2 = invS A) ∧
      (∑ k : Fin (n - 1), (lam k) ^ 4 = invU A) := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    (Submodule.span ℝ ({onesVec n} : Set (EuclideanSpace ℝ (Fin n))))ᗮ
  have hdim : Module.finrank ℝ V = n - 1 := finrank_onesOrtho (by omega : 1 ≤ n)
  have hmaps : ∀ x ∈ V, matOp A x ∈ V := by
    intro x hx
    dsimp only [V] at hx ⊢
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx ⊢
    rw [← matOp_isSymmetric hsym, matOp_onesVec hrow, inner_zero_left]
  let T : V →ₗ[ℝ] V := (matOp A).restrict hmaps
  have hT_sym : T.IsSymmetric := fun x y => matOp_isSymmetric hsym x.1 y.1
  let b : OrthonormalBasis (Fin (n - 1)) ℝ V := hT_sym.eigenvectorBasis hdim
  let lam : Fin (n - 1) → ℝ := hT_sym.eigenvalues hdim
  let v : Fin (n - 1) → Fin n → ℝ := fun k i => (b k : EuclideanSpace ℝ (Fin n)).ofLp i
  have hv_sum0 : ∀ k, ∑ i : Fin n, v k i = 0 := by
    intro k
    have hmem : (b k : EuclideanSpace ℝ (Fin n)) ∈ V := (b k).2
    dsimp only [V] at hmem
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      EuclideanSpace.inner_eq_star_dotProduct] at hmem
    simp only [onesVec, WithLp.ofLp_toLp, Pi.star_apply, star_trivial, dotProduct, mul_one] at hmem
    exact hmem
  have hv_ortho : ∀ k l, ∑ i : Fin n, v k i * v l i = if k = l then 1 else 0 := by
    intro k l
    have h := orthonormal_iff_ite.mp b.orthonormal k l
    have hcoe : inner ℝ (b k : EuclideanSpace ℝ (Fin n)) (b l : EuclideanSpace ℝ (Fin n)) =
        inner ℝ (b k) (b l) := rfl
    rw [← hcoe, EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [v, dotProduct, mul_comm] using h
  -- Express any x as its projection on onesVec plus ∑ k, ⟪b k, x⟫ • b k
  have hproj : ∀ x : EuclideanSpace ℝ (Fin n),
      x = ((∑ j : Fin n, x.ofLp j) / (n : ℝ)) • onesVec n +
          ∑ k : Fin (n - 1), (∑ j : Fin n, v k j * x.ofLp j) • (b k : EuclideanSpace ℝ (Fin n)) := by
    intro x
    let c0 : ℝ := (∑ j : Fin n, x.ofLp j) / (n : ℝ)
    let y : EuclideanSpace ℝ (Fin n) := x - c0 • onesVec n
    have hyV : y ∈ V := by
      dsimp only [V]
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      have h1 : inner ℝ (onesVec n) (onesVec n) = (n : ℝ) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [onesVec, dotProduct]
      have h2 : inner ℝ (onesVec n) x = ∑ j : Fin n, x.ofLp j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [onesVec, dotProduct]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      dsimp only [y]
      rw [inner_sub_right, inner_smul_right, h1, h2]
      dsimp only [c0]; field_simp; ring
    have hy_exp : (⟨y, hyV⟩ : V) = ∑ k : Fin (n - 1), inner ℝ (b k) (⟨y, hyV⟩ : V) • b k := by
      simpa [OrthonormalBasis.repr_apply_apply] using (b.sum_repr ⟨y, hyV⟩).symm
    have hinner : ∀ k : Fin (n - 1),
        inner ℝ (b k) (⟨y, hyV⟩ : V) = ∑ j : Fin n, v k j * x.ofLp j := by
      intro k
      have h0' : inner ℝ (onesVec n) (b k : EuclideanSpace ℝ (Fin n)) = 0 := by
        have hm' : (b k : EuclideanSpace ℝ (Fin n)) ∈ V := (b k).2
        dsimp only [V] at hm'
        exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hm'
      have h0 : inner ℝ (b k : EuclideanSpace ℝ (Fin n)) (onesVec n) = 0 := by
        rw [real_inner_comm]; exact h0'
      change inner ℝ (b k : EuclideanSpace ℝ (Fin n)) (x - c0 • onesVec n) = _
      rw [inner_sub_right, inner_smul_right, h0, mul_zero, sub_zero,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, v]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hy_coe : y = ∑ k : Fin (n - 1),
        (∑ j : Fin n, v k j * x.ofLp j) • (b k : EuclideanSpace ℝ (Fin n)) := by
      have hval := congrArg Subtype.val hy_exp
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hinner] at hval
      exact hval
    have hsplit_x : x = c0 • onesVec n + y := by dsimp only [y]; abel
    exact hsplit_x.trans (by rw [hy_coe])
  -- Standard basis vector e_j
  let eStd : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun j => WithLp.toLp 2 (fun i => if i = j then (1 : ℝ) else 0)
  have heStd_sum : ∀ j : Fin n, ∑ i : Fin n, (eStd j).ofLp i = 1 := fun j => by
    simp [eStd]
  have heStd_v : ∀ k (j : Fin n), ∑ i : Fin n, v k i * (eStd j).ofLp i = v k j := fun k j => by
    simp [eStd, mul_ite, mul_one, mul_zero]
  have hcomp : ∀ i j : Fin n,
      ∑ k : Fin (n - 1), v k i * v k j = (if i = j then (1 : ℝ) else 0) - 1 / (n : ℝ) := by
    intro i j
    have h := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w.ofLp i) (hproj (eStd j))
    simp only [heStd_sum, heStd_v, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum,
      Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, onesVec, eStd,
      WithLp.ofLp_toLp, mul_one] at h
    have hv_eq : ∀ k : Fin (n - 1),
        v k j * (b k : EuclideanSpace ℝ (Fin n)).ofLp i = v k i * v k j := fun k => by
      dsimp only [v]; ring
    simp_rw [hv_eq] at h
    linarith
  -- Action of matOp A on b k is lam k • b k
  have hAb : ∀ k : Fin (n - 1),
      matOp A (b k : EuclideanSpace ℝ (Fin n)) = lam k • (b k : EuclideanSpace ℝ (Fin n)) := fun k => by
    have h := congrArg Subtype.val (hT_sym.apply_eigenvectorBasis hdim k)
    exact h
  have hA_eq : ∀ i j : Fin n, A i j = ∑ k : Fin (n - 1), lam k * v k i * v k j := by
    intro i j
    have h1 : (matOp A (eStd j)).ofLp i = A i j := by
      simp [matOp, eStd]
    have h2 : matOp A (eStd j) =
        ∑ k : Fin (n - 1), (lam k * v k j) • (b k : EuclideanSpace ℝ (Fin n)) := by
      conv_lhs => rw [hproj (eStd j)]
      rw [map_add, map_smul, matOp_onesVec hrow, smul_zero, zero_add, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, heStd_v, hAb k, smul_smul, mul_comm]
    rw [← h1, h2]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [v]; ring
  have hB_eq : ∀ i j : Fin n, matB A i j = ∑ k : Fin (n - 1), (lam k) ^ 2 * v k i * v k j := by
    intro i j
    unfold matB
    simp_rw [hA_eq]
    calc ∑ r : Fin n, (∑ k : Fin (n - 1), lam k * v k i * v k r) *
            (∑ l : Fin (n - 1), lam l * v l r * v l j)
        = ∑ r : Fin n, ∑ k : Fin (n - 1), ∑ l : Fin (n - 1),
            (lam k * lam l * v k i * v l j) * (v k r * v l r) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ k : Fin (n - 1), ∑ l : Fin (n - 1),
            (lam k * lam l * v k i * v l j) * ∑ r : Fin n, v k r * v l r := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.mul_sum]
      _ = ∑ k : Fin (n - 1), (lam k) ^ 2 * v k i * v k j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [hv_ortho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            if_pos (Finset.mem_univ _)]
          ring
  have hsum_lam : ∑ k : Fin (n - 1), lam k = 0 := by
    have htr : ∑ i : Fin n, A i i = 0 := Finset.sum_eq_zero fun i _ => hdiag i
    simp_rw [hA_eq] at htr
    rw [Finset.sum_comm] at htr
    have htr' : ∑ k : Fin (n - 1), lam k * ∑ i : Fin n, v k i * v k i = 0 := by
      rw [← htr]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp only [hv_ortho, ↓reduceIte, mul_one] at htr'
    exact htr'
  have hsum_lam2 : ∑ k : Fin (n - 1), (lam k) ^ 2 = invS A := by
    unfold invS rowSq
    simp_rw [hB_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ∑ i : Fin n, (lam k) ^ 2 * v k i * v k i =
        (lam k) ^ 2 * ∑ i : Fin n, v k i * v k i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hv_ortho, if_pos rfl, mul_one]
  have hsum_lam4 : ∑ k : Fin (n - 1), (lam k) ^ 4 = invU A := by
    unfold invU
    have h4 : ∀ k : Fin (n - 1), (lam k) ^ 4 = (lam k * lam k) * (lam k * lam k) :=
      fun k => by ring
    simp_rw [h4, hB_eq, sq]
    calc ∑ k : Fin (n - 1), (lam k * lam k) * (lam k * lam k)
        = ∑ k : Fin (n - 1), ∑ l : Fin (n - 1),
            ((lam k * lam k) * (lam l * lam l)) *
              ((if k = l then (1 : ℝ) else 0) * (if k = l then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = ∑ k : Fin (n - 1), ∑ l : Fin (n - 1),
            ((lam k * lam k) * (lam l * lam l)) *
              ((∑ i : Fin n, v k i * v l i) * (∑ j : Fin n, v k j * v l j)) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [hv_ortho k l]
      _ = ∑ i : Fin n, ∑ j : Fin n,
            (∑ k : Fin (n - 1), lam k * lam k * v k i * v k j) *
            (∑ l : Fin (n - 1), lam l * lam l * v l i * v l j) := by
          symm
          calc ∑ i : Fin n, ∑ j : Fin n,
                  (∑ k : Fin (n - 1), lam k * lam k * v k i * v k j) *
                  (∑ l : Fin (n - 1), lam l * lam l * v l i * v l j)
              = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin (n - 1), ∑ l : Fin (n - 1),
                  ((lam k * lam k) * (lam l * lam l)) * (v k i * v l i) * (v k j * v l j) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
            _ = ∑ i : Fin n, ∑ k : Fin (n - 1), ∑ l : Fin (n - 1), ∑ j : Fin n,
                  ((lam k * lam k) * (lam l * lam l)) * (v k i * v l i) * (v k j * v l j) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = ∑ k : Fin (n - 1), ∑ l : Fin (n - 1), ∑ i : Fin n, ∑ j : Fin n,
                  ((lam k * lam k) * (lam l * lam l)) * (v k i * v l i) * (v k j * v l j) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = ∑ k : Fin (n - 1), ∑ l : Fin (n - 1),
                  ((lam k * lam k) * (lam l * lam l)) *
                    ((∑ i : Fin n, v k i * v l i) * (∑ j : Fin n, v k j * v l j)) := by
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
                simp_rw [← Finset.mul_sum]
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
  exact ⟨lam, v, hv_sum0, hv_ortho, hcomp, hA_eq, hsum_lam, hsum_lam2, hsum_lam4⟩

/-- Nonnegativity of `errZ` for every symmetric zero-diagonal zero-row-sum matrix (`n ≥ 8`). -/
theorem errZ_nonneg {n : ℕ} (hn : 8 ≤ n) {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0)
    (hrow : ∀ i, ∑ j : Fin n, A i j = 0) : 0 ≤ errZ A := by
  obtain ⟨lam, _, _, _, _, _, hsum, hsum2, hsum4⟩ :=
    spectral_decomp_on_onesOrtho hn hsym hdiag hrow
  have hres := eigenvalue_pair_residual (by omega : 7 ≤ n - 1) lam hsum
  have hNcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have herr_eq : errZ A =
      (((n : ℝ) - 1 - 2) / ((n : ℝ) - 1)) *
        ∑ i : Fin (n - 1), ∑ j : Fin (n - 1),
          if i ≠ j then
            (lam i * lam j -
              ((-(lam i) ^ 2 + (∑ k : Fin (n - 1), (lam k) ^ 2) / (2 * (((n - 1 : ℕ) : ℝ) - 1))) /
                (((n - 1 : ℕ) : ℝ) - 2)) -
              ((-(lam j) ^ 2 + (∑ k : Fin (n - 1), (lam k) ^ 2) / (2 * (((n - 1 : ℕ) : ℝ) - 1))) /
                (((n - 1 : ℕ) : ℝ) - 2))) ^ 2
          else 0 := by
    unfold errZ
    rw [← hsum2, ← hsum4, ← hNcast]
    exact hres.symm
  rw [herr_eq]
  have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcoef : 0 ≤ ((n : ℝ) - 1 - 2) / ((n : ℝ) - 1) := by
    exact div_nonneg (by linarith) (by linarith)
  refine mul_nonneg hcoef ?_
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- Spectral rigidity: if `errZ A = 0` and `invS A > 0` for a symmetric zero-diagonal zero-row-sum
matrix `A` of size `2m` (`m ≥ 4`), then `A = c_0 • extremalMatrix m σ` for some balanced sign
vector `σ ∈ balancedSlice m` and `c_0 ≠ 0`. -/
theorem rigidity_of_errZ_zero {m : ℕ} (hm : 4 ≤ m) {A : Fin (2 * m) → Fin (2 * m) → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0)
    (hrow : ∀ i, ∑ j : Fin (2 * m), A i j = 0)
    (hs_pos : 0 < invS A) (hz : errZ A = 0) :
    ∃ (σ : Fin (2 * m) → ℝ) (c₀ : ℝ),
      σ ∈ balancedSlice m ∧ c₀ ≠ 0 ∧
      ∀ i j, A i j = c₀ * extremalMatrix m σ i j := by
  have hn8 : 8 ≤ 2 * m := by omega
  obtain ⟨lam, v, hv_sum0, hv_ortho, hcomp, hA_eq, hsum, hsum2, hsum4⟩ :=
    spectral_decomp_on_onesOrtho hn8 hsym hdiag hrow
  have hNcast : ((2 * m - 1 : ℕ) : ℝ) = (2 * m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
  have hres := eigenvalue_pair_residual (by omega : 7 ≤ 2 * m - 1) lam hsum
  have hsum_zero : ∑ i : Fin (2 * m - 1), ∑ j : Fin (2 * m - 1),
      (if i ≠ j then
        (lam i * lam j -
          ((-(lam i) ^ 2 + (∑ k : Fin (2 * m - 1), (lam k) ^ 2) / (2 * (((2 * m - 1 : ℕ) : ℝ) - 1))) /
            (((2 * m - 1 : ℕ) : ℝ) - 2)) -
          ((-(lam j) ^ 2 + (∑ k : Fin (2 * m - 1), (lam k) ^ 2) / (2 * (((2 * m - 1 : ℕ) : ℝ) - 1))) /
            (((2 * m - 1 : ℕ) : ℝ) - 2))) ^ 2
       else 0) = 0 := by
    have hrhs0 : ((((2 * m - 1 : ℕ) : ℝ) ^ 2 - 3 * ((2 * m - 1 : ℕ) : ℝ) + 3) /
        (((2 * m - 1 : ℕ) : ℝ) * (((2 * m - 1 : ℕ) : ℝ) - 1))) *
        (∑ i : Fin (2 * m - 1), lam i ^ 2) ^ 2 - ∑ i : Fin (2 * m - 1), lam i ^ 4 = 0 := by
      rw [hsum2, hsum4, hNcast]
      simpa [errZ, Nat.cast_mul, Nat.cast_ofNat] using hz
    dsimp only at hres
    rw [hrhs0] at hres
    have hcoef_ne : (((2 * m - 1 : ℕ) : ℝ) - 2) / ((2 * m - 1 : ℕ) : ℝ) ≠ 0 := by
      have h7 : (7 : ℝ) ≤ ((2 * m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 7 ≤ 2 * m - 1)
      exact div_ne_zero (by linarith) (by linarith)
    exact (mul_eq_zero.mp hres).resolve_left hcoef_ne
  obtain ⟨k₀, a, b, hab, hlam_k0, hlam_other⟩ :=
    eigenvalue_single_exception_of_zero (by omega : 7 ≤ 2 * m - 1) lam hsum
      (by rwa [hsum2]) hsum_zero
  -- Plug single exception into A i j
  have hA_rank1 : ∀ i j : Fin (2 * m),
      A i j = b * ((if i = j then (1 : ℝ) else 0) - 1 / (2 * (m : ℝ))) +
        (a - b) * v k₀ i * v k₀ j := by
    intro i j
    rw [hA_eq i j]
    have hsplit : ∑ k : Fin (2 * m - 1), lam k * v k i * v k j =
        b * (∑ k : Fin (2 * m - 1), v k i * v k j) + (a - b) * v k₀ i * v k₀ j := by
      have ht : ∀ k : Fin (2 * m - 1), lam k * v k i * v k j =
          b * (v k i * v k j) + (if k = k₀ then (a - b) * v k i * v k j else 0) := by
        intro k
        by_cases hk : k = k₀
        · subst hk; simp [hlam_k0]; ring
        · simp [hk, hlam_other k hk]; ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ _)]
    rw [hsplit, hcomp i j]
    have hcast : (↑(2 * m) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    rw [hcast]
  -- Sum diagonal equations: 0 = ∑ i, A i i = b * (n - 1) + (a - b)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn0 : 2 * (m : ℝ) ≠ 0 := by linarith
  have hn1 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
  have hnorm1 : ∑ i : Fin (2 * m), v k₀ i * v k₀ i = 1 := by
    simpa using hv_ortho k₀ k₀
  have ha_eq : a = -(2 * (m : ℝ) - 2) * b := by
    have hsum_diag : ∑ i : Fin (2 * m), A i i = 0 := Finset.sum_eq_zero fun i _ => hdiag i
    simp_rw [hA_rank1] at hsum_diag
    simp only [↓reduceIte, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_diag
    have hv_sum : ∑ i : Fin (2 * m), (a - b) * v k₀ i * v k₀ i = a - b := by
      have : ∑ i : Fin (2 * m), (a - b) * v k₀ i * v k₀ i =
          (a - b) * ∑ i : Fin (2 * m), v k₀ i * v k₀ i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hnorm1, mul_one]
    rw [hv_sum] at hsum_diag
    have hcast : (↑(2 * m) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    rw [hcast] at hsum_diag
    have hsimp : b * (2 * (m : ℝ) - 1) + (a - b) = 0 := by
      have : 2 * (m : ℝ) * (b * (1 - 1 / (2 * (m : ℝ)))) = b * (2 * (m : ℝ) - 1) := by
        field_simp
      linarith
    linarith
  -- Diagonal equation for each i gives (v k₀ i)^2 = 1 / (2m)
  have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hb_ne : b ≠ 0 := by intro hb0; rw [hb0] at ha_eq; apply hab_ne; linarith
  have hv_sq : ∀ i : Fin (2 * m), (v k₀ i) ^ 2 = 1 / (2 * (m : ℝ)) := by
    intro i
    have h0 := hdiag i
    rw [hA_rank1 i i, if_pos rfl, ha_eq] at h0
    have hfac : (-(2 * (m : ℝ) - 1) * b) * ((v k₀ i) ^ 2 - 1 / (2 * (m : ℝ))) = 0 := by
      have hid : (-(2 * (m : ℝ) - 1) * b) * ((v k₀ i) ^ 2 - 1 / (2 * (m : ℝ))) =
          b * (1 - 1 / (2 * (m : ℝ))) + (-(2 * (m : ℝ) - 2) * b - b) * v k₀ i * v k₀ i := by
        field_simp; ring
      rw [hid]; exact h0
    have hcoef_ne : -(2 * (m : ℝ) - 1) * b ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr hn1) hb_ne
    have hsub0 : (v k₀ i) ^ 2 - 1 / (2 * (m : ℝ)) = 0 := (mul_eq_zero.mp hfac).resolve_left hcoef_ne
    linarith
  -- Construct σ = √(2m) * v k₀ ∈ balancedSlice m
  let σ : Fin (2 * m) → ℝ := fun i => Real.sqrt (2 * (m : ℝ)) * v k₀ i
  have hσ_mem : σ ∈ balancedSlice m := by
    rw [mem_balancedSlice]
    refine ⟨fun i => ?_, ?_⟩
    · have hsq : (σ i) ^ 2 = 1 := by
        dsimp only [σ]
        rw [mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * (m : ℝ)), hv_sq i]
        field_simp
      have hfac : (σ i - 1) * (σ i + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · right; linarith
      · left; linarith
    · dsimp only [σ]
      rw [← Finset.mul_sum, hv_sum0 k₀, mul_zero]
  refine ⟨σ, (a - b) / (2 * (m : ℝ)), hσ_mem, div_ne_zero hab_ne hn0, fun i j => ?_⟩
  rw [hA_rank1 i j, ha_eq]
  unfold extremalMatrix
  have hσ_prod : σ i * σ j = (2 * (m : ℝ)) * (v k₀ i * v k₀ j) := by
    dsimp only [σ]
    have hsq : Real.sqrt (2 * (m : ℝ)) * Real.sqrt (2 * (m : ℝ)) = 2 * (m : ℝ) :=
      Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ 2 * (m : ℝ))
    calc Real.sqrt (2 * (m : ℝ)) * v k₀ i * (Real.sqrt (2 * (m : ℝ)) * v k₀ j)
        = (Real.sqrt (2 * (m : ℝ)) * Real.sqrt (2 * (m : ℝ))) * (v k₀ i * v k₀ j) := by ring
      _ = 2 * (m : ℝ) * (v k₀ i * v k₀ j) := by rw [hsq]
  rw [hσ_prod]
  field_simp; ring

end BalancedSliceKurtosis
