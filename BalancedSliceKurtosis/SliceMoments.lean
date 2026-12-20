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
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace BalancedSliceKurtosis

open Polynomial
open Classical

/-! ### Section 2: Computing the Slice Moments via Polynomial Coefficient Extraction -/

/-- Slice moment weights `V_j = 4^j * C(2m - 2j, m - j) / C(2m, m)`. -/
noncomputable def sliceV (m j : ℕ) : ℝ :=
  (4 : ℝ) ^ j * (Nat.choose (2 * m - 2 * j) (m - j) : ℝ) / (Nat.choose (2 * m) m : ℝ)

theorem sliceV_pos {m j : ℕ} (hjm : j ≤ m) : 0 < sliceV m j := by
  unfold sliceV
  have h1 : (0 : ℝ) < (Nat.choose (2 * m - 2 * j) (m - j) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m - j ≤ 2 * m - 2 * j)
  have h2 : (0 : ℝ) < (Nat.choose (2 * m) m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m)
  positivity

private theorem central_choose_step (r : ℕ) (hr : 1 ≤ r) :
    r * Nat.choose (2 * r) r = 2 * (2 * r - 1) * Nat.choose (2 * r - 2) (r - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have h1 : (2 * k + 2) * Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 2) (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq (2 * k + 1) k
  have h2 : (2 * k + 1) * Nat.choose (2 * k) k = Nat.choose (2 * k + 1) (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq (2 * k) k
  have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
    congr 1; omega
  rw [hsym] at h2
  have h3 : (2 * k + 2) = 2 * (k + 1) := by omega
  have h4 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have h5 : 2 * (k + 1) - 2 = 2 * k := by omega
  have h6 : k + 1 - 1 = k := by omega
  have h7 : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [h4, h5, h6, h7]
  nlinarith

theorem sliceV_ratio_3_4 {m : ℕ} (hm : 4 ≤ m) :
    sliceV m 3 / sliceV m 4 = (2 * (m : ℝ) - 7) / (2 * (m : ℝ) - 6) := by
  unfold sliceV
  have hch : (Nat.choose (2 * m) m : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m))
  have hch4 : (Nat.choose (2 * m - 8) (m - 4) : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast Nat.choose_pos (by omega : m - 4 ≤ 2 * m - 8))
  have hstep := central_choose_step (m - 3) (by omega)
  have hstep' : (m - 3) * Nat.choose (2 * m - 6) (m - 3) =
      2 * (2 * m - 7) * Nat.choose (2 * m - 8) (m - 4) := by
    have ha : 2 * (m - 3) = 2 * m - 6 := by omega
    have hb : 2 * m - 6 - 1 = 2 * m - 7 := by omega
    have hc : 2 * m - 6 - 2 = 2 * m - 8 := by omega
    have hd : m - 3 - 1 = m - 4 := by omega
    rwa [ha, hb, hc, hd] at hstep
  have hcast : ((m : ℝ) - 3) * (Nat.choose (2 * m - 6) (m - 3) : ℝ) =
      2 * (2 * (m : ℝ) - 7) * (Nat.choose (2 * m - 8) (m - 4) : ℝ) := by
    have h0 : ((m - 3 : ℕ) : ℝ) * (Nat.choose (2 * m - 6) (m - 3) : ℝ) =
        2 * ((2 * m - 7 : ℕ) : ℝ) * (Nat.choose (2 * m - 8) (m - 4) : ℝ) := by
      exact_mod_cast hstep'
    rw [Nat.cast_sub (by omega : 3 ≤ m), Nat.cast_sub (by omega : 7 ≤ 2 * m)] at h0
    push_cast at h0
    exact h0
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hd : 2 * (m : ℝ) - 6 ≠ 0 := by linarith
  have h36 : 2 * m - 2 * 3 = 2 * m - 6 := by omega
  have h48 : 2 * m - 2 * 4 = 2 * m - 8 := by omega
  rw [h36, h48]
  field_simp
  linarith

theorem sliceV_ratio_2_3 {m : ℕ} (hm : 4 ≤ m) :
    sliceV m 2 / sliceV m 3 = (2 * (m : ℝ) - 5) / (2 * (m : ℝ) - 4) := by
  unfold sliceV
  have hch : (Nat.choose (2 * m) m : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m))
  have hch3 : (Nat.choose (2 * m - 6) (m - 3) : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast Nat.choose_pos (by omega : m - 3 ≤ 2 * m - 6))
  have hstep := central_choose_step (m - 2) (by omega)
  have hstep' : (m - 2) * Nat.choose (2 * m - 4) (m - 2) =
      2 * (2 * m - 5) * Nat.choose (2 * m - 6) (m - 3) := by
    have ha : 2 * (m - 2) = 2 * m - 4 := by omega
    have hb : 2 * m - 4 - 1 = 2 * m - 5 := by omega
    have hc : 2 * m - 4 - 2 = 2 * m - 6 := by omega
    have hd : m - 2 - 1 = m - 3 := by omega
    rwa [ha, hb, hc, hd] at hstep
  have hcast : ((m : ℝ) - 2) * (Nat.choose (2 * m - 4) (m - 2) : ℝ) =
      2 * (2 * (m : ℝ) - 5) * (Nat.choose (2 * m - 6) (m - 3) : ℝ) := by
    have h0 : ((m - 2 : ℕ) : ℝ) * (Nat.choose (2 * m - 4) (m - 2) : ℝ) =
        2 * ((2 * m - 5 : ℕ) : ℝ) * (Nat.choose (2 * m - 6) (m - 3) : ℝ) := by
      exact_mod_cast hstep'
    rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 5 ≤ 2 * m)] at h0
    push_cast at h0
    exact h0
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hd : 2 * (m : ℝ) - 4 ≠ 0 := by linarith
  have h24 : 2 * m - 2 * 2 = 2 * m - 4 := by omega
  have h36 : 2 * m - 2 * 3 = 2 * m - 6 := by omega
  rw [h24, h36]
  field_simp
  linarith

/-! ### Polynomial Generating Function Infrastructure -/

/-- Polynomial coefficient extraction `((1 + X)^k).coeff r = Nat.choose k r`. -/
private theorem coeff_one_add_X_pow (k r : ℕ) :
    ((1 + (X : ℝ[X])) ^ k).coeff r = (Nat.choose k r : ℝ) := by
  rw [add_comm (1 : ℝ[X]) X, add_pow]
  simp only [one_pow, mul_one, finsetSum_coeff, ← C_eq_natCast, coeff_mul_C, coeff_X_pow]
  by_cases hr : r ≤ k
  · have hmem : r ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
    have h1 : ∀ x ∈ Finset.range (k + 1),
        (if r = x then (1 : ℝ) else 0) * (Nat.choose k x : ℝ) =
        if x = r then (Nat.choose k x : ℝ) else 0 := by
      intro x _
      by_cases hxr : x = r
      · subst hxr; simp
      · simp [hxr, Ne.symm hxr]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', if_pos hmem]
  · have h0 : ∀ x ∈ Finset.range (k + 1),
        (if r = x then (1 : ℝ) else 0) * (Nat.choose k x : ℝ) = 0 := by
      intro x hx
      have hlt : x < k + 1 := Finset.mem_range.mp hx
      have hne : r ≠ x := by omega
      simp [hne]
    rw [Finset.sum_eq_zero h0, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private theorem coeff_pow_one_add_X_mul_four_X_pow (m j : ℕ) (hj : j ≤ m) :
    (((1 + (X : ℝ[X])) ^ (2 * m - 2 * j)) * ((4 : ℝ[X]) * X) ^ j).coeff m =
      (4 : ℝ) ^ j * (Nat.choose (2 * m - 2 * j) (m - j) : ℝ) := by
  have h4X : ((4 : ℝ[X]) * X) ^ j = C ((4 : ℝ) ^ j) * X ^ j := by
    rw [mul_pow, map_pow, map_ofNat]
  rw [h4X, mul_comm ((1 + X) ^ (2 * m - 2 * j)), mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  rw [if_pos hj, coeff_one_add_X_pow]

/-- Shifted polynomial variable `Z̃(s) = (1 + X) * s - (X - 1)`: equals `2` at `+1`, `-2X` at `-1`. -/
private noncomputable def zPoly (s : ℝ) : ℝ[X] :=
  (1 + X) * C s - (X - 1)

private theorem zPoly_one : zPoly 1 = (2 : ℝ[X]) := by
  unfold zPoly; simp; ring

private theorem zPoly_neg_one : zPoly (-1) = (-2 : ℝ[X]) * X := by
  unfold zPoly; simp; ring

/-- Reduced single-coordinate polynomial moment `μ_d` (`m̃_d / (1 + X)`). -/
private noncomputable def muPoly : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 0
  | 2 => 4 * X
  | 3 => 8 * X * (1 - X)
  | 4 => 16 * X * (1 - X + X ^ 2)
  | _ => 0

private theorem single_coord_poly_moment (c : ℕ) (hc : c ≤ 4) :
    X * (2 : ℝ[X]) ^ c + ((-2 : ℝ[X]) * X) ^ c = (1 + X) * muPoly c := by
  match c with
  | 0 => simp only [muPoly]; ring
  | 1 => simp only [muPoly]; ring
  | 2 => simp only [muPoly]; ring
  | 3 => simp only [muPoly]; ring
  | 4 => simp only [muPoly]; ring
  | _ + 5 => omega

/-- For any `k`-tuple `u : Fin k → Fin n` with max multiplicity `≤ 4`, the polynomial weighted sum
over all subsets `P ⊆ Fin n` factors into `(1 + X)^n * ∏ i, muPoly (count i u)`. -/
private theorem poly_sum_prod_zPoly {n k : ℕ} (u : Fin k → Fin n)
    (hcnt : ∀ i : Fin n, (Finset.univ.filter (fun r : Fin k => u r = i)).card ≤ 4) :
    ∑ P ∈ (Finset.univ : Finset (Fin n)).powerset,
      X ^ P.card * ∏ r : Fin k, zPoly (if u r ∈ P then 1 else -1) =
    (1 + X) ^ n * ∏ i : Fin n, muPoly (Finset.univ.filter (fun r : Fin k => u r = i)).card := by
  -- Group ∏ r, zPoly (...) by fiber i = u r
  have hprod_group : ∀ P : Finset (Fin n),
      X ^ P.card * ∏ r : Fin k, zPoly (if u r ∈ P then 1 else -1) =
      (∏ i ∈ P, X * (2 : ℝ[X]) ^ (Finset.univ.filter (fun r : Fin k => u r = i)).card) *
      (∏ i ∈ Finset.univ \ P, ((-2 : ℝ[X]) * X) ^ (Finset.univ.filter (fun r : Fin k => u r = i)).card) := by
    intro P
    have hfib : ∏ r : Fin k, zPoly (if u r ∈ P then 1 else -1) =
        ∏ i : Fin n, (zPoly (if i ∈ P then 1 else -1)) ^
          (Finset.univ.filter (fun r : Fin k => u r = i)).card := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := u) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hcongr : ∀ r ∈ Finset.univ.filter (fun r : Fin k => u r = i),
          zPoly (if u r ∈ P then 1 else -1) = zPoly (if i ∈ P then 1 else -1) := by
        intro r hr; rw [(Finset.mem_filter.mp hr).2]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    rw [hfib]
    have hsplit : ∏ i : Fin n, (zPoly (if i ∈ P then 1 else -1)) ^
          (Finset.univ.filter (fun r : Fin k => u r = i)).card =
        (∏ i ∈ P, (2 : ℝ[X]) ^ (Finset.univ.filter (fun r : Fin k => u r = i)).card) *
        (∏ i ∈ Finset.univ \ P, ((-2 : ℝ[X]) * X) ^
          (Finset.univ.filter (fun r : Fin k => u r = i)).card) := by
      have hunion : (Finset.univ : Finset (Fin n)) = P ∪ (Finset.univ \ P) := by
        ext i; simp
      have hdisj : Disjoint P (Finset.univ \ P) := Finset.disjoint_sdiff
      conv_lhs => rw [hunion, Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        rw [if_pos hi, zPoly_one]
      · refine Finset.prod_congr rfl fun i hi => ?_
        rw [if_neg (Finset.mem_sdiff.mp hi).2, zPoly_neg_one]
    rw [hsplit, ← mul_assoc]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.sum_congr rfl fun P _ => hprod_group P]
  rw [← Finset.prod_add]
  have hfact : ∏ i : Fin n,
      (X * (2 : ℝ[X]) ^ (Finset.univ.filter (fun r : Fin k => u r = i)).card +
       ((-2 : ℝ[X]) * X) ^ (Finset.univ.filter (fun r : Fin k => u r = i)).card) =
      ∏ i : Fin n, ((1 + X) * muPoly (Finset.univ.filter (fun r : Fin k => u r = i)).card) :=
    Finset.prod_congr rfl fun i _ => single_coord_poly_moment _ (hcnt i)
  rw [hfact, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For a zero-row-sum symmetric matrix `A`, `(1 + X)^2 * ∑ i j A_{ij} x_i x_j = ∑ i j A_{ij} Z̃(x_i) Z̃(x_j)`. -/
private theorem quad_zPoly_eq {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hrow : ∀ i, ∑ j : Fin n, A i j = 0) (x : Fin n → ℝ) :
    (1 + X) ^ 2 * C (∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j) =
      ∑ i : Fin n, ∑ j : Fin n, C (A i j) * zPoly (x i) * zPoly (x j) := by
  have hcol : ∀ j : Fin n, ∑ i : Fin n, A i j = 0 := fun j => by
    have : ∀ i, A i j = A j i := fun i => hsym i j
    simp_rw [this]; exact hrow j
  have hexp : ∀ i j : Fin n,
      C (A i j) * zPoly (x i) * zPoly (x j) =
      (1 + X) ^ 2 * C (A i j * x i * x j) -
      (1 + X) * (X - 1) * C (x i) * C (A i j) -
      (1 + X) * (X - 1) * C (x j) * C (A i j) +
      (X - 1) ^ 2 * C (A i j) := by
    intro i j; unfold zPoly; simp only [map_mul]; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h0 : ∑ i : Fin n, ∑ j : Fin n, (1 + X) ^ 2 * C (A i j * x i * x j) =
      (1 + X) ^ 2 * C (∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j) := by
    simp only [map_sum, Finset.mul_sum]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, (1 + X) * (X - 1) * C (x i) * C (A i j) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum, ← map_sum, hrow i, map_zero, mul_zero]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (1 + X) * (X - 1) * C (x j) * C (A i j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, ← map_sum, hcol j, map_zero, mul_zero]
  have h3 : ∑ i : Fin n, ∑ j : Fin n, (X - 1) ^ 2 * C (A i j) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum, ← map_sum, hrow i, map_zero, mul_zero]
  rw [h0, h1, h2, h3, sub_zero, sub_zero, add_zero]

/-! ### Exact Evaluation of 2-Edge and 4-Edge Weighted Sums -/

/-- Count of occurrences of `x` in an `r`-edge tuple `u : Fin r → Fin n × Fin n`
viewed as a `2r`-tuple `Fin r × Bool → Fin n`. -/
private def edgeEndpoint {n r : ℕ} (u : Fin r → Fin n × Fin n) (p : Fin r × Bool) : Fin n :=
  if p.2 then (u p.1).2 else (u p.1).1

private def edgeVertCount {n r : ℕ} (u : Fin r → Fin n × Fin n) (x : Fin n) : ℕ :=
  (Finset.univ.filter (fun p : Fin r × Bool => edgeEndpoint u p = x)).card

private theorem edgeVertCount_le {n r : ℕ} (u : Fin r → Fin n × Fin n)
    (hnoloop : ∀ e : Fin r, (u e).1 ≠ (u e).2) (x : Fin n) :
    edgeVertCount u x ≤ r := by
  unfold edgeVertCount
  have hinj : Set.InjOn Prod.fst (Finset.univ.filter (fun p : Fin r × Bool => edgeEndpoint u p = x) : Set (Fin r × Bool)) := by
    rintro ⟨e1, b1⟩ h1 ⟨e2, b2⟩ h2 heq
    dsimp only at heq; subst heq
    have h1' : edgeEndpoint u (e1, b1) = x := (Finset.mem_filter.mp h1).2
    have h2' : edgeEndpoint u (e1, b2) = x := (Finset.mem_filter.mp h2).2
    cases b1 <;> cases b2
    · rfl
    · exact absurd (h1'.trans h2'.symm) (hnoloop e1)
    · exact absurd (h2'.trans h1'.symm) (hnoloop e1)
    · rfl
  have hle := Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) hinj
  simpa using hle

private theorem sum_edgeVertCount {n r : ℕ} (u : Fin r → Fin n × Fin n) :
    ∑ x : Fin n, edgeVertCount u x = 2 * r := by
  unfold edgeVertCount
  have h := Finset.card_eq_sum_card_fiberwise (f := edgeEndpoint u) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  simpa [Fintype.card_prod, Fintype.card_bool, mul_comm] using h.symm

private def mkEdge {n : ℕ} (x y : Fin n) (dir : Bool) : Fin n × Fin n :=
  if dir then (x, y) else (y, x)

private def fin4Succ (k : Fin 3) : Fin 4 :=
  match k with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3

private def loEdge4 (ed : Fin 3) : Fin 4 :=
  match ed with
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1

private def hiEdge4 (ed : Fin 3) : Fin 4 :=
  match ed with
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 2

private theorem fin4Succ_ne_zero (k : Fin 3) : fin4Succ k ≠ 0 := by
  fin_cases k <;> decide

private theorem fin4Succ_inj {k1 k2 : Fin 3} (h : fin4Succ k1 = fin4Succ k2) : k1 = k2 := by
  fin_cases k1 <;> fin_cases k2 <;> simp [fin4Succ] at h ⊢

private theorem loEdge4_ne_zero (ed : Fin 3) : loEdge4 ed ≠ 0 := by
  fin_cases ed <;> decide

private theorem loEdge4_ne_succ (ed : Fin 3) : loEdge4 ed ≠ fin4Succ ed := by
  fin_cases ed <;> decide

private theorem hiEdge4_ne_zero (ed : Fin 3) : hiEdge4 ed ≠ 0 := by
  fin_cases ed <;> decide

private theorem hiEdge4_ne_succ (ed : Fin 3) : hiEdge4 ed ≠ fin4Succ ed := by
  fin_cases ed <;> decide

private theorem fin4_eq_hiEdge4 {ed : Fin 3} {e : Fin 4}
    (h0 : e ≠ 0) (hs : e ≠ fin4Succ ed) (hl : e ≠ loEdge4 ed) : e = hiEdge4 ed := by
  fin_cases ed <;> fin_cases e <;> simp [fin4Succ, loEdge4, hiEdge4] at h0 hs hl ⊢

private theorem fin4_exists_pred {e : Fin 4} (h0 : e ≠ 0) : ∃ k : Fin 3, e = fin4Succ k := by
  fin_cases e
  · exact absurd rfl h0
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private theorem fin3_exists_third {ea eb : Fin 3} (h : ea ≠ eb) :
    ∃ ec : Fin 3, ec ≠ ea ∧ ec ≠ eb := by
  fin_cases ea <;> fin_cases eb <;> try (exfalso; exact h rfl)
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩

private theorem fin3_exhaust {ea eb ec : Fin 3} (hab : ea ≠ eb) (hac : ec ≠ ea) (hbc : ec ≠ eb)
    (k : Fin 3) : k = ea ∨ k = eb ∨ k = ec := by
  fin_cases ea <;> fin_cases eb <;> fin_cases ec <;> fin_cases k <;>
    simp at hab hac hbc ⊢

private theorem sum_fin4_eq_zero_plus_succ (f : Fin 4 → ℕ) :
    ∑ e : Fin 4, f e = f 0 + ∑ k : Fin 3, f (fin4Succ k) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_three]
  dsimp only [fin4Succ]
  omega

private theorem edgeVertCount_eq_sum_pairs {n r : ℕ} (u : Fin r → Fin n × Fin n) (x : Fin n) :
    edgeVertCount u x =
      ∑ e : Fin r, ((if (u e).1 = x then 1 else 0) + (if (u e).2 = x then 1 else 0)) := by
  unfold edgeVertCount
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool, add_comm]
  rfl

private theorem mkEdge_ne {n : ℕ} {x y : Fin n} (h : x ≠ y) (dir : Bool) :
    (mkEdge x y dir).1 ≠ (mkEdge x y dir).2 := by
  cases dir <;> simp [mkEdge, h, h.symm]

private theorem pairCount_mkEdge {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (dir : Bool) (x : Fin n) :
    (if (mkEdge p q dir).1 = x then 1 else 0) + (if (mkEdge p q dir).2 = x then 1 else 0) =
      (if x = p then 1 else 0) + (if x = q then 1 else 0) := by
  cases dir <;> simp only [mkEdge, ↓reduceIte, Bool.false_eq_true] <;>
  · by_cases hxp : x = p
    · subst hxp; simp only [hpq, hpq.symm, ↓reduceIte]; try omega
    · by_cases hxq : x = q
      · subst hxq; simp only [hxp, hpq, ↓reduceIte]; try omega
      · have hpx : p ≠ x := Ne.symm hxp
        have hqx : q ≠ x := Ne.symm hxq
        simp only [hxp, hxq, hpx, hqx, ↓reduceIte]

/-- 2-edge evaluation: `∑_{e0, e1} A_{e0} A_{e1} ∏ x, μ(count x) = 2 * (4X)^2 * s`. -/
private theorem edge2_poly_sum {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0) :
    ∑ u : Fin 2 → Fin n × Fin n,
      (∏ e : Fin 2, C (A (u e).1 (u e).2)) * ∏ x : Fin n, muPoly (edgeVertCount u x) =
    C (2 * invS A) * (4 * X) ^ 2 := by
  -- Only u with no loops and no count=1 contribute
  have hterm_zero : ∀ u : Fin 2 → Fin n × Fin n,
      ¬ ((u 0).1 ≠ (u 0).2 ∧ ((u 1 = u 0) ∨ (u 1 = ((u 0).2, (u 0).1)))) →
      (∏ e : Fin 2, C (A (u e).1 (u e).2)) * ∏ x : Fin n, muPoly (edgeVertCount u x) = 0 := by
    intro u hnot
    by_cases h0 : (u 0).1 = (u 0).2
    · rw [Fin.prod_univ_two, h0, hdiag, map_zero, zero_mul, zero_mul]
    · by_cases h1 : (u 1).1 = (u 1).2
      · rw [Fin.prod_univ_two, h1, hdiag, map_zero, mul_zero, zero_mul]
      · -- Both edges are non-loops, yet u 1 ≠ u 0 and u 1 ≠ swap (u 0)
        -- So at least one vertex has edgeVertCount u x = 1!
        have hex1 : ∃ x : Fin n, edgeVertCount u x = 1 := by
          have hpair : ¬ ((u 1).1 ∈ ({(u 0).1, (u 0).2} : Finset (Fin n)) ∧
              (u 1).2 ∈ ({(u 0).1, (u 0).2} : Finset (Fin n))) := by
            intro ⟨ha, hb⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with ha | ha <;> rcases hb with hb | hb
            · exact h1 (ha.trans hb.symm)
            · exact hnot ⟨h0, Or.inl (Prod.ext ha hb)⟩
            · exact hnot ⟨h0, Or.inr (Prod.ext ha hb)⟩
            · exact h1 (ha.trans hb.symm)
          -- Pick an endpoint of u 1 outside {(u 0).1, (u 0).2}
          have hmem : ((u 1).1 ≠ (u 0).1 ∧ (u 1).1 ≠ (u 0).2) ∨
              ((u 1).2 ≠ (u 0).1 ∧ (u 1).2 ≠ (u 0).2) := by
            by_contra hc; push_neg at hc
            apply hpair; constructor <;> simp only [Finset.mem_insert, Finset.mem_singleton]
            · by_cases h' : (u 1).1 = (u 0).1
              · left; exact h'
              · right; exact hc.1 h'
            · by_cases h' : (u 1).2 = (u 0).1
              · left; exact h'
              · right; exact hc.2 h'
          rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · refine ⟨(u 1).1, ?_⟩
            rw [edgeVertCount_eq_sum_pairs, Fin.sum_univ_two,
              if_neg ha.symm, if_neg hb.symm, if_pos rfl, if_neg (Ne.symm h1)]
          · refine ⟨(u 1).2, ?_⟩
            rw [edgeVertCount_eq_sum_pairs, Fin.sum_univ_two,
              if_neg ha.symm, if_neg hb.symm, if_neg h1, if_pos rfl]
        obtain ⟨x, hx⟩ := hex1
        have hprod0 : ∏ y : Fin n, muPoly (edgeVertCount u y) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ x) (by rw [hx]; rfl)
        rw [hprod0, mul_zero]
  -- Evaluate the sum over the surviving u: indexed by (i, j) with i ≠ j and b : Bool
  let S_ok : Finset (Fin 2 → Fin n × Fin n) :=
    Finset.univ.filter fun u => (u 0).1 ≠ (u 0).2 ∧ (u 1 = u 0 ∨ u 1 = ((u 0).2, (u 0).1))
  have hfilt : ∑ u : Fin 2 → Fin n × Fin n,
      (∏ e : Fin 2, C (A (u e).1 (u e).2)) * ∏ x : Fin n, muPoly (edgeVertCount u x) =
      ∑ u ∈ S_ok,
        (∏ e : Fin 2, C (A (u e).1 (u e).2)) * ∏ x : Fin n, muPoly (edgeVertCount u x) := by
    rw [← Finset.sum_subset (Finset.subset_univ S_ok)]
    intro u _ hu
    exact hterm_zero u (by simpa [S_ok] using hu)
  rw [hfilt]
  -- Bijection between (Fin n × Fin n).filter (i ≠ j) × Bool and S_ok
  let idxSet : Finset ((Fin n × Fin n) × Bool) :=
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2) ×ˢ (Finset.univ : Finset Bool)
  let mkU : (Fin n × Fin n) × Bool → (Fin 2 → Fin n × Fin n) := fun ⟨p, b⟩ e =>
    if e = 0 then p else if b then p else (p.2, p.1)
  have hbij : ∑ u ∈ S_ok,
      (∏ e : Fin 2, C (A (u e).1 (u e).2)) * ∏ x : Fin n, muPoly (edgeVertCount u x) =
      ∑ t ∈ idxSet, C ((A t.1.1 t.1.2) ^ 2) * (4 * X) ^ 2 := by
    symm
    refine Finset.sum_bij (fun t _ => mkU t) ?_ ?_ ?_ ?_
    · intro ⟨⟨i, j⟩, b⟩ ht
      simp only [idxSet, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [S_ok, Finset.mem_filter, Finset.mem_univ, true_and, mkU]
      cases b <;> simp [ht.1]
    · intro ⟨p1, b1⟩ h1 ⟨p2, b2⟩ h2 heq
      simp only [idxSet, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      have hp : p1 = p2 := by simpa [mkU] using congrFun heq 0
      subst hp
      have hb : b1 = b2 := by
        have h1' := congrFun heq 1
        cases b1 <;> cases b2 <;> simp [mkU] at h1' ⊢
        · exact absurd (congrArg Prod.fst h1') h1.1.symm
        · exact absurd (congrArg Prod.fst h1') h1.1
      rw [hb]
    · intro u hu
      simp only [S_ok, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu.2 with h1 | h1
      · refine ⟨⟨u 0, true⟩, ?_, ?_⟩
        · simp [idxSet, hu.1]
        · funext e; fin_cases e <;> simp [mkU, h1]
      · refine ⟨⟨u 0, false⟩, ?_, ?_⟩
        · simp [idxSet, hu.1]
        · funext e; fin_cases e <;> simp [mkU, h1]
    · intro ⟨⟨i, j⟩, b⟩ ht
      simp only [idxSet, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hij : i ≠ j := ht.1
      have hA : ∏ e : Fin 2, C (A (mkU ((i, j), b) e).1 (mkU ((i, j), b) e).2) =
          C ((A i j) ^ 2) := by
        rw [Fin.prod_univ_two]
        cases b <;> simp [mkU, hsym j i, sq]
      have hmu : ∏ x : Fin n, muPoly (edgeVertCount (mkU ((i, j), b)) x) = (4 * X) ^ 2 := by
        have hcnt_eq : ∀ x : Fin n, edgeVertCount (mkU ((i, j), b)) x =
            if x = i ∨ x = j then 2 else 0 := by
          intro x
          rw [edgeVertCount_eq_sum_pairs, Fin.sum_univ_two]
          dsimp only [mkU]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
          have h0 := pairCount_mkEdge hij true x
          have h1 := pairCount_mkEdge hij b x
          simp only [mkEdge, ↓reduceIte] at h0
          rw [h0]; change ((if x = i then 1 else 0) + if x = j then 1 else 0) +
            ((if (mkEdge i j b).1 = x then 1 else 0) + if (mkEdge i j b).2 = x then 1 else 0) = _
          rw [h1]
          by_cases hxi : x = i
          · subst hxi; rw [if_pos rfl, if_neg hij, if_pos (Or.inl rfl)]
          · by_cases hxj : x = j
            · subst hxj; rw [if_neg hxi, if_pos rfl, if_pos (Or.inr rfl)]
            · rw [if_neg hxi, if_neg hxj, if_neg (by tauto)]
        have hprod : ∏ x : Fin n, muPoly (edgeVertCount (mkU ((i, j), b)) x) =
            ∏ x ∈ ({i, j} : Finset (Fin n)), (4 * X) := by
          rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))]
          · refine Finset.prod_congr rfl fun x hx => ?_
            rw [hcnt_eq x, if_pos (by simpa using hx)]; rfl
          · intro x _ hx
            rw [hcnt_eq x, if_neg (by simpa using hx)]; rfl
        rw [hprod, Finset.prod_pair hij, sq]
      rw [hA, hmu]
  rw [hbij, ← Finset.sum_mul, Finset.sum_product]
  have hsumA : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
      ∑ _b : Bool, C ((A p.1 p.2) ^ 2) = C (2 * invS A) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_ofNat, ← Finset.mul_sum, ← map_sum]
    rw [show (2 : ℝ[X]) = C 2 from (map_ofNat C 2).symm, ← map_mul]
    congr 1
    rw [show (2 : ℝ) * ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
        (A p.1 p.2) ^ 2 = 2 * invS A by
      congr 1
      unfold invS
      simp_rw [rowSq_eq_sum_sq hsym]
      rw [← Fintype.sum_prod_type', ← Finset.sum_subset (Finset.subset_univ _)]
      intro ⟨i, j⟩ _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      rw [hnot, hdiag, zero_pow (by norm_num)]]
  rw [hsumA]

/-! ### 4-Edge Weighted Sum Evaluation (Exact 5-Class Classification) -/

/-- Support set of vertices appearing in a 4-edge tuple `u : Fin 4 → Fin n × Fin n`. -/
private def edge4Verts {n : ℕ} (u : Fin 4 → Fin n × Fin n) : Finset (Fin n) :=
  Finset.univ.image (edgeEndpoint u)

private theorem mem_edge4Verts_iff_count_pos {n : ℕ} (u : Fin 4 → Fin n × Fin n) (x : Fin n) :
    x ∈ edge4Verts u ↔ 0 < edgeVertCount u x := by
  unfold edge4Verts edgeVertCount
  rw [Finset.card_pos, Finset.mem_image]
  constructor
  · rintro ⟨p, _, hp⟩; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  · rintro ⟨p, hp⟩; exact ⟨p, Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩

private theorem sum_edgeVertCount_verts {n : ℕ} (u : Fin 4 → Fin n × Fin n) :
    ∑ x ∈ edge4Verts u, edgeVertCount u x = 8 := by
  have h := sum_edgeVertCount u
  rw [← Finset.sum_subset (Finset.subset_univ (edge4Verts u))] at h
  · simpa using h
  · intro x _ hx
    have h0 := mt (mem_edge4Verts_iff_count_pos u x).mpr hx
    omega

private theorem prod_muPoly_eq_verts {n : ℕ} (u : Fin 4 → Fin n × Fin n) :
    ∏ x : Fin n, muPoly (edgeVertCount u x) = ∏ x ∈ edge4Verts u, muPoly (edgeVertCount u x) := by
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun x _ hx => ?_
  have h0 : edgeVertCount u x = 0 := by
    have := mt (mem_edge4Verts_iff_count_pos u x).mpr hx; omega
  rw [h0]; rfl

/-- Distinct-tuple invariant identities for `R - F`, `T`, `s^2 - 4R + 2F`, `U - 2R + F`. -/
private theorem sum_distinct3_sq_sq {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      (if a ≠ b ∧ a ≠ c ∧ b ≠ c then (A a b) ^ 2 * (A a c) ^ 2 else 0) = invR A - invF A := by
  unfold invR invF
  have h1 : ∀ a b c : Fin n,
      (if a ≠ b ∧ a ≠ c ∧ b ≠ c then (A a b) ^ 2 * (A a c) ^ 2 else 0) =
      (A a b) ^ 2 * (A a c) ^ 2 - (if b = c then (A a b) ^ 4 else 0) := by
    intro a b c
    by_cases hbc : b = c
    · subst hbc; simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]; ring
    · by_cases hab : a = b
      · subst hab; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, hdiag,
          zero_pow (by norm_num : 2 ≠ 0), zero_mul, hbc, sub_zero]
      · by_cases hac : a = c
        · subst hac; simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte, hdiag,
            zero_pow (by norm_num : 2 ≠ 0), mul_zero, hbc, sub_zero]
        · simp only [hab, hac, hbc, ne_eq, not_false_eq_true, and_self, ↓reduceIte, sub_zero]
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    if_pos (Finset.mem_univ _)]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, ← rowSq_eq_sum_sq hsym, sq]

private theorem sum_distinct3_tri {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      (if a ≠ b ∧ a ≠ c ∧ b ≠ c then (A a b) ^ 2 * A a c * A b c else 0) = invT A := by
  unfold invT matB
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · rw [if_pos h, hsym b c]; ring
  · rw [if_neg h]
    by_cases hab : a = b
    · subst hab; simp [hdiag]
    · by_cases hac : a = c
      · subst hac; simp [hdiag]
      · have hbc : b = c := by by_contra hne; exact h ⟨hab, hac, hne⟩
        subst hbc; simp [hdiag]

private theorem sum_distinct4_double {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      (if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then (A a b) ^ 2 * (A c d) ^ 2 else 0) =
    (invS A) ^ 2 - 4 * invR A + 2 * invF A := by
  -- For fixed a ≠ b, sum over c, d distinct from a, b and each other:
  -- ∑_{c, d ∉ {a, b}} A_{cd}^2 = s - 2 r_a - 2 r_b + 2 A_{ab}^2
  have hinner : ∀ a b : Fin n, a ≠ b →
      ∑ c : Fin n, ∑ d : Fin n,
        (if a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then (A c d) ^ 2 else 0) =
      invS A - 2 * rowSq A a - 2 * rowSq A b + 2 * (A a b) ^ 2 := by
    intro a b hab
    have hsplit : ∀ c d : Fin n,
        (if a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then (A c d) ^ 2 else 0) =
        (A c d) ^ 2 -
        (if c = a then (A c d) ^ 2 else 0) - (if d = a then (A c d) ^ 2 else 0) -
        (if c = b then (A c d) ^ 2 else 0) - (if d = b then (A c d) ^ 2 else 0) +
        (if c = a ∧ d = b then (A c d) ^ 2 else 0) +
        (if c = b ∧ d = a then (A c d) ^ 2 else 0) := by
      intro c d
      by_cases hcd : c = d
      · subst hcd; simp only [hdiag, zero_pow (by norm_num : 2 ≠ 0), ite_self]; ring
      · by_cases hca : c = a
        · subst hca
          have hcb : c ≠ b := hab
          have hda : d ≠ c := Ne.symm hcd
          by_cases hdb : d = b
          · subst hdb
            have h1 : ¬ (c ≠ c ∧ c ≠ d ∧ d ≠ c ∧ d ≠ d ∧ c ≠ d) := fun ⟨h, _⟩ => h rfl
            rw [if_neg h1, if_pos rfl, if_neg hda, if_neg hcb, if_pos rfl,
              if_pos ⟨rfl, rfl⟩, if_neg (fun ⟨h, _⟩ => hcb h)]; ring
          · have h1 : ¬ (c ≠ c ∧ c ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := fun ⟨h, _⟩ => h rfl
            rw [if_neg h1, if_pos rfl, if_neg hda, if_neg hcb, if_neg hdb,
              if_neg (fun ⟨_, h⟩ => hdb h), if_neg (fun ⟨h, _⟩ => hcb h)]; ring
        · by_cases hcb : c = b
          · subst hcb
            have hdb : d ≠ c := Ne.symm hcd
            by_cases hda : d = a
            · subst hda
              have h1 : ¬ (d ≠ c ∧ d ≠ d ∧ c ≠ c ∧ c ≠ d ∧ c ≠ d) := fun ⟨_, h, _⟩ => h rfl
              rw [if_neg h1, if_neg hca, if_pos rfl, if_pos rfl, if_neg hdb,
                if_neg (fun ⟨h, _⟩ => hca h), if_pos ⟨rfl, rfl⟩]; ring
            · have h1 : ¬ (a ≠ c ∧ a ≠ d ∧ c ≠ c ∧ c ≠ d ∧ c ≠ d) := fun ⟨_, _, h, _⟩ => h rfl
              rw [if_neg h1, if_neg hca, if_neg hda, if_pos rfl, if_neg hdb,
                if_neg (fun ⟨h, _⟩ => hca h), if_neg (fun ⟨_, h⟩ => hda h)]; ring
          · by_cases hda : d = a
            · subst hda
              have hdb : d ≠ b := hab
              have h1 : ¬ (d ≠ c ∧ d ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := fun ⟨_, h, _⟩ => h rfl
              rw [if_neg h1, if_neg hca, if_pos rfl, if_neg hcb, if_neg hdb,
                if_neg (fun ⟨h, _⟩ => hca h), if_neg (fun ⟨h, _⟩ => hcb h)]; ring
            · by_cases hdb : d = b
              · subst hdb
                have h1 : ¬ (a ≠ c ∧ a ≠ d ∧ d ≠ c ∧ d ≠ d ∧ c ≠ d) := fun ⟨_, _, _, h, _⟩ => h rfl
                rw [if_neg h1, if_neg hca, if_neg hda, if_neg hcb, if_pos rfl,
                  if_neg (fun ⟨h, _⟩ => hca h), if_neg (fun ⟨h, _⟩ => hcb h)]; ring
              · have h1 : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d :=
                  ⟨Ne.symm hca, Ne.symm hda, Ne.symm hcb, Ne.symm hdb, hcd⟩
                rw [if_pos h1, if_neg hca, if_neg hda, if_neg hcb, if_neg hdb,
                  if_neg (fun ⟨h, _⟩ => hca h), if_neg (fun ⟨h, _⟩ => hcb h)]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : ∑ c : Fin n, ∑ d : Fin n, (A c d) ^ 2 = invS A := by
      unfold invS; refine Finset.sum_congr rfl fun c _ => (rowSq_eq_sum_sq hsym c).symm
    have hs2 : ∑ c : Fin n, ∑ d : Fin n, (if c = a then (A c d) ^ 2 else 0) = rowSq A a := by
      have ht : ∀ c : Fin n, (∑ d : Fin n, if c = a then (A c d) ^ 2 else 0) =
          if c = a then rowSq A a else 0 := by
        intro c; by_cases h : c = a
        · subst h; simp [rowSq_eq_sum_sq hsym]
        · simp [h]
      simp_rw [ht, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    have hs3 : ∑ c : Fin n, ∑ d : Fin n, (if d = a then (A c d) ^ 2 else 0) = rowSq A a := by
      simp_rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), hsym _ a]
      exact (rowSq_eq_sum_sq hsym a).symm
    have hs4 : ∑ c : Fin n, ∑ d : Fin n, (if c = b then (A c d) ^ 2 else 0) = rowSq A b := by
      have ht : ∀ c : Fin n, (∑ d : Fin n, if c = b then (A c d) ^ 2 else 0) =
          if c = b then rowSq A b else 0 := by
        intro c; by_cases h : c = b
        · subst h; simp [rowSq_eq_sum_sq hsym]
        · simp [h]
      simp_rw [ht, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    have hs5 : ∑ c : Fin n, ∑ d : Fin n, (if d = b then (A c d) ^ 2 else 0) = rowSq A b := by
      simp_rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), hsym _ b]
      exact (rowSq_eq_sum_sq hsym b).symm
    have hs6 : ∑ c : Fin n, ∑ d : Fin n, (if c = a ∧ d = b then (A c d) ^ 2 else 0) = (A a b) ^ 2 := by
      have ht : ∀ c : Fin n, (∑ d : Fin n, if c = a ∧ d = b then (A c d) ^ 2 else 0) =
          if c = a then (A a b) ^ 2 else 0 := by
        intro c; by_cases h : c = a
        · subst h; simp
        · simp [h]
      simp_rw [ht, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    have hs7 : ∑ c : Fin n, ∑ d : Fin n, (if c = b ∧ d = a then (A c d) ^ 2 else 0) = (A a b) ^ 2 := by
      have ht : ∀ c : Fin n, (∑ d : Fin n, if c = b ∧ d = a then (A c d) ^ 2 else 0) =
          if c = b then (A b a) ^ 2 else 0 := by
        intro c; by_cases h : c = b
        · subst h; simp
        · simp [h]
      simp_rw [ht, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), hsym b a]
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7]; ring
  have houter : ∀ a b : Fin n,
      (∑ c : Fin n, ∑ d : Fin n,
        if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then (A a b) ^ 2 * (A c d) ^ 2 else 0) =
      (A a b) ^ 2 * (invS A - 2 * rowSq A a - 2 * rowSq A b + 2 * (A a b) ^ 2) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp [hdiag]
    · have hrew : ∀ c d : Fin n,
          (if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then (A a b) ^ 2 * (A c d) ^ 2 else 0) =
          (A a b) ^ 2 * (if a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then (A c d) ^ 2 else 0) := by
        intro c d; by_cases hc : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d <;> simp [hab, hc]
      simp_rw [hrew, ← Finset.mul_sum]
      rw [hinner a b hab]
  simp_rw [houter]
  have hexp : ∀ a b : Fin n,
      (A a b) ^ 2 * (invS A - 2 * rowSq A a - 2 * rowSq A b + 2 * (A a b) ^ 2) =
      invS A * (A a b) ^ 2 - 2 * (rowSq A a * (A a b) ^ 2) - 2 * (rowSq A b * (A a b) ^ 2) +
      2 * (A a b) ^ 4 := fun a b => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : ∑ a : Fin n, ∑ b : Fin n, invS A * (A a b) ^ 2 = (invS A) ^ 2 := by
    simp_rw [← Finset.mul_sum]
    have : ∑ a : Fin n, ∑ b : Fin n, (A a b) ^ 2 = invS A := by
      unfold invS; refine Finset.sum_congr rfl fun a _ => (rowSq_eq_sum_sq hsym a).symm
    rw [this, sq]
  have hs2 : ∑ a : Fin n, ∑ b : Fin n, 2 * (rowSq A a * (A a b) ^ 2) = 2 * invR A := by
    simp_rw [← Finset.mul_sum]; congr 1
    unfold invR; refine Finset.sum_congr rfl fun a _ => ?_
    rw [← rowSq_eq_sum_sq hsym a, sq]
  have hs3 : ∑ a : Fin n, ∑ b : Fin n, 2 * (rowSq A b * (A a b) ^ 2) = 2 * invR A := by
    simp_rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; unfold invR
    refine Finset.sum_congr rfl fun b _ => ?_
    simp_rw [hsym _ b]; rw [← Finset.mul_sum, ← rowSq_eq_sum_sq hsym b, sq]
  have hs4 : ∑ a : Fin n, ∑ b : Fin n, 2 * (A a b) ^ 4 = 2 * invF A := by
    simp_rw [← Finset.mul_sum]; rfl
  rw [hs1, hs2, hs3, hs4]; ring

private theorem sum_distinct4_cycle {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      (if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
       then A a b * A b c * A c d * A d a else 0) =
    invU A - 2 * invR A + invF A := by
  -- Notice ∑_{a,b,c,d} A_{ab} A_{bc} A_{cd} A_{da} = U; terms with adjacent equal vanish by hdiag.
  -- Remaining coincidences: a = c, b = d, or both!
  have hU : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      A a b * A b c * A c d * A d a = invU A := by
    unfold invU matB
    calc ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            A a b * A b c * A c d * A d a
        = ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
            (A a b * A b c) * (A a d * A d c) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun d _ => by rw [hsym d a, hsym c d]; ring
      _ = ∑ a : Fin n, ∑ c : Fin n,
            (∑ b : Fin n, A a b * A b c) * (∑ d : Fin n, A a d * A d c) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ a : Fin n, ∑ c : Fin n, (∑ b : Fin n, A a b * A b c) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  have hsplit : ∀ a b c d : Fin n,
      (if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
       then A a b * A b c * A c d * A d a else 0) =
      A a b * A b c * A c d * A d a -
      (if a = c then A a b * A b c * A c d * A d a else 0) -
      (if b = d then A a b * A b c * A c d * A d a else 0) +
      (if a = c ∧ b = d then A a b * A b c * A c d * A d a else 0) := by
    intro a b c d
    by_cases hab : a = b
    · subst hab; simp [hdiag]
    · by_cases hbc : b = c
      · subst hbc; simp [hdiag]
      · by_cases hcd : c = d
        · subst hcd; simp [hdiag]
        · by_cases hda : d = a
          · subst hda; simp [hdiag]
          · by_cases hac : a = c <;> by_cases hbd : b = d <;>
              simp [hab, hbc, hcd, Ne.symm hda, hac, hbd]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hac_sum : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      (if a = c then A a b * A b c * A c d * A d a else 0) = invR A := by
    have h1 : ∀ a b : Fin n,
        (∑ c : Fin n, ∑ d : Fin n, if a = c then A a b * A b c * A c d * A d a else 0) =
        (A a b) ^ 2 * rowSq A a := by
      intro a b
      have ht : ∀ c : Fin n,
          (∑ d : Fin n, if a = c then A a b * A b c * A c d * A d a else 0) =
          if a = c then (A a b) ^ 2 * rowSq A a else 0 := by
        intro c; by_cases h : a = c
        · subst h; simp only [↓reduceIte, rowSq_eq_sum_sq hsym, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by rw [hsym b a, hsym d a]; ring
        · simp [h]
      simp_rw [ht, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    simp_rw [h1, ← Finset.sum_mul]
    unfold invR; refine Finset.sum_congr rfl fun a _ => ?_
    rw [← rowSq_eq_sum_sq hsym a, sq]
  have hbd_sum : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      (if b = d then A a b * A b c * A c d * A d a else 0) = invR A := by
    have h1 : ∀ a b c : Fin n,
        (∑ d : Fin n, if b = d then A a b * A b c * A c d * A d a else 0) =
        (A b a) ^ 2 * (A b c) ^ 2 := by
      intro a b c
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), hsym a b, hsym c b]; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    unfold invR; refine Finset.sum_congr rfl fun b _ => ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← rowSq_eq_sum_sq hsym b, sq]
  have hboth : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      (if a = c ∧ b = d then A a b * A b c * A c d * A d a else 0) = invF A := by
    have h1 : ∀ a b : Fin n,
        (∑ c : Fin n, ∑ d : Fin n, if a = c ∧ b = d then A a b * A b c * A c d * A d a else 0) =
        (A a b) ^ 4 := by
      intro a b
      have ht : ∀ c : Fin n,
          (∑ d : Fin n, if a = c ∧ b = d then A a b * A b c * A c d * A d a else 0) =
          if a = c then (A a b) ^ 4 else 0 := by
        intro c; by_cases h : a = c
        · subst h; simp only [true_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [hsym b a]; ring
        · simp [h]
      simp_rw [ht, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    simp_rw [h1]; rfl
  rw [hU, hac_sum, hbd_sum, hboth]; ring

/-! ### Counting Each of the 5 Classes of Valid 4-Edge Tuples -/

private def validEdge4 {n : ℕ} (u : Fin 4 → Fin n × Fin n) : Prop :=
  (∀ e : Fin 4, (u e).1 ≠ (u e).2) ∧ (∀ x : Fin n, edgeVertCount u x ≠ 1)

private theorem validEdge4_card_mem {n : ℕ} {u : Fin 4 → Fin n × Fin n} (hu : validEdge4 u) :
    (edge4Verts u).card = 2 ∨ (edge4Verts u).card = 3 ∨ (edge4Verts u).card = 4 := by
  have hsum := sum_edgeVertCount_verts u
  have hlo : 2 * (edge4Verts u).card ≤ 8 := by
    have : ∑ _x ∈ edge4Verts u, 2 ≤ ∑ x ∈ edge4Verts u, edgeVertCount u x := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hpos := (mem_edge4Verts_iff_count_pos u x).mp hx
      have hne1 := hu.2 x
      omega
    simpa [hsum, mul_comm] using this
  have hhi : 8 ≤ 4 * (edge4Verts u).card := by
    have : ∑ x ∈ edge4Verts u, edgeVertCount u x ≤ ∑ _x ∈ edge4Verts u, 4 :=
      Finset.sum_le_sum fun x _ => edgeVertCount_le u hu.1 x
    simpa [hsum, mul_comm] using this
  omega

/-- Class P2: `edge4Verts.card = 2`, contribution `8 * muPoly 4 ^ 2 * F`. -/
private theorem edge4_sum_P2 {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin 4 → Fin n × Fin n =>
        validEdge4 u ∧ (edge4Verts u).card = 2),
      (∏ e : Fin 4, C (A (u e).1 (u e).2)) * ∏ x : Fin n, muPoly (edgeVertCount u x) =
    C (8 * invF A) * (muPoly 4) ^ 2 := by
  let S2 := Finset.univ.filter (fun u : Fin 4 → Fin n × Fin n =>
    validEdge4 u ∧ (edge4Verts u).card = 2)
  -- Each u ∈ S2 has (u 0).1 ≠ (u 0).2 and for each e ∈ {1,2,3}, u e ∈ {(u 0), swap (u 0)}
  -- Parameterize directly by (a, b) with a ≠ b (which IS u 0!) and (b1, b2, b3 : Fin 3 → Bool)
  -- WAIT: u 0 = (a, b) ALREADY breaks the {a, b} symmetry with ZERO factor of 2!
  -- Count per ordered (a ≠ b): 2^3 = 8!!
  let idxSet : Finset ((Fin n × Fin n) × (Fin 3 → Bool)) :=
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2) ×ˢ Finset.univ
  let mkU : (Fin n × Fin n) × (Fin 3 → Bool) → (Fin 4 → Fin n × Fin n) := fun ⟨p, o⟩ e =>
    match e with
    | ⟨0, _⟩ => p
    | ⟨1, _⟩ => mkEdge p.1 p.2 (o 0)
    | ⟨2, _⟩ => mkEdge p.1 p.2 (o 1)
    | ⟨3, _⟩ => mkEdge p.1 p.2 (o 2)
  have hcnt_P2 : ∀ (a b : Fin n) (hab : a ≠ b) (o : Fin 3 → Bool) (x : Fin n),
      edgeVertCount (mkU ((a, b), o)) x = if x = a ∨ x = b then 4 else 0 := by
    intro a b hab o x
    rw [edgeVertCount_eq_sum_pairs, Fin.sum_univ_four]
    dsimp only [mkU]
    have h0 := pairCount_mkEdge hab true x
    simp only [mkEdge, ↓reduceIte] at h0
    rw [h0, pairCount_mkEdge hab (o 0) x, pairCount_mkEdge hab (o 1) x, pairCount_mkEdge hab (o 2) x]
    by_cases hxa : x = a
    · subst hxa; rw [if_pos rfl, if_neg hab, if_pos (Or.inl rfl)]
    · by_cases hxb : x = b
      · subst hxb; rw [if_neg hxa, if_pos rfl, if_pos (Or.inr rfl)]
      · rw [if_neg hxa, if_neg hxb, if_neg (by tauto)]
  have hbij : ∑ u ∈ S2,
      (∏ e : Fin 4, C (A (u e).1 (u e).2)) * ∏ x : Fin n, muPoly (edgeVertCount u x) =
      ∑ t ∈ idxSet, C ((A t.1.1 t.1.2) ^ 4) * (muPoly 4) ^ 2 := by
    symm
    refine Finset.sum_bij (fun t _ => mkU t) ?_ ?_ ?_ ?_
    · intro ⟨⟨a, b⟩, o⟩ ht
      simp only [idxSet, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hab : a ≠ b := ht.1
      have hv : edge4Verts (mkU ((a, b), o)) = {a, b} := by
        ext x; rw [mem_edge4Verts_iff_count_pos, hcnt_P2 a b hab o x]
        by_cases h : x = a ∨ x = b <;> simp [h]
      dsimp only [S2]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨?_, fun x => by rw [hcnt_P2 a b hab o x]; split_ifs <;> omega⟩, ?_⟩
      · intro e; fin_cases e
        · exact hab
        · exact mkEdge_ne hab (o 0)
        · exact mkEdge_ne hab (o 1)
        · exact mkEdge_ne hab (o 2)
      · rw [hv, Finset.card_pair hab]
    · intro ⟨p1, o1⟩ h1 ⟨p2, o2⟩ h2 heq
      simp only [idxSet, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      have hp : p1 = p2 := by simpa [mkU] using congrFun heq 0
      subst hp
      have ho : o1 = o2 := by
        funext i; fin_cases i
        · have h := congrFun heq 1
          cases hb1 : o1 0 <;> cases hb2 : o2 0 <;> simp [mkU, mkEdge, hb1, hb2] at h ⊢
          · exact absurd (congrArg Prod.fst h) h1.1.symm
          · exact absurd (congrArg Prod.fst h) h1.1
        · have h := congrFun heq 2
          cases hb1 : o1 1 <;> cases hb2 : o2 1 <;> simp [mkU, mkEdge, hb1, hb2] at h ⊢
          · exact absurd (congrArg Prod.fst h) h1.1.symm
          · exact absurd (congrArg Prod.fst h) h1.1
        · have h := congrFun heq 3
          cases hb1 : o1 2 <;> cases hb2 : o2 2 <;> simp [mkU, mkEdge, hb1, hb2] at h ⊢
          · exact absurd (congrArg Prod.fst h) h1.1.symm
          · exact absurd (congrArg Prod.fst h) h1.1
      rw [ho]
    · intro u hu
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨hval, hcard⟩
      have hab : (u 0).1 ≠ (u 0).2 := hval.1 0
      have hsub : ({(u 0).1, (u 0).2} : Finset (Fin n)) ⊆ edge4Verts u := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        unfold edge4Verts
        rcases hx with rfl | rfl
        · exact Finset.mem_image.mpr ⟨(0, false), Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨(0, true), Finset.mem_univ _, rfl⟩
      have hv : edge4Verts u = {(u 0).1, (u 0).2} :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hab])).symm
      have hedge : ∀ e : Fin 4, u e = u 0 ∨ u e = ((u 0).2, (u 0).1) := by
        intro e
        have h1 : (u e).1 ∈ edge4Verts u := Finset.mem_image.mpr ⟨(e, false), Finset.mem_univ _, rfl⟩
        have h2 : (u e).2 ∈ edge4Verts u := Finset.mem_image.mpr ⟨(e, true), Finset.mem_univ _, rfl⟩
        rw [hv] at h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) (hval.1 e)
        · left; exact Prod.ext h1 h2
        · right; exact Prod.ext h1 h2
        · exact absurd (h1.trans h2.symm) (hval.1 e)
      let o : Fin 3 → Bool := fun i => decide (u (fin4Succ i) = u 0)
      have hne_swap : ((u 0).2, (u 0).1) ≠ u 0 := fun h => hab (congrArg Prod.fst h).symm
      refine ⟨⟨u 0, o⟩, ?_, ?_⟩
      · simp [idxSet, hab]
      · funext e; fin_cases e
        · rfl
        · dsimp only [mkU, mkEdge, o, fin4Succ]
          rcases hedge 1 with h | h <;> simp [h, hne_swap]
        · dsimp only [mkU, mkEdge, o, fin4Succ]
          rcases hedge 2 with h | h <;> simp [h, hne_swap]
        · dsimp only [mkU, mkEdge, o, fin4Succ]
          rcases hedge 3 with h | h <;> simp [h, hne_swap]
    · intro ⟨⟨a, b⟩, o⟩ ht
      simp only [idxSet, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hab : a ≠ b := ht.1
      have hA : ∏ e : Fin 4, C (A (mkU ((a, b), o) e).1 (mkU ((a, b), o) e).2) =
          C ((A a b) ^ 4) := by
        rw [Fin.prod_univ_four]
        have hmk : ∀ dir, A (mkEdge a b dir).1 (mkEdge a b dir).2 = A a b := fun dir => by
          cases dir <;> simp [mkEdge, hsym b a]
        dsimp only [mkU]
        simp only [hmk, ← map_mul]; congr 1; ring
      have hmu : ∏ x : Fin n, muPoly (edgeVertCount (mkU ((a, b), o)) x) = (muPoly 4) ^ 2 := by
        have hprod : ∏ x : Fin n, muPoly (edgeVertCount (mkU ((a, b), o)) x) =
            ∏ x ∈ ({a, b} : Finset (Fin n)), muPoly 4 := by
          rw [← Finset.prod_subset (Finset.subset_univ ({a, b} : Finset (Fin n)))]
          · refine Finset.prod_congr rfl fun x hx => ?_
            rw [hcnt_P2 a b hab o x, if_pos (by simpa using hx)]
          · intro x _ hx
            rw [hcnt_P2 a b hab o x, if_neg (by simpa using hx)]; rfl
        rw [hprod, Finset.prod_pair hab, sq]
      rw [hA, hmu]
  rw [hbij, ← Finset.sum_mul, Finset.sum_product]
  have hsum : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
      ∑ _o : Fin 3 → Bool, C ((A p.1 p.2) ^ 4) = C (8 * invF A) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum, ← map_sum]
    rw [show ((2 : ℝ[X]) ^ 3) = C 8 by rw [map_ofNat]; norm_num, ← map_mul]
    congr 1
    rw [show (8 : ℝ) * ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
        (A p.1 p.2) ^ 4 = 8 * invF A by
      congr 1; unfold invF
      rw [← Fintype.sum_prod_type', ← Finset.sum_subset (Finset.subset_univ _)]
      intro ⟨i, j⟩ _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      rw [hnot, hdiag, zero_pow (by norm_num)]]
  rw [hsum]

/-- Class P422: `edge4Verts.card = 3` and some vertex has count `4`, contribution
`48 * (muPoly 4 * muPoly 2 ^ 2) * (R - F)`. -/
private theorem edge4_sum_P422 {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin 4 → Fin n × Fin n =>
        validEdge4 u ∧ (edge4Verts u).card = 3 ∧ ∃ a, edgeVertCount u a = 4),
      (∏ e : Fin 4, C (A (u e).1 (u e).2)) * ∏ x : Fin n, muPoly (edgeVertCount u x) =
    C (48 * (invR A - invF A)) * (muPoly 4 * (muPoly 2) ^ 2) := by
  let S422 := Finset.univ.filter (fun u : Fin 4 → Fin n × Fin n =>
    validEdge4 u ∧ (edge4Verts u).card = 3 ∧ ∃ a, edgeVertCount u a = 4)
  -- Break {b, c} symmetry cleanly using edge 0!
  -- In every u ∈ S422, there is a UNIQUE vertex a with count 4, and edge 0 MUST touch a!
  -- Let b be the OTHER endpoint of edge 0, and c be the 3rd vertex (both have count 2).
  -- Then u 0 is either (a, b) or (b, a) (orientation o0 : Bool),
  -- EXACTLY ONE of edges {1,2,3} connects {a, b} (choice e_b : Fin 3, orientation o1 : Bool),
  -- and the other 2 edges connect {a, c} (orientations o2, o3 : Bool).
  -- Count per ordered distinct (a, b, c): 2 * 3 * 2 * 2 * 2 = 48!! ZERO symmetry division!!
  let triSet : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  let cfgSet : Finset (Fin 3 × (Fin 4 → Bool)) := Finset.univ
  let mkU : (Fin n × Fin n × Fin n) × (Fin 3 × (Fin 4 → Bool)) → (Fin 4 → Fin n × Fin n) :=
    fun ⟨⟨a, b, c⟩, ⟨eb, o⟩⟩ e =>
      if e = 0 then mkEdge a b (o 0)
      else if e = fin4Succ eb then mkEdge a b (o e)
      else mkEdge a c (o e)
  have hcnt_422 : ∀ (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (eb : Fin 3) (o : Fin 4 → Bool) (x : Fin n),
      edgeVertCount (mkU ((a, b, c), (eb, o))) x =
        if x = a then 4 else if x = b ∨ x = c then 2 else 0 := by
    intro a b c hab hac hbc eb o x
    rw [edgeVertCount_eq_sum_pairs, Fin.sum_univ_four]
    fin_cases eb <;>
    · dsimp only [mkU, fin4Succ]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte,
        pairCount_mkEdge hab, pairCount_mkEdge hac]
      by_cases hxa : x = a
      · subst hxa; simp only [hab, hac, ↓reduceIte]
      · by_cases hxb : x = b
        · subst hxb; simp only [hxa, hbc, ↓reduceIte, true_or]
        · by_cases hxc : x = c
          · subst hxc; simp only [hxa, hxb, ↓reduceIte, or_true]
          · simp only [hxa, hxb, hxc, or_self, ↓reduceIte]
  have hbij : ∑ u ∈ S422,
      (∏ e : Fin 4, C (A (u e).1 (u e).2)) * ∏ x : Fin n, muPoly (edgeVertCount u x) =
      ∑ p ∈ triSet ×ˢ cfgSet,
        C ((A p.1.1 p.1.2.1) ^ 2 * (A p.1.1 p.1.2.2) ^ 2) * (muPoly 4 * (muPoly 2) ^ 2) := by
    symm
    refine Finset.sum_bij (fun p _ => mkU p) ?_ ?_ ?_ ?_
    · intro ⟨⟨a, b, c⟩, ⟨eb, o⟩⟩ hp
      simp only [Finset.mem_product, triSet, cfgSet, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true] at hp
      rcases hp with ⟨hab, hac, hbc⟩
      have hv : edge4Verts (mkU ((a, b, c), (eb, o))) = {a, b, c} := by
        ext x; rw [mem_edge4Verts_iff_count_pos, hcnt_422 a b c hab hac hbc eb o x]
        by_cases hxa : x = a
        · subst hxa; simp
        · by_cases hxb : x = b
          · subst hxb; simp [hxa]
          · by_cases hxc : x = c
            · subst hxc; simp [hxa, hxb]
            · simp [hxa, hxb, hxc]
      dsimp only [S422]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨?_, fun x => by rw [hcnt_422 a b c hab hac hbc eb o x]; split_ifs <;> omega⟩,
        ?_, ⟨a, by rw [hcnt_422 a b c hab hac hbc eb o a, if_pos rfl]⟩⟩
      · intro e; fin_cases eb <;> fin_cases e <;>
          simp only [mkU, fin4Succ, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
          first | exact mkEdge_ne hab _ | exact mkEdge_ne hac _
      · rw [hv, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    · intro ⟨⟨a1, b1, c1⟩, ⟨eb1, o1⟩⟩ h1 ⟨⟨a2, b2, c2⟩, ⟨eb2, o2⟩⟩ h2 heq
      simp only [Finset.mem_product, triSet, cfgSet, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true] at h1 h2
      -- Deduce a1 = a2 from count = 4
      have ha : a1 = a2 := by
        have h := congrArg (fun u => edgeVertCount u a2) heq
        rw [hcnt_422 a1 b1 c1 h1.1 h1.2.1 h1.2.2 eb1 o1 a2,
          hcnt_422 a2 b2 c2 h2.1 h2.2.1 h2.2.2 eb2 o2 a2, if_pos rfl] at h
        by_contra hne
        rw [if_neg (Ne.symm hne)] at h; split_ifs at h <;> omega
      subst ha
      -- Deduce b1 = b2 and o1 0 = o2 0 from edge 0
      have he0 := congrFun heq 0
      dsimp only [mkU] at he0; simp only [↓reduceIte] at he0
      have hb_o0 : b1 = b2 ∧ o1 0 = o2 0 := by
        cases ho1 : o1 0 <;> cases ho2 : o2 0 <;>
          simp only [mkEdge, ho1, ho2, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at he0
        · exact ⟨he0.1, rfl⟩
        · exact absurd he0.1 h1.1.symm
        · exact absurd he0.1 h2.1
        · exact ⟨he0.2, rfl⟩
      rcases hb_o0 with ⟨hb, ho0⟩; subst hb
      -- Deduce c1 = c2 from count > 0 on c2
      have hc : c1 = c2 := by
        have h := congrArg (fun u => edgeVertCount u c2) heq
        have hL := hcnt_422 a1 b1 c1 h1.1 h1.2.1 h1.2.2 eb1 o1 c2
        have hR := hcnt_422 a1 b1 c2 h2.1 h2.2.1 h2.2.2 eb2 o2 c2
        rw [hL, hR] at h
        simp only [h2.2.1.symm, h2.2.2.symm, ↓reduceIte, or_true, false_or] at h
        by_contra hne
        have hne' : c2 ≠ c1 := Ne.symm hne
        simp only [hne', ↓reduceIte] at h
        exact absurd h (by decide)
      subst hc
      -- Deduce eb1 = eb2 by checking edge fin4Succ eb1
      have heb : eb1 = eb2 := by
        by_contra hne
        have he := congrFun heq (fin4Succ eb1)
        have hne' : fin4Succ eb1 ≠ fin4Succ eb2 := fun h => hne (fin4Succ_inj h)
        have hz : fin4Succ eb1 ≠ 0 := fin4Succ_ne_zero eb1
        dsimp only [mkU] at he
        rw [if_neg hz, if_pos rfl, if_neg hz, if_neg hne'] at he
        cases ho1 : o1 (fin4Succ eb1) <;> cases ho2 : o2 (fin4Succ eb1) <;>
          simp only [mkEdge, ho1, ho2, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at he
        · exact h1.2.2 he.1
        · exact h1.1 he.1.symm
        · exact h1.2.1 he.1
        · exact h1.2.2 he.2
      subst heb
      -- Deduce o1 = o2 edge by edge
      have ho : o1 = o2 := by
        funext e
        by_cases he0' : e = 0
        · subst he0'; exact ho0
        · have he := congrFun heq e
          dsimp only [mkU] at he; rw [if_neg he0', if_neg he0'] at he
          by_cases heb' : e = fin4Succ eb1
          · rw [if_pos heb', if_pos heb'] at he
            cases ho1 : o1 e <;> cases ho2 : o2 e <;>
              simp only [mkEdge, ho1, ho2, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at he ⊢
            · exact absurd he.1 h1.1.symm
            · exact absurd he.1 h1.1
          · rw [if_neg heb', if_neg heb'] at he
            cases ho1 : o1 e <;> cases ho2 : o2 e <;>
              simp only [mkEdge, ho1, ho2, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at he ⊢
            · exact absurd he.1 h1.2.1.symm
            · exact absurd he.1 h1.2.1
      rw [ho]
    · intro u hu
      simp only [S422, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨hval, hcard, a, ha4⟩
      -- Every edge e must contain a (since count a = 4 and no edge contains a twice)
      have ha_in_edge : ∀ e : Fin 4, (u e).1 = a ∨ (u e).2 = a := by
        intro e
        by_contra hnot; push_neg at hnot
        -- Then a can only occur in the other 3 edges, so count a ≤ 3, contradicting ha4!
        have hinj : Set.InjOn Prod.fst
            (Finset.univ.filter (fun p : Fin 4 × Bool => edgeEndpoint u p = a) : Set (Fin 4 × Bool)) := by
          rintro ⟨e1, b1⟩ h1 ⟨e2, b2⟩ h2 heq'
          dsimp only at heq'; subst heq'
          have h1' : edgeEndpoint u (e1, b1) = a := (Finset.mem_filter.mp h1).2
          have h2' : edgeEndpoint u (e1, b2) = a := (Finset.mem_filter.mp h2).2
          cases b1 <;> cases b2
          · rfl
          · exact absurd (h1'.trans h2'.symm) (hval.1 e1)
          · exact absurd (h2'.trans h1'.symm) (hval.1 e1)
          · rfl
        have hmaps : Set.MapsTo Prod.fst
            (Finset.univ.filter (fun p : Fin 4 × Bool => edgeEndpoint u p = a) : Set (Fin 4 × Bool))
            ((Finset.univ.erase e : Finset (Fin 4)) : Set (Fin 4)) := by
          rintro ⟨e1, b1⟩ h1
          have h1' : edgeEndpoint u (e1, b1) = a := (Finset.mem_filter.mp h1).2
          simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
          intro heq'; subst heq'
          cases b1 <;> simp [edgeEndpoint] at h1'
          · exact hnot.1 h1'
          · exact hnot.2 h1'
        have hle := Finset.card_le_card_of_injOn Prod.fst hmaps hinj
        rw [Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, Fintype.card_fin] at hle
        change edgeVertCount u a ≤ 3 at hle
        omega
      -- Other endpoint of each edge
      let oth : Fin 4 → Fin n := fun e => if (u e).1 = a then (u e).2 else (u e).1
      have hoth_ne : ∀ e : Fin 4, oth e ≠ a := by
        intro e; dsimp only [oth]
        split_ifs with h1
        · exact fun h2 => hval.1 e (h1.trans h2.symm)
        · rcases ha_in_edge e with h | h
          · exact absurd h h1
          · exact fun h2 => hval.1 e (h2.trans h.symm)
      have hedge_eq : ∀ e : Fin 4, u e = mkEdge a (oth e) (decide ((u e).1 = a)) := by
        intro e; dsimp only [oth, mkEdge]
        rcases ha_in_edge e with h1 | h2
        · simp only [h1, decide_true, ↓reduceIte]; exact Prod.ext h1 rfl
        · have h1 : (u e).1 ≠ a := fun h => hval.1 e (h.trans h2.symm)
          simp only [h1, decide_false, ↓reduceIte, Bool.false_eq_true]; exact Prod.ext rfl h2
      let b : Fin n := oth 0
      have hab : a ≠ b := (hoth_ne 0).symm
      have ha_mem : a ∈ edge4Verts u := (mem_edge4Verts_iff_count_pos u a).mpr (by omega)
      have hb_mem : b ∈ edge4Verts u := by
        unfold edge4Verts; dsimp only [b, oth]
        split_ifs
        · exact Finset.mem_image.mpr ⟨(0, true), Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨(0, false), Finset.mem_univ _, rfl⟩
      -- Third vertex c in (edge4Verts u).erase a |>.erase b
      have hrem_card : (((edge4Verts u).erase a).erase b).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb_mem⟩),
          Finset.card_erase_of_mem ha_mem, hcard]
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrem_card
      have hc_mem : c ∈ ((edge4Verts u).erase a).erase b := by rw [hc_eq]; exact Finset.mem_singleton_self c
      have hbc : b ≠ c := (Finset.mem_erase.mp hc_mem).1.symm
      have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).1.symm
      have hv_eq : edge4Verts u = {a, b, c} := by
        ext x
        by_cases hxa : x = a
        · subst hxa; simp [ha_mem]
        · by_cases hxb : x = b
          · subst hxb; simp [hb_mem]
          · simp only [Finset.mem_insert, Finset.mem_singleton, hxa, hxb, false_or]
            have hx_iff : x ∈ edge4Verts u ↔ x ∈ ((edge4Verts u).erase a).erase b := by
              simp [Finset.mem_erase, hxa, hxb]
            rw [hx_iff, hc_eq, Finset.mem_singleton]
      -- Counts of b and c are both 2 (since sum = 8, count a = 4, and both ≥ 2)
      have hsum8 := sum_edgeVertCount_verts u
      rw [hv_eq, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, ha4] at hsum8
      have hb_ge2 : 2 ≤ edgeVertCount u b := by
        have hp := (mem_edge4Verts_iff_count_pos u b).mp hb_mem
        have hn1 := hval.2 b; omega
      have hc_ge2 : 2 ≤ edgeVertCount u c := by
        have hp := (mem_edge4Verts_iff_count_pos u c).mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).2
        have hn1 := hval.2 c; omega
      have hb2 : edgeVertCount u b = 2 := by omega
      -- For every e, oth e ∈ {b, c}, and count of e with oth e = b is 2 (including e = 0)
      have hoth_mem : ∀ e : Fin 4, oth e = b ∨ oth e = c := by
        intro e
        have hm : oth e ∈ edge4Verts u := by
          unfold edge4Verts; dsimp only [oth]
          split_ifs
          · exact Finset.mem_image.mpr ⟨(e, true), Finset.mem_univ _, rfl⟩
          · exact Finset.mem_image.mpr ⟨(e, false), Finset.mem_univ _, rfl⟩
        rw [hv_eq] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd h (hoth_ne e)
        · left; exact h
        · right; exact h
      have hcnt_b : (Finset.univ.filter (fun e : Fin 4 => oth e = b)).card = 2 := by
        have hstep : ∀ e : Fin 4,
            (if edgeEndpoint u (e, false) = b then 1 else 0) +
            (if edgeEndpoint u (e, true) = b then 1 else 0) =
            if oth e = b then 1 else 0 := by
          intro e
          rw [show edgeEndpoint u (e, false) = (u e).1 from rfl,
            show edgeEndpoint u (e, true) = (u e).2 from rfl, hedge_eq e]
          cases decide ((u e).1 = a) <;> simp [mkEdge, hab]
        have heq_cnt : edgeVertCount u b = (Finset.univ.filter (fun e : Fin 4 => oth e = b)).card := by
          unfold edgeVertCount
          rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_bool, add_comm (if edgeEndpoint u (_, true) = b then 1 else 0), hstep]
        omega
      -- Pick the unique eb : Fin 3 such that oth (fin4Succ eb) = b
      have heb_card : (Finset.univ.filter (fun k : Fin 3 => oth (fin4Succ k) = b)).card = 1 := by
        have h0b : oth 0 = b := rfl
        have hsum4 : (Finset.univ.filter (fun e : Fin 4 => oth e = b)).card =
            1 + (Finset.univ.filter (fun k : Fin 3 => oth (fin4Succ k) = b)).card := by
          rw [Finset.card_filter, Finset.card_filter, sum_fin4_eq_zero_plus_succ, if_pos h0b]
        omega
      obtain ⟨eb, heb_eq⟩ := Finset.card_eq_one.mp heb_card
      have heb_mem : ∀ k : Fin 3, oth (fin4Succ k) = b ↔ k = eb := fun k => by
        have : k ∈ Finset.univ.filter (fun k : Fin 3 => oth (fin4Succ k) = b) ↔ k ∈ ({eb} : Finset (Fin 3)) := by
          rw [heb_eq]
        simpa using this
      let o : Fin 4 → Bool := fun e => decide ((u e).1 = a)
      refine ⟨⟨(a, b, c), (eb, o)⟩, ?_, ?_⟩
      · simp [triSet, cfgSet, hab, hac, hbc]
      · funext e; dsimp only [mkU]
        by_cases he0 : e = 0
        · subst he0; simp [o, b]; exact (hedge_eq 0).symm
        · rw [if_neg he0]
          obtain ⟨k, hek⟩ := fin4_exists_pred he0
          by_cases hkeb : k = eb
          · have h1 : e = fin4Succ eb := by rw [hek, hkeb]
            rw [if_pos h1]
            have hoth_b : oth e = b := by rw [hek]; exact (heb_mem k).mpr hkeb
            rw [← hoth_b]; exact (hedge_eq e).symm
          · have h1 : e ≠ fin4Succ eb := fun h => hkeb (fin4Succ_inj (hek.symm.trans h))
            rw [if_neg h1]
            have hoth_nb : oth e ≠ b := by rw [hek]; exact mt (heb_mem k).mp hkeb
            have hoth_c : oth e = c := (hoth_mem e).resolve_left hoth_nb
            rw [← hoth_c]; exact (hedge_eq e).symm
    · intro ⟨⟨a, b, c⟩, ⟨eb, o⟩⟩ hp
      simp only [Finset.mem_product, triSet, cfgSet, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true] at hp
      rcases hp with ⟨hab, hac, hbc⟩
      have hA : ∏ e : Fin 4, C (A (mkU ((a, b, c), (eb, o)) e).1 (mkU ((a, b, c), (eb, o)) e).2) =
          C ((A a b) ^ 2 * (A a c) ^ 2) := by
        rw [Fin.prod_univ_four]
        have hmk : ∀ y dir, A (mkEdge a y dir).1 (mkEdge a y dir).2 = A a y := by
          intro y dir; cases dir <;> simp [mkEdge, hsym y a]
        fin_cases eb <;>
        · dsimp only [mkU, fin4Succ]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, hmk, ← map_mul]
          congr 1; ring
      have hmu : ∏ x : Fin n, muPoly (edgeVertCount (mkU ((a, b, c), (eb, o))) x) =
          muPoly 4 * (muPoly 2) ^ 2 := by
        have hprod : ∏ x : Fin n, muPoly (edgeVertCount (mkU ((a, b, c), (eb, o))) x) =
            ∏ x ∈ ({a, b, c} : Finset (Fin n)), muPoly (if x = a then 4 else 2) := by
          rw [← Finset.prod_subset (Finset.subset_univ ({a, b, c} : Finset (Fin n)))]
          · refine Finset.prod_congr rfl fun x hx => ?_
            rw [hcnt_422 a b c hab hac hbc eb o x]
            by_cases hxa : x = a
            · simp [hxa]
            · have hbc' : x = b ∨ x = c := by simpa [hxa] using hx
              simp [hxa, hbc']
          · intro x _ hx
            have hne : x ≠ a ∧ ¬ (x = b ∨ x = c) := by simpa [not_or] using hx
            rw [hcnt_422 a b c hab hac hbc eb o x, if_neg hne.1, if_neg hne.2]; rfl
        rw [hprod, Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
        simp [hab.symm, hac.symm, sq]
      rw [hA, hmu]
  rw [hbij, ← Finset.sum_mul, Finset.sum_product]
  have hcfg : cfgSet.card = 48 := by
    dsimp only [cfgSet]
    simp [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hsum : ∑ t ∈ triSet, ∑ _cfg ∈ cfgSet, C ((A t.1 t.2.1) ^ 2 * (A t.1 t.2.2) ^ 2) =
      C (48 * (invR A - invF A)) := by
    simp only [Finset.sum_const, hcfg, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum, ← map_sum]
    rw [show (48 : ℝ[X]) = C 48 from (map_ofNat C 48).symm, ← map_mul]
    congr 1
    rw [show (48 : ℝ) * ∑ t ∈ triSet, (A t.1 t.2.1) ^ 2 * (A t.1 t.2.2) ^ 2 =
        48 * (invR A - invF A) by
      congr 1
      rw [← sum_distinct3_sq_sq hsym hdiag]
      dsimp only [triSet]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]]
  rw [hsum]

/-- Class P332: `edge4Verts.card = 3` and no vertex has count `4` (multiplicities `3, 3, 2`),
contribution `96 * (muPoly 3 ^ 2 * muPoly 2) * T`. -/
private theorem edge4_sum_P332 {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin 4 → Fin n × Fin n =>
        validEdge4 u ∧ (edge4Verts u).card = 3 ∧ ¬ ∃ a, edgeVertCount u a = 4),
      (∏ e : Fin 4, C (A (u e).1 (u e).2)) * ∏ x : Fin n, muPoly (edgeVertCount u x) =
    C (96 * invT A) * ((muPoly 3) ^ 2 * muPoly 2) := by
  let S332 := Finset.univ.filter (fun u : Fin 4 → Fin n × Fin n =>
    validEdge4 u ∧ (edge4Verts u).card = 3 ∧ ¬ ∃ a, edgeVertCount u a = 4)
  -- For u ∈ S332, there is a UNIQUE vertex c with count 2, and two vertices {a, b} with count 3.
  -- 2 edges connect {a, b}, 1 edge e_a connects {a, c}, 1 edge e_b connects {b, c} (e_a ≠ e_b).
  -- Break {a, b} symmetry cleanly by requiring e_a < e_b!
  -- WAIT: for ordered distinct (a, b, c) with NO restriction on e_a vs e_b:
  -- wait: if we let (a, b, c) be ORDERED distinct, and require e_a < e_b:
  -- e_a is the smaller of the two edges touching c, and a is the OTHER endpoint of e_a!
  -- e_b is the larger of the two edges touching c, and b is the OTHER endpoint of e_b!
  -- Count of pairs (e_a, e_b) with e_a < e_b in Fin 4 is 6!
  -- Orientations of all 4 edges: 2^4 = 16!
  -- Total per ordered distinct (a, b, c): 6 * 16 = 96!! ZERO SYMMETRY DIVISION!!
  let triSet : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  let pairSet : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p => p.1 < p.2
  let cfgSet : Finset ((Fin 4 × Fin 4) × (Fin 4 → Bool)) := pairSet ×ˢ Finset.univ
  let mkU : (Fin n × Fin n × Fin n) × ((Fin 4 × Fin 4) × (Fin 4 → Bool)) →
      (Fin 4 → Fin n × Fin n) :=
    fun ⟨⟨a, b, c⟩, ⟨⟨ea, eb⟩, o⟩⟩ e =>
      if e = ea then mkEdge a c (o e)
      else if e = eb then mkEdge b c (o e)
      else mkEdge a b (o e)
  have hcnt_mk : ∀ (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (ea eb : Fin 4) (heab : ea < eb) (o : Fin 4 → Bool) (x : Fin n),
      edgeVertCount (mkU ((a, b, c), ((ea, eb), o))) x =
        if x = c then 2 else if x = a ∨ x = b then 3 else 0 := by
    intro a b c hab hac hbc ea eb heab o x
    rw [edgeVertCount_eq_sum_pairs]
    have hsum : ∀ e : Fin 4,
        (if (mkU ((a, b, c), ((ea, eb), o)) e).1 = x then 1 else 0) +
        (if (mkU ((a, b, c), ((ea, eb), o)) e).2 = x then 1 else 0) =
        if e = ea then (if x = a then 1 else 0) + (if x = c then 1 else 0)
        else if e = eb then (if x = b then 1 else 0) + (if x = c then 1 else 0)
        else (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
      intro e
      by_cases hea : e = ea
      · have heq' : mkU ((a, b, c), ((ea, eb), o)) e = mkEdge a c (o e) := by
          dsimp only [mkU]; simp [hea]
        rw [heq', if_pos hea]; exact pairCount_mkEdge hac (o e) x
      · by_cases heb : e = eb
        · have heq' : mkU ((a, b, c), ((ea, eb), o)) e = mkEdge b c (o e) := by
            dsimp only [mkU]; rw [if_neg hea, if_pos heb]
          rw [heq', if_neg hea, if_pos heb]; exact pairCount_mkEdge hbc (o e) x
        · have heq' : mkU ((a, b, c), ((ea, eb), o)) e = mkEdge a b (o e) := by
            dsimp only [mkU]; rw [if_neg hea, if_neg heb]
          rw [heq', if_neg hea, if_neg heb]; exact pairCount_mkEdge hab (o e) x
    simp_rw [hsum]
    have hne : ea ≠ eb := ne_of_lt heab
    -- Use Fin.sum_univ_four after splitting x = c / x = a / x = b / other
    by_cases hxc : x = c
    · subst hxc; simp only [hac.symm, hbc.symm, ↓reduceIte, zero_add, add_zero]
      have hite : ∀ e : Fin 4,
          (if e = ea then 1 else if e = eb then 1 else 0) =
          (if e = ea then 1 else 0) + (if e = eb then 1 else 0) := by
        intro e; by_cases hea : e = ea
        · subst hea; simp only [hne, ↓reduceIte, add_zero]
        · by_cases heb : e = eb
          · subst heb; simp only [hea, ↓reduceIte, zero_add]
          · simp only [hea, heb, ↓reduceIte, add_zero]
      simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    · by_cases hxa : x = a
      · subst hxa; simp only [hxc, hab, ↓reduceIte, add_zero, zero_add, true_or]
        have hadd : (∑ e : Fin 4, (if e = ea then 1 else if e = eb then 0 else 1)) +
            (∑ e : Fin 4, if e = eb then 1 else 0) = 4 := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ e : Fin 4, (if e = ea then 1 else if e = eb then 0 else 1) +
              (if e = eb then 1 else 0) = 1 := by
            intro e; by_cases hea : e = ea
            · subst hea; simp only [hne, ↓reduceIte, add_zero]
            · by_cases heb : e = eb
              · subst heb; simp only [hea, ↓reduceIte, zero_add]
              · simp only [hea, heb, ↓reduceIte, add_zero]
          simp_rw [h1]; simp
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at hadd
        omega
      · by_cases hxb : x = b
        · subst hxb; simp only [hxc, hxa, ↓reduceIte, zero_add, add_zero, or_true]
          have hadd : (∑ e : Fin 4, (if e = ea then 0 else if e = eb then 1 else 1)) +
              (∑ e : Fin 4, if e = ea then 1 else 0) = 4 := by
            rw [← Finset.sum_add_distrib]
            have h1 : ∀ e : Fin 4, (if e = ea then 0 else if e = eb then 1 else 1) +
                (if e = ea then 1 else 0) = 1 := by
              intro e; by_cases hea : e = ea
              · subst hea; simp only [↓reduceIte, zero_add]
              · by_cases heb : e = eb
                · subst heb; simp only [hea, ↓reduceIte, add_zero]
                · simp only [hea, heb, ↓reduceIte, add_zero]
            simp_rw [h1]; simp
          rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at hadd
          omega
        · simp [hxc, hxa, hxb]
  have hbij : ∑ u ∈ S332,
      (∏ e : Fin 4, C (A (u e).1 (u e).2)) * ∏ x : Fin n, muPoly (edgeVertCount u x) =
      ∑ p ∈ triSet ×ˢ cfgSet,
        C ((A p.1.1 p.1.2.1) ^ 2 * A p.1.1 p.1.2.2 * A p.1.2.1 p.1.2.2) *
          ((muPoly 3) ^ 2 * muPoly 2) := by
    symm
    refine Finset.sum_bij (fun p _ => mkU p) ?_ ?_ ?_ ?_
    · intro ⟨⟨a, b, c⟩, ⟨⟨ea, eb⟩, o⟩⟩ hp
      simp only [Finset.mem_product, triSet, cfgSet, pairSet, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true] at hp
      rcases hp with ⟨⟨hab, hac, hbc⟩, heab⟩
      have hv : edge4Verts (mkU ((a, b, c), ((ea, eb), o))) = {a, b, c} := by
        ext x; rw [mem_edge4Verts_iff_count_pos, hcnt_mk a b c hab hac hbc ea eb heab o x]
        by_cases hxc : x = c
        · subst hxc; simp
        · by_cases hxa : x = a
          · subst hxa; simp [hxc]
          · by_cases hxb : x = b
            · subst hxb; simp [hxc, hxa]
            · simp [hxc, hxa, hxb]
      dsimp only [S332]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _,
        ⟨?_, fun x => by rw [hcnt_mk a b c hab hac hbc ea eb heab o x]; split_ifs <;> omega⟩,
        ?_, ?_⟩
      · intro e; dsimp only [mkU]
        split_ifs <;> cases o e <;> simp [mkEdge, hab, hab.symm, hac, hac.symm, hbc, hbc.symm]
      · rw [hv, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
      · rintro ⟨x, hx⟩
        rw [hcnt_mk a b c hab hac hbc ea eb heab o x] at hx
        split_ifs at hx <;> omega
    · intro ⟨⟨a1, b1, c1⟩, ⟨⟨ea1, eb1⟩, o1⟩⟩ h1 ⟨⟨a2, b2, c2⟩, ⟨⟨ea2, eb2⟩, o2⟩⟩ h2 heq
      simp only [Finset.mem_product, triSet, cfgSet, pairSet, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true] at h1 h2
      rcases h1 with ⟨⟨hab1, hac1, hbc1⟩, heab1⟩
      rcases h2 with ⟨⟨hab2, hac2, hbc2⟩, heab2⟩
      -- Deduce c1 = c2 from unique count = 2
      have hc : c1 = c2 := by
        have h := congrArg (fun u => edgeVertCount u c2) heq
        rw [hcnt_mk a1 b1 c1 hab1 hac1 hbc1 ea1 eb1 heab1 o1 c2,
          hcnt_mk a2 b2 c2 hab2 hac2 hbc2 ea2 eb2 heab2 o2 c2, if_pos rfl] at h
        by_contra hne
        rw [if_neg (Ne.symm hne)] at h; split_ifs at h <;> omega
      subst hc
      -- The two edges containing c1 are {ea1, eb1} and {ea2, eb2}, both ordered <
      have hc_in : ∀ (a b : Fin n) (hab : a ≠ b) (hac : a ≠ c1) (hbc : b ≠ c1)
          (ea eb : Fin 4) (heab : ea < eb) (o : Fin 4 → Bool) (e : Fin 4),
          ((mkU ((a, b, c1), ((ea, eb), o)) e).1 = c1 ∨ (mkU ((a, b, c1), ((ea, eb), o)) e).2 = c1) ↔
            e = ea ∨ e = eb := by
        intro a b hab hac hbc ea eb heab o e
        dsimp only [mkU]
        by_cases hea : e = ea
        · rw [if_pos hea]; cases o e <;> simp [mkEdge, hea]
        · by_cases heb : e = eb
          · rw [if_neg hea, if_pos heb]; cases o e <;> simp [mkEdge, heb]
          · rw [if_neg hea, if_neg heb]; cases o e <;> simp [mkEdge, hea, heb, hac, hbc]
      have hpair_eq : ∀ e : Fin 4, (e = ea1 ∨ e = eb1) ↔ (e = ea2 ∨ e = eb2) := by
        intro e
        rw [← hc_in a1 b1 hab1 hac1 hbc1 ea1 eb1 heab1 o1 e,
          ← hc_in a2 b2 hab2 hac2 hbc2 ea2 eb2 heab2 o2 e, heq]
      have hea_eb : ea1 = ea2 ∧ eb1 = eb2 := by
        have h1' := (hpair_eq ea1).mp (Or.inl rfl)
        have h2' := (hpair_eq eb1).mp (Or.inr rfl)
        have h3' := (hpair_eq ea2).mpr (Or.inl rfl)
        have h4' := (hpair_eq eb2).mpr (Or.inr rfl)
        rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;>
          rcases h3' with h3' | h3' <;> rcases h4' with h4' | h4' <;>
          simp only [Fin.lt_def, Fin.ext_iff] at heab1 heab2 h1' h2' h3' h4' ⊢ <;>
          exact ⟨by omega, by omega⟩
      rcases hea_eb with ⟨hea, heb⟩; subst hea; subst heb
      -- Deduce a1 = a2 and o1 ea1 = o2 ea1 from edge ea1
      have hea_eq := congrFun heq ea1
      dsimp only [mkU] at hea_eq; rw [if_pos rfl, if_pos rfl] at hea_eq
      have ha_o : a1 = a2 ∧ o1 ea1 = o2 ea1 := by
        cases h1o : o1 ea1 <;> cases h2o : o2 ea1 <;>
          simp only [mkEdge, h1o, h2o, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hea_eq
        · exact ⟨hea_eq.2, rfl⟩
        · exact absurd hea_eq.1 hac2.symm
        · exact absurd hea_eq.1 hac1
        · exact ⟨hea_eq.1, rfl⟩
      rcases ha_o with ⟨ha, hoa⟩; subst ha
      -- Deduce b1 = b2 and o1 eb1 = o2 eb1 from edge eb1
      have hne_ab : eb1 ≠ ea1 := ne_of_gt heab1
      have heb_eq := congrFun heq eb1
      dsimp only [mkU] at heb_eq; rw [if_neg hne_ab, if_pos rfl, if_neg hne_ab, if_pos rfl] at heb_eq
      have hb_o : b1 = b2 ∧ o1 eb1 = o2 eb1 := by
        cases h1o : o1 eb1 <;> cases h2o : o2 eb1 <;>
          simp only [mkEdge, h1o, h2o, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at heb_eq
        · exact ⟨heb_eq.2, rfl⟩
        · exact absurd heb_eq.1 hbc2.symm
        · exact absurd heb_eq.1 hbc1
        · exact ⟨heb_eq.1, rfl⟩
      rcases hb_o with ⟨hb, hob⟩; subst hb
      -- Deduce o1 = o2 on remaining two edges
      have ho : o1 = o2 := by
        funext e
        by_cases hea : e = ea1
        · subst hea; exact hoa
        · by_cases heb : e = eb1
          · subst heb; exact hob
          · have he := congrFun heq e
            dsimp only [mkU] at he; rw [if_neg hea, if_neg heb, if_neg hea, if_neg heb] at he
            cases h1o : o1 e <;> cases h2o : o2 e <;>
              simp only [mkEdge, h1o, h2o, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at he ⊢
            · exact absurd he.1 hab1.symm
            · exact absurd he.1 hab1
      rw [ho]
    · intro u hu
      simp only [S332, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨hval, hcard, hno4⟩
      -- Every vertex in edge4Verts u has count ∈ {2, 3}, sum = 8 over 3 vertices -> unique c with count 2!
      have hle3 : ∀ x ∈ edge4Verts u, edgeVertCount u x = 2 ∨ edgeVertCount u x = 3 := by
        intro x hx
        have hpos := (mem_edge4Verts_iff_count_pos u x).mp hx
        have hne1 := hval.2 x
        have hle4 := edgeVertCount_le u hval.1 x
        have hne4 : edgeVertCount u x ≠ 4 := fun h => hno4 ⟨x, h⟩
        omega
      have hex_c : ∃ c ∈ edge4Verts u, edgeVertCount u c = 2 := by
        by_contra hall; push_neg at hall
        have hsum8 := sum_edgeVertCount_verts u
        have h9 : 9 ≤ ∑ x ∈ edge4Verts u, edgeVertCount u x := by
          have : ∑ _x ∈ edge4Verts u, 3 ≤ ∑ x ∈ edge4Verts u, edgeVertCount u x :=
            Finset.sum_le_sum fun x hx => by
              rcases hle3 x hx with h2 | h3
              · exact absurd h2 (hall x hx)
              · omega
          simpa [hcard] using this
        omega
      obtain ⟨c, hc_mem, hc2⟩ := hex_c
      -- Exactly 2 edges contain c (since no loop has c twice and count c = 2)
      let cEdges : Finset (Fin 4) := Finset.univ.filter fun e => (u e).1 = c ∨ (u e).2 = c
      have hcEdges_card : cEdges.card = 2 := by
        have hstep : ∀ e : Fin 4,
            (if edgeEndpoint u (e, false) = c then 1 else 0) +
            (if edgeEndpoint u (e, true) = c then 1 else 0) =
            if (u e).1 = c ∨ (u e).2 = c then 1 else 0 := by
          intro e; dsimp only [edgeEndpoint]
          by_cases h1 : (u e).1 = c
          · have h2 : (u e).2 ≠ c := fun h => hval.1 e (h1.trans h.symm)
            simp [h1, h2]
          · by_cases h2 : (u e).2 = c <;> simp [h1, h2]
        have heq_cnt : edgeVertCount u c = cEdges.card := by
          unfold edgeVertCount; dsimp only [cEdges]
          rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_bool, add_comm (if edgeEndpoint u (_, true) = c then 1 else 0), hstep]
        omega
      obtain ⟨e1, e2, he12, hcEdges_eq⟩ := Finset.card_eq_two.mp hcEdges_card
      let ea : Fin 4 := if e1 < e2 then e1 else e2
      let eb : Fin 4 := if e1 < e2 then e2 else e1
      have heab : ea < eb := by
        dsimp only [ea, eb]; split_ifs with h
        · exact h
        · exact lt_of_le_of_ne (le_of_not_gt h) he12.symm
      have hcEdges_ab : cEdges = {ea, eb} := by
        rw [hcEdges_eq]; dsimp only [ea, eb]; split_ifs
        · rfl
        · exact Finset.pair_comm e1 e2
      have hea_c : (u ea).1 = c ∨ (u ea).2 = c := by
        have hm : ea ∈ cEdges := by rw [hcEdges_ab]; simp
        exact (Finset.mem_filter.mp hm).2
      have heb_c : (u eb).1 = c ∨ (u eb).2 = c := by
        have hm : eb ∈ cEdges := by rw [hcEdges_ab]; simp
        exact (Finset.mem_filter.mp hm).2
      let a : Fin n := if (u ea).1 = c then (u ea).2 else (u ea).1
      let b : Fin n := if (u eb).1 = c then (u eb).2 else (u eb).1
      have hac : a ≠ c := by
        dsimp only [a]; rcases hea_c with h | h
        · simp [h]; exact fun h2 => hval.1 ea (h.trans h2.symm)
        · have h1 : (u ea).1 ≠ c := fun h' => hval.1 ea (h'.trans h.symm)
          simp [h1]
      have hbc : b ≠ c := by
        dsimp only [b]; rcases heb_c with h | h
        · simp [h]; exact fun h2 => hval.1 eb (h.trans h2.symm)
        · have h1 : (u eb).1 ≠ c := fun h' => hval.1 eb (h'.trans h.symm)
          simp [h1]
      -- The two remaining edges e ∉ {ea, eb} do NOT touch c, so their endpoints lie in (edge4Verts u).erase c
      -- which has size 2! Therefore both remaining edges MUST connect those 2 vertices, giving each count ≥ 2
      -- from the remaining edges alone; hence a ≠ b (else the other vertex has count 2 from remaining edges and 0 from cEdges, contradiction with sum = 8 -> counts 3, 3!)
      have hrem2 : ((edge4Verts u).erase c).card = 2 := by
        rw [Finset.card_erase_of_mem hc_mem, hcard]
      obtain ⟨v1, v2, hv12, hv_erase⟩ := Finset.card_eq_two.mp hrem2
      have hv1_ne_c : v1 ≠ c := (Finset.mem_erase.mp (hv_erase ▸ Finset.mem_insert_self v1 {v2})).1
      have hv2_ne_c : v2 ≠ c :=
        (Finset.mem_erase.mp (hv_erase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v2))).1
      have hv_all : edge4Verts u = {c, v1, v2} := by
        ext x; by_cases hxc : x = c
        · subst hxc; simp [hc_mem]
        · have : x ∈ edge4Verts u ↔ x ∈ (edge4Verts u).erase c := by simp [Finset.mem_erase, hxc]
          rw [this, hv_erase]; simp [hxc]
      have hsum_v : edgeVertCount u v1 + edgeVertCount u v2 = 6 := by
        have hsum8 := sum_edgeVertCount_verts u
        rw [hv_all, Finset.sum_insert (by simp [hv1_ne_c.symm, hv2_ne_c.symm]),
          Finset.sum_pair hv12, hc2] at hsum8
        omega
      have hv1_3 : edgeVertCount u v1 = 3 := by
        have h1 := hle3 v1 (hv_all ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v1 {v2}))
        have h2 := hle3 v2 (hv_all ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self v2)))
        omega
      have hv2_3 : edgeVertCount u v2 = 3 := by omega
      -- Every edge e ∉ {ea, eb} connects {v1, v2}
      have hother_edge : ∀ e : Fin 4, e ≠ ea → e ≠ eb →
          u e = (v1, v2) ∨ u e = (v2, v1) := by
        intro e hea' heb'
        have hnc : ¬ ((u e).1 = c ∨ (u e).2 = c) := by
          intro hmem
          have hec : e ∈ cEdges := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
          rw [hcEdges_ab] at hec; simp [hea', heb'] at hec
        have h1 : (u e).1 ∈ (edge4Verts u).erase c :=
          Finset.mem_erase.mpr ⟨fun h => hnc (Or.inl h),
            Finset.mem_image.mpr ⟨(e, false), Finset.mem_univ _, rfl⟩⟩
        have h2 : (u e).2 ∈ (edge4Verts u).erase c :=
          Finset.mem_erase.mpr ⟨fun h => hnc (Or.inr h),
            Finset.mem_image.mpr ⟨(e, true), Finset.mem_univ _, rfl⟩⟩
        rw [hv_erase] at h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) (hval.1 e)
        · left; exact Prod.ext h1 h2
        · right; exact Prod.ext h1 h2
        · exact absurd (h1.trans h2.symm) (hval.1 e)
      -- Therefore a ≠ b (since count of v1 is 3, count from non-c edges is 2, so exactly one of a, b equals v1!)
      have ha_mem_v : a ∈ ({v1, v2} : Finset (Fin n)) := by
        rw [← hv_erase]
        refine Finset.mem_erase.mpr ⟨hac, ?_⟩
        unfold edge4Verts; dsimp only [a]; split_ifs
        · exact Finset.mem_image.mpr ⟨(ea, true), Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨(ea, false), Finset.mem_univ _, rfl⟩
      have hb_mem_v : b ∈ ({v1, v2} : Finset (Fin n)) := by
        rw [← hv_erase]
        refine Finset.mem_erase.mpr ⟨hbc, ?_⟩
        unfold edge4Verts; dsimp only [b]; split_ifs
        · exact Finset.mem_image.mpr ⟨(eb, true), Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨(eb, false), Finset.mem_univ _, rfl⟩
      have hcnt_v1 : edgeVertCount u v1 =
          2 + (if a = v1 then 1 else 0) + (if b = v1 then 1 else 0) := by
        have hstep : ∀ e : Fin 4,
            (if (u e).1 = v1 then 1 else 0) + (if (u e).2 = v1 then 1 else 0) =
            if e = ea then (if a = v1 then 1 else 0)
            else if e = eb then (if b = v1 then 1 else 0)
            else 1 := by
          intro e
          by_cases hea' : e = ea
          · subst hea'; rw [if_pos rfl]
            dsimp only [a]; rcases hea_c with h | h
            · simp [h, hv1_ne_c.symm]
            · have h1 : (u ea).1 ≠ c := fun h' => hval.1 ea (h'.trans h.symm)
              simp [h1, h, hv1_ne_c.symm]
          · by_cases heb' : e = eb
            · subst heb'; rw [if_neg hea', if_pos rfl]
              dsimp only [b]; rcases heb_c with h | h
              · simp [h, hv1_ne_c.symm]
              · have h1 : (u eb).1 ≠ c := fun h' => hval.1 eb (h'.trans h.symm)
                simp [h1, h, hv1_ne_c.symm]
            · rw [if_neg hea', if_neg heb']
              rcases hother_edge e hea' heb' with h | h <;> simp [h, hv12, hv12.symm]
        rw [edgeVertCount_eq_sum_pairs]
        simp_rw [hstep]
        have hne_ab : ea ≠ eb := ne_of_lt heab
        have hsum4 : (∑ e : Fin 4,
            if e = ea then (if a = v1 then 1 else 0)
            else if e = eb then (if b = v1 then 1 else 0) else 1) +
            (∑ e : Fin 4, if e = ea then 1 else 0) + (∑ e : Fin 4, if e = eb then 1 else 0) =
            4 + (if a = v1 then 1 else 0) + (if b = v1 then 1 else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          have h1 : ∀ e : Fin 4,
              (if e = ea then (if a = v1 then 1 else 0)
               else if e = eb then (if b = v1 then 1 else 0) else 1) +
              (if e = ea then 1 else 0) + (if e = eb then 1 else 0) =
              1 + (if e = ea then (if a = v1 then 1 else 0) else 0) +
                  (if e = eb then (if b = v1 then 1 else 0) else 0) := by
            intro e; by_cases hea' : e = ea
            · subst hea'; simp [hne_ab]; omega
            · by_cases heb' : e = eb
              · subst heb'; simp [hne_ab.symm]; omega
              · simp [hea', heb']
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
          simp
        rw [Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
          if_pos (Finset.mem_univ _)] at hsum4
        omega
      have hab : a ≠ b := by
        intro heq_ab
        rw [heq_ab] at hcnt_v1
        split_ifs at hcnt_v1 <;> omega
      have hv_eq_ab : ({v1, v2} : Finset (Fin n)) = {a, b} := by
        symm
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hab, Finset.card_pair hv12])
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha_mem_v
        · exact hb_mem_v
      have hother_ab : ∀ e : Fin 4, e ≠ ea → e ≠ eb → u e = (a, b) ∨ u e = (b, a) := by
        intro e hea' heb'
        have h1 : (u e).1 ∈ ({a, b} : Finset (Fin n)) := by
          rw [← hv_eq_ab]; rcases hother_edge e hea' heb' with h | h <;> simp [h]
        have h2 : (u e).2 ∈ ({a, b} : Finset (Fin n)) := by
          rw [← hv_eq_ab]; rcases hother_edge e hea' heb' with h | h <;> simp [h]
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) (hval.1 e)
        · left; exact Prod.ext h1 h2
        · right; exact Prod.ext h1 h2
        · exact absurd (h1.trans h2.symm) (hval.1 e)
      let o : Fin 4 → Bool := fun e =>
        if e = ea then decide ((u e).1 = a)
        else if e = eb then decide ((u e).1 = b)
        else decide ((u e).1 = a)
      refine ⟨⟨(a, b, c), ((ea, eb), o)⟩, ?_, ?_⟩
      · simp [triSet, cfgSet, pairSet, hab, hac, hbc, heab]
      · funext e; dsimp only [mkU, o, mkEdge]
        by_cases hea' : e = ea
        · subst hea'; simp only [↓reduceIte]
          dsimp only [a] at hac ⊢
          rcases hea_c with h1 | h2
          · simp only [h1, ↓reduceIte]
            have hne' : c ≠ (u ea).2 := h1 ▸ hval.1 ea
            simp only [hne', decide_false, ↓reduceIte, Bool.false_eq_true]
            exact Prod.ext h1.symm rfl
          · have h1 : (u ea).1 ≠ c := fun h => hval.1 ea (h.trans h2.symm)
            simp only [h1, decide_true, ↓reduceIte]
            exact Prod.ext rfl h2.symm
        · by_cases heb' : e = eb
          · subst heb'; simp only [hea', ↓reduceIte]
            dsimp only [b] at hbc ⊢
            rcases heb_c with h1 | h2
            · simp only [h1, ↓reduceIte]
              have hne' : c ≠ (u eb).2 := h1 ▸ hval.1 eb
              simp only [hne', decide_false, ↓reduceIte, Bool.false_eq_true]
              exact Prod.ext h1.symm rfl
            · have h1 : (u eb).1 ≠ c := fun h => hval.1 eb (h.trans h2.symm)
              simp only [h1, decide_true, ↓reduceIte]
              exact Prod.ext rfl h2.symm
          · simp only [hea', heb', ↓reduceIte]
            rcases hother_ab e hea' heb' with h | h <;> simp [h, hab, hab.symm]
    · intro ⟨⟨a, b, c⟩, ⟨⟨ea, eb⟩, o⟩⟩ hp
      simp only [Finset.mem_product, triSet, cfgSet, pairSet, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true] at hp
      rcases hp with ⟨⟨hab, hac, hbc⟩, heab⟩
      have hne_ab : ea ≠ eb := ne_of_lt heab
      have hA : ∏ e : Fin 4, C (A (mkU ((a, b, c), ((ea, eb), o)) e).1
          (mkU ((a, b, c), ((ea, eb), o)) e).2) = C ((A a b) ^ 2 * A a c * A b c) := by
        have hmk : ∀ p q dir, A (mkEdge p q dir).1 (mkEdge p q dir).2 = A p q := by
          intro p q dir; cases dir <;> simp [mkEdge, hsym q p]
        have hterm : ∀ e : Fin 4,
            C (A (mkU ((a, b, c), ((ea, eb), o)) e).1 (mkU ((a, b, c), ((ea, eb), o)) e).2) =
            if e = ea then C (A a c) else if e = eb then C (A b c) else C (A a b) := by
          intro e; dsimp only [mkU]
          by_cases hea : e = ea
          · rw [if_pos hea, if_pos hea, hmk]
          · by_cases heb : e = eb
            · rw [if_neg hea, if_pos heb, if_neg hea, if_pos heb, hmk]
            · rw [if_neg hea, if_neg heb, if_neg hea, if_neg heb, hmk]
        fin_cases ea <;> fin_cases eb <;> try (exfalso; exact absurd heab (by decide))
        all_goals
          rw [Fin.prod_univ_four]
          simp only [hterm]
          simp only [show (0 : Fin 4) = ⟨0, by decide⟩ from rfl,
            show (1 : Fin 4) = ⟨1, by decide⟩ from rfl,
            show (2 : Fin 4) = ⟨2, by decide⟩ from rfl,
            show (3 : Fin 4) = ⟨3, by decide⟩ from rfl,
            Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, ← map_mul]
          congr 1; ring
      have hmu : ∏ x : Fin n, muPoly (edgeVertCount (mkU ((a, b, c), ((ea, eb), o))) x) =
          (muPoly 3) ^ 2 * muPoly 2 := by
        have hprod : ∏ x : Fin n, muPoly (edgeVertCount (mkU ((a, b, c), ((ea, eb), o))) x) =
            ∏ x ∈ ({a, b, c} : Finset (Fin n)), muPoly (if x = c then 2 else 3) := by
          rw [← Finset.prod_subset (Finset.subset_univ ({a, b, c} : Finset (Fin n)))]
          · refine Finset.prod_congr rfl fun x hx => ?_
            rw [hcnt_mk a b c hab hac hbc ea eb heab o x]
            by_cases hxc : x = c
            · simp [hxc]
            · have hab' : x = a ∨ x = b := by simpa [hxc] using hx
              simp [hxc, hab']
          · intro x _ hx
            have hne : x ≠ c ∧ ¬ (x = a ∨ x = b) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
              exact ⟨hx.2.2, by tauto⟩
            rw [hcnt_mk a b c hab hac hbc ea eb heab o x, if_neg hne.1, if_neg hne.2]; rfl
        rw [hprod, Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
        simp [hac, hbc, sq]; ring
      rw [hA, hmu]
  rw [hbij, ← Finset.sum_mul, Finset.sum_product]
  have hpair : pairSet.card = 6 := by decide
  have hcfg : cfgSet.card = 96 := by
    dsimp only [cfgSet]
    rw [Finset.card_product, hpair]; simp
  have hsum : ∑ t ∈ triSet, ∑ _cfg ∈ cfgSet,
      C ((A t.1 t.2.1) ^ 2 * A t.1 t.2.2 * A t.2.1 t.2.2) = C (96 * invT A) := by
    simp only [Finset.sum_const, hcfg, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum, ← map_sum]
    rw [show (96 : ℝ[X]) = C 96 from (map_ofNat C 96).symm, ← map_mul]
    congr 1
    rw [show (96 : ℝ) * ∑ t ∈ triSet, (A t.1 t.2.1) ^ 2 * A t.1 t.2.2 * A t.2.1 t.2.2 =
        96 * invT A by
      congr 1
      rw [← sum_distinct3_tri hsym hdiag]
      dsimp only [triSet]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]]
  rw [hsum]

/-- Class P4A: `edge4Verts.card = 4` and some edge `e ≠ 0` matches edge `0` (two double edges),
contribution `12 * (muPoly 2 ^ 4) * (s^2 - 4 R + 2 F)`. -/
private theorem edge4_sum_P4A {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin 4 → Fin n × Fin n =>
        validEdge4 u ∧ (edge4Verts u).card = 4 ∧
        ∃ e : Fin 4, e ≠ 0 ∧ (u e = u 0 ∨ u e = ((u 0).2, (u 0).1))),
      (∏ e : Fin 4, C (A (u e).1 (u e).2)) * ∏ x : Fin n, muPoly (edgeVertCount u x) =
    C (12 * ((invS A) ^ 2 - 4 * invR A + 2 * invF A)) * (muPoly 2) ^ 4 := by
  let S4A := Finset.univ.filter (fun u : Fin 4 → Fin n × Fin n =>
    validEdge4 u ∧ (edge4Verts u).card = 4 ∧
    ∃ e : Fin 4, e ≠ 0 ∧ (u e = u 0 ∨ u e = ((u 0).2, (u 0).1)))
  -- Break c ↔ d symmetry using the SMALLER of the two {c, d} edges!
  -- Edge 0 is (a, b). Pick e_dup ∈ Fin 3 (so edge e_dup + 1 duplicates {a, b} with dir o1 : Bool).
  -- The smaller remaining edge IS (c, d) (so c, d are ordered with ZERO symmetry!),
  -- and the larger remaining edge is (c, d) or (d, c) (dir o2 : Bool)!
  -- Count per ordered distinct (a, b, c, d): 3 * 2 * 2 = 12!! ZERO symmetry division!!
  let quadSet : Finset (Fin n × Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun q =>
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2
  let cfgSet : Finset (Fin 3 × Bool × Bool) := Finset.univ
  let mkU : (Fin n × Fin n × Fin n × Fin n) × (Fin 3 × Bool × Bool) → (Fin 4 → Fin n × Fin n) :=
    fun ⟨⟨a, b, c, d⟩, ⟨ed, o1, o2⟩⟩ e =>
      if e = 0 then (a, b)
      else if e = fin4Succ ed then mkEdge a b o1
      else if e = loEdge4 ed then (c, d)
      else mkEdge c d o2
  have hcnt_mk : ∀ (a b c d : Fin n)
      (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
      (ed : Fin 3) (o1 o2 : Bool) (x : Fin n),
      edgeVertCount (mkU ((a, b, c, d), (ed, o1, o2))) x =
        if x = a ∨ x = b ∨ x = c ∨ x = d then 2 else 0 := by
    intro a b c d ⟨hab, hac, had, hbc, hbd, hcd⟩ ed o1 o2 x
    rw [edgeVertCount_eq_sum_pairs, Fin.sum_univ_four]
    have h0 := pairCount_mkEdge hab true x
    have h2 := pairCount_mkEdge hcd true x
    simp only [mkEdge, ↓reduceIte] at h0 h2
    fin_cases ed <;>
    · dsimp only [mkU, fin4Succ, loEdge4]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte,
        pairCount_mkEdge hab, pairCount_mkEdge hcd, h0, h2]
      by_cases hxa : x = a
      · subst hxa; simp only [hab, hac, had, ↓reduceIte, true_or]
      · by_cases hxb : x = b
        · subst hxb; simp only [hxa, hbc, hbd, ↓reduceIte, true_or, or_true]
        · by_cases hxc : x = c
          · subst hxc; simp only [hxa, hxb, hcd, ↓reduceIte, true_or, or_true]
          · by_cases hxd : x = d
            · subst hxd; simp only [hxa, hxb, hxc, ↓reduceIte, or_true]
            · simp only [hxa, hxb, hxc, hxd, or_self, ↓reduceIte]
  have hbij : ∑ u ∈ S4A,
      (∏ e : Fin 4, C (A (u e).1 (u e).2)) * ∏ x : Fin n, muPoly (edgeVertCount u x) =
      ∑ p ∈ quadSet ×ˢ cfgSet,
        C ((A p.1.1 p.1.2.1) ^ 2 * (A p.1.2.2.1 p.1.2.2.2) ^ 2) * (muPoly 2) ^ 4 := by
    symm
    refine Finset.sum_bij (fun p _ => mkU p) ?_ ?_ ?_ ?_
    · intro ⟨⟨a, b, c, d⟩, ⟨ed, o1, o2⟩⟩ hp
      simp only [Finset.mem_product, quadSet, cfgSet, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true] at hp
      rcases hp with ⟨hab, hac, had, hbc, hbd, hcd⟩
      have hq' : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d :=
        ⟨hab, hac, had, hbc, hbd, hcd⟩
      have hv : edge4Verts (mkU ((a, b, c, d), (ed, o1, o2))) = {a, b, c, d} := by
        ext x; rw [mem_edge4Verts_iff_count_pos, hcnt_mk a b c d hq' ed o1 o2 x]
        by_cases hx : x = a ∨ x = b ∨ x = c ∨ x = d <;> simp [hx]
      dsimp only [S4A]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _,
        ⟨?_, fun x => by rw [hcnt_mk a b c d hq' ed o1 o2 x]; split_ifs <;> omega⟩, ?_, ?_⟩
      · intro e; fin_cases ed <;> fin_cases e <;>
          simp only [mkU, fin4Succ, loEdge4, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
          first | exact hab | exact hcd | exact mkEdge_ne hab _ | exact mkEdge_ne hcd _
      · rw [hv, Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
      · refine ⟨fin4Succ ed, fin4Succ_ne_zero ed, ?_⟩
        dsimp only [mkU]
        rw [if_neg (fin4Succ_ne_zero ed), if_pos rfl, if_pos rfl]
        cases o1 <;> simp [mkEdge]
    · intro ⟨⟨a1, b1, c1, d1⟩, ⟨ed1, o11, o21⟩⟩ h1 ⟨⟨a2, b2, c2, d2⟩, ⟨ed2, o12, o22⟩⟩ h2 heq
      simp only [Finset.mem_product, quadSet, cfgSet, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true] at h1 h2
      have he0 := congrFun heq 0
      simp only [mkU, ↓reduceIte] at he0
      have ha : a1 = a2 := congrArg Prod.fst he0
      have hb : b1 = b2 := congrArg Prod.snd he0
      subst ha; subst hb
      -- Deduce ed1 = ed2 by checking which edge ≠ 0 hits a1
      have hed : ed1 = ed2 := by
        by_contra hne
        have he := congrFun heq (fin4Succ ed1)
        have hz : fin4Succ ed1 ≠ 0 := fin4Succ_ne_zero ed1
        have hne' : fin4Succ ed1 ≠ fin4Succ ed2 := fun h => hne (fin4Succ_inj h)
        dsimp only [mkU] at he
        rw [if_neg hz, if_pos rfl, if_neg hz, if_neg hne'] at he
        by_cases hlo : fin4Succ ed1 = loEdge4 ed2
        · rw [if_pos hlo] at he
          cases o11 <;> simp only [mkEdge, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at he
          · exact h2.2.2.2.1 he.1
          · exact h2.2.1 he.1
        · rw [if_neg hlo] at he
          cases o11 <;> cases o22 <;>
            simp only [mkEdge, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at he
          · exact h2.2.2.2.2.1 he.1
          · exact h2.2.2.2.1 he.1
          · exact h2.2.2.1 he.1
          · exact h2.2.1 he.1
      subst hed
      have ho1 : o11 = o12 := by
        have he := congrFun heq (fin4Succ ed1)
        have hz : fin4Succ ed1 ≠ 0 := fin4Succ_ne_zero ed1
        dsimp only [mkU] at he; rw [if_neg hz, if_pos rfl, if_neg hz, if_pos rfl] at he
        cases o11 <;> cases o12 <;>
          simp only [mkEdge, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at he ⊢
        · exact absurd he.1 h1.1.symm
        · exact absurd he.1 h1.1
      subst ho1
      have hcd : c1 = c2 ∧ d1 = d2 := by
        have he := congrFun heq (loEdge4 ed1)
        fin_cases ed1 <;>
          simp only [mkU, fin4Succ, loEdge4, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            Prod.mk.injEq] at he <;>
          exact ⟨he.1, he.2⟩
      rcases hcd with ⟨hc, hd⟩; subst hc; subst hd
      have ho2 : o21 = o22 := by
        have he := congrFun heq (hiEdge4 ed1)
        fin_cases ed1 <;>
        · simp only [mkU, fin4Succ, loEdge4, hiEdge4, Fin.isValue, Fin.reduceEq, ↓reduceIte] at he
          cases o21 <;> cases o22 <;>
            simp only [mkEdge, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at he ⊢
          · exact absurd he.1 h1.2.2.2.2.2.symm
          · exact absurd he.1 h1.2.2.2.2.2
      rw [ho2]
    · intro u hu
      simp only [S4A, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨hval, hcard, ed_e, hed0, hedup⟩
      -- Every vertex in edge4Verts u has count = 2 (sum = 8 over 4 vertices, all ≥ 2)
      have hall2 : ∀ x ∈ edge4Verts u, edgeVertCount u x = 2 := by
        intro x hx
        have hsum8 := sum_edgeVertCount_verts u
        have hge2 : ∀ y ∈ edge4Verts u, 2 ≤ edgeVertCount u y := fun y hy => by
          have hp := (mem_edge4Verts_iff_count_pos u y).mp hy
          have hn1 := hval.2 y; omega
        by_contra hne2
        have hge3 : 3 ≤ edgeVertCount u x := by have := hge2 x hx; omega
        have hgt : 9 ≤ ∑ y ∈ edge4Verts u, edgeVertCount u y := by
          rw [← Finset.add_sum_erase _ _ hx]
          have hrest : 2 * ((edge4Verts u).erase x).card ≤
              ∑ y ∈ (edge4Verts u).erase x, edgeVertCount u y := by
            have : ∑ _y ∈ (edge4Verts u).erase x, 2 ≤
                ∑ y ∈ (edge4Verts u).erase x, edgeVertCount u y :=
              Finset.sum_le_sum fun y hy => hge2 y (Finset.mem_erase.mp hy).2
            simpa [mul_comm] using this
          rw [Finset.card_erase_of_mem hx, hcard] at hrest
          omega
        omega
      let a := (u 0).1
      let b := (u 0).2
      have hab : a ≠ b := hval.1 0
      obtain ⟨ed, hed_eq⟩ := fin4_exists_pred hed0
      let c := (u (loEdge4 ed)).1
      let d := (u (loEdge4 ed)).2
      have hcd : c ≠ d := hval.1 (loEdge4 ed)
      -- Neither a nor b can appear in loEdge ed or hiEdge ed (since a, b already appear twice in {0, ed_e})
      have hnot_ab : ∀ e : Fin 4, e ≠ 0 → e ≠ ed_e →
          (u e).1 ≠ a ∧ (u e).1 ≠ b ∧ (u e).2 ≠ a ∧ (u e).2 ≠ b := by
        intro e he0 heed
        have hcnt_ab : ∀ x, x = a ∨ x = b → ∀ p : Fin 4 × Bool,
            edgeEndpoint u p = x → p.1 = 0 ∨ p.1 = ed_e := by
          intro x hx
          -- Both 0 and ed_e contribute 1 to count x, so 2 slots already taken in {0, ed_e}!
          have hsub2 : ∃ p1 p2 : Fin 4 × Bool, p1 ≠ p2 ∧ p1.1 = 0 ∧ p2.1 = ed_e ∧
              edgeEndpoint u p1 = x ∧ edgeEndpoint u p2 = x := by
            rcases hx with rfl | rfl
            · rcases hedup with h | h
              · exact ⟨(0, false), (ed_e, false), fun h' => hed0 (congrArg Prod.fst h').symm,
                  rfl, rfl, rfl, by simp [edgeEndpoint, h, a]⟩
              · exact ⟨(0, false), (ed_e, true), fun h' => hed0 (congrArg Prod.fst h').symm,
                  rfl, rfl, rfl, by simp [edgeEndpoint, h, a]⟩
            · rcases hedup with h | h
              · exact ⟨(0, true), (ed_e, true), fun h' => hed0 (congrArg Prod.fst h').symm,
                  rfl, rfl, rfl, by simp [edgeEndpoint, h, b]⟩
              · exact ⟨(0, true), (ed_e, false), fun h' => hed0 (congrArg Prod.fst h').symm,
                  rfl, rfl, rfl, by simp [edgeEndpoint, h, b]⟩
          obtain ⟨p1, p2, hp12, hp1, hp2, hpx1, hpx2⟩ := hsub2
          have hcard2 : edgeVertCount u x = 2 := hall2 x (by
            unfold edge4Verts; exact Finset.mem_image.mpr ⟨p1, Finset.mem_univ _, hpx1⟩)
          have hset : Finset.univ.filter (fun p : Fin 4 × Bool => edgeEndpoint u p = x) = {p1, p2} := by
            symm
            refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hp12]; exact le_of_eq hcard2)
            intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl <;> simp [hpx1, hpx2]
          intro p hpx
          have hp_mem : p ∈ ({p1, p2} : Finset (Fin 4 × Bool)) := by
            rw [← hset]; simp [hpx]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
          rcases hp_mem with rfl | rfl
          · left; exact hp1
          · right; exact hp2
        refine ⟨fun h => (hcnt_ab a (Or.inl rfl) (e, false) h).elim he0 heed,
          fun h => (hcnt_ab b (Or.inr rfl) (e, false) h).elim he0 heed,
          fun h => (hcnt_ab a (Or.inl rfl) (e, true) h).elim he0 heed,
          fun h => (hcnt_ab b (Or.inr rfl) (e, true) h).elim he0 heed⟩
      have hlo_ne0 : loEdge4 ed ≠ 0 := loEdge4_ne_zero ed
      have hlo_need : loEdge4 ed ≠ ed_e := by rw [hed_eq]; exact loEdge4_ne_succ ed
      have hhi_ne0 : hiEdge4 ed ≠ 0 := hiEdge4_ne_zero ed
      have hhi_need : hiEdge4 ed ≠ ed_e := by rw [hed_eq]; exact hiEdge4_ne_succ ed
      have hlo_ab := hnot_ab (loEdge4 ed) hlo_ne0 hlo_need
      have hhi_ab := hnot_ab (hiEdge4 ed) hhi_ne0 hhi_need
      have hq : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d :=
        ⟨hab, hlo_ab.1.symm, hlo_ab.2.2.1.symm, hlo_ab.2.1.symm, hlo_ab.2.2.2.symm, hcd⟩
      have hv_eq : edge4Verts u = {a, b, c, d} := by
        symm
        refine Finset.eq_of_subset_of_card_le ?_ (by
          rw [hcard, Finset.card_insert_of_notMem (by simp [hq.1, hq.2.1, hq.2.2.1]),
            Finset.card_insert_of_notMem (by simp [hq.2.2.2.1, hq.2.2.2.2.1]),
            Finset.card_pair hcd])
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        unfold edge4Verts
        rcases hx with rfl | rfl | rfl | rfl
        · exact Finset.mem_image.mpr ⟨(0, false), Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨(0, true), Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨(loEdge4 ed, false), Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨(loEdge4 ed, true), Finset.mem_univ _, rfl⟩
      have hhi_cd : u (hiEdge4 ed) = (c, d) ∨ u (hiEdge4 ed) = (d, c) := by
        have h1 : (u (hiEdge4 ed)).1 ∈ edge4Verts u :=
          Finset.mem_image.mpr ⟨(hiEdge4 ed, false), Finset.mem_univ _, rfl⟩
        have h2 : (u (hiEdge4 ed)).2 ∈ edge4Verts u :=
          Finset.mem_image.mpr ⟨(hiEdge4 ed, true), Finset.mem_univ _, rfl⟩
        rw [hv_eq] at h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton, hhi_ab.1, hhi_ab.2.1,
          hhi_ab.2.2.1, hhi_ab.2.2.2, false_or] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) (hval.1 (hiEdge4 ed))
        · left; exact Prod.ext h1 h2
        · right; exact Prod.ext h1 h2
        · exact absurd (h1.trans h2.symm) (hval.1 (hiEdge4 ed))
      let o1 : Bool := decide (u ed_e = (a, b))
      let o2 : Bool := decide (u (hiEdge4 ed) = (c, d))
      have hne_ab_pair : (b, a) ≠ (a, b) := fun h => hab (congrArg Prod.fst h).symm
      have hne_cd_pair : (d, c) ≠ (c, d) := fun h => hcd (congrArg Prod.fst h).symm
      refine ⟨⟨(a, b, c, d), (ed, o1, o2)⟩, ?_, ?_⟩
      · simp [quadSet, cfgSet, hq]
      · funext e; dsimp only [mkU, o1, o2, mkEdge]
        by_cases he0 : e = 0
        · subst he0; simp [a, b]
        · rw [if_neg he0]
          by_cases heed' : e = fin4Succ ed
          · rw [if_pos heed', heed', ← hed_eq]
            rcases hedup with h | h <;> simp [h, a, b, hne_ab_pair]
          · rw [if_neg heed']
            by_cases hlo' : e = loEdge4 ed
            · rw [if_pos hlo', hlo']
            · rw [if_neg hlo']
              have hhi' : e = hiEdge4 ed := fin4_eq_hiEdge4 he0 heed' hlo'
              rw [hhi']
              rcases hhi_cd with h | h <;> simp [h, hne_cd_pair]
    · intro ⟨⟨a, b, c, d⟩, ⟨ed, o1, o2⟩⟩ hp
      simp only [Finset.mem_product, quadSet, cfgSet, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true] at hp
      have hq := hp
      have hA : ∏ e : Fin 4, C (A (mkU ((a, b, c, d), (ed, o1, o2)) e).1
          (mkU ((a, b, c, d), (ed, o1, o2)) e).2) = C ((A a b) ^ 2 * (A c d) ^ 2) := by
        have hmk : ∀ p q dir, A (mkEdge p q dir).1 (mkEdge p q dir).2 = A p q := by
          intro p q dir; cases dir <;> simp [mkEdge, hsym q p]
        fin_cases ed <;>
        · rw [Fin.prod_univ_four]
          dsimp only [mkU, fin4Succ, loEdge4]
          simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, hmk, ← map_mul]
          congr 1; ring
      have hmu : ∏ x : Fin n, muPoly (edgeVertCount (mkU ((a, b, c, d), (ed, o1, o2))) x) =
          (muPoly 2) ^ 4 := by
        have hprod : ∏ x : Fin n, muPoly (edgeVertCount (mkU ((a, b, c, d), (ed, o1, o2))) x) =
            ∏ _x ∈ ({a, b, c, d} : Finset (Fin n)), muPoly 2 := by
          rw [← Finset.prod_subset (Finset.subset_univ ({a, b, c, d} : Finset (Fin n)))]
          · refine Finset.prod_congr rfl fun x hx => ?_
            rw [hcnt_mk a b c d hq ed o1 o2 x, if_pos (by simpa using hx)]
          · intro x _ hx
            rw [hcnt_mk a b c d hq ed o1 o2 x, if_neg (by simpa using hx)]; rfl
        rw [hprod, Finset.prod_const,
          Finset.card_insert_of_notMem (by simp [hq.1, hq.2.1, hq.2.2.1]),
          Finset.card_insert_of_notMem (by simp [hq.2.2.2.1, hq.2.2.2.2.1]),
          Finset.card_pair hq.2.2.2.2.2]
      rw [hA, hmu]
  rw [hbij, ← Finset.sum_mul, Finset.sum_product]
  have hcfg : cfgSet.card = 12 := by
    dsimp only [cfgSet]; simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have hsum : ∑ q ∈ quadSet, ∑ _cfg ∈ cfgSet, C ((A q.1 q.2.1) ^ 2 * (A q.2.2.1 q.2.2.2) ^ 2) =
      C (12 * ((invS A) ^ 2 - 4 * invR A + 2 * invF A)) := by
    simp only [Finset.sum_const, hcfg, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum, ← map_sum]
    rw [show (12 : ℝ[X]) = C 12 from (map_ofNat C 12).symm, ← map_mul]
    congr 1
    rw [show (12 : ℝ) * ∑ q ∈ quadSet, (A q.1 q.2.1) ^ 2 * (A q.2.2.1 q.2.2.2) ^ 2 =
        12 * ((invS A) ^ 2 - 4 * invR A + 2 * invF A) by
      congr 1
      rw [← sum_distinct4_double hsym hdiag]
      dsimp only [quadSet]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.sum_prod_type]]
  rw [hsum]

/-- Class P4B: `edge4Verts.card = 4` and no edge `e ≠ 0` duplicates edge `0` (a 4-cycle),
contribution `48 * (muPoly 2 ^ 4) * (U - 2 R + F)`. -/
private theorem edge4_sum_P4B {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin 4 → Fin n × Fin n =>
        validEdge4 u ∧ (edge4Verts u).card = 4 ∧
        ∀ e : Fin 4, e ≠ 0 → u e ≠ u 0 ∧ u e ≠ ((u 0).2, (u 0).1)),
      (∏ e : Fin 4, C (A (u e).1 (u e).2)) * ∏ x : Fin n, muPoly (edgeVertCount u x) =
    C (48 * (invU A - 2 * invR A + invF A)) * (muPoly 2) ^ 4 := by
  let S4B := Finset.univ.filter (fun u : Fin 4 → Fin n × Fin n =>
    validEdge4 u ∧ (edge4Verts u).card = 4 ∧
    ∀ e : Fin 4, e ≠ 0 → u e ≠ u 0 ∧ u e ≠ ((u 0).2, (u 0).1))
  -- Parameterize DIRECTLY by ordered distinct (a, b, c, d) (where edge 0 = (a, b),
  -- unique edge ea ∈ {1,2,3} connects {a, d}, unique edge eb ∈ {1,2,3} \ {ea} connects {b, c},
  -- and remaining edge e4 connects {c, d}!) + 3 edge orientations (Fin 3 → Bool)!
  -- Number of distinct pairs (ea, eb) in Fin 3 is 6, orientations 2^3 = 8 -> 6 * 8 = 48!!
  let quadSet : Finset (Fin n × Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun q =>
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2
  let dirPairs : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun p => p.1 ≠ p.2
  let cfgSet : Finset ((Fin 3 × Fin 3) × (Fin 3 → Bool)) := dirPairs ×ˢ Finset.univ
  let mkU : (Fin n × Fin n × Fin n × Fin n) × ((Fin 3 × Fin 3) × (Fin 3 → Bool)) →
      (Fin 4 → Fin n × Fin n) :=
    fun ⟨⟨a, b, c, d⟩, ⟨⟨ea, eb⟩, o⟩⟩ e =>
      if e = 0 then (a, b)
      else if e = fin4Succ ea then mkEdge a d (o 0)
      else if e = fin4Succ eb then mkEdge b c (o 1)
      else mkEdge c d (o 2)
  have hcnt_mk : ∀ (a b c d : Fin n)
      (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
      (ea eb : Fin 3) (heab : ea ≠ eb) (o : Fin 3 → Bool) (x : Fin n),
      edgeVertCount (mkU ((a, b, c, d), ((ea, eb), o))) x =
        if x = a ∨ x = b ∨ x = c ∨ x = d then 2 else 0 := by
    intro a b c d ⟨hab, hac, had, hbc, hbd, hcd⟩ ea eb heab o x
    rw [edgeVertCount_eq_sum_pairs, Fin.sum_univ_four]
    have h0 := pairCount_mkEdge hab true x
    simp only [mkEdge, ↓reduceIte] at h0
    fin_cases ea <;> fin_cases eb <;> try (exfalso; exact heab rfl)
    all_goals
      dsimp only [mkU, fin4Succ]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte,
        pairCount_mkEdge had, pairCount_mkEdge hbc, pairCount_mkEdge hcd, h0]
      by_cases hxa : x = a
      · subst hxa; simp only [hab, hac, had, ↓reduceIte, true_or]
      · by_cases hxb : x = b
        · subst hxb; simp only [hxa, hbc, hbd, ↓reduceIte, true_or, or_true]
        · by_cases hxc : x = c
          · subst hxc; simp only [hxa, hxb, hcd, ↓reduceIte, true_or, or_true]
          · by_cases hxd : x = d
            · subst hxd; simp only [hxa, hxb, hxc, ↓reduceIte, or_true]
            · simp only [hxa, hxb, hxc, hxd, or_self, ↓reduceIte]
  have hbij : ∑ u ∈ S4B,
      (∏ e : Fin 4, C (A (u e).1 (u e).2)) * ∏ x : Fin n, muPoly (edgeVertCount u x) =
      ∑ p ∈ quadSet ×ˢ cfgSet,
        C (A p.1.1 p.1.2.1 * A p.1.2.1 p.1.2.2.1 * A p.1.2.2.1 p.1.2.2.2 * A p.1.2.2.2 p.1.1) *
          (muPoly 2) ^ 4 := by
    symm
    refine Finset.sum_bij (fun p _ => mkU p) ?_ ?_ ?_ ?_
    · intro ⟨⟨a, b, c, d⟩, ⟨⟨ea, eb⟩, o⟩⟩ hp
      simp only [Finset.mem_product, quadSet, cfgSet, dirPairs, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true] at hp
      rcases hp with ⟨hq, heab⟩
      rcases hq with ⟨hab, hac, had, hbc, hbd, hcd⟩
      have hq' : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d :=
        ⟨hab, hac, had, hbc, hbd, hcd⟩
      have hv : edge4Verts (mkU ((a, b, c, d), ((ea, eb), o))) = {a, b, c, d} := by
        ext x; rw [mem_edge4Verts_iff_count_pos, hcnt_mk a b c d hq' ea eb heab o x]
        by_cases hx : x = a ∨ x = b ∨ x = c ∨ x = d <;> simp [hx]
      dsimp only [S4B]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _,
        ⟨?_, fun x => by rw [hcnt_mk a b c d hq' ea eb heab o x]; split_ifs <;> omega⟩, ?_, ?_⟩
      · intro e; fin_cases ea <;> fin_cases eb <;> try (exfalso; exact heab rfl)
        all_goals
          fin_cases e <;> simp only [mkU, fin4Succ, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
          first | exact hab | exact mkEdge_ne had _ | exact mkEdge_ne hbc _ | exact mkEdge_ne hcd _
      · rw [hv, Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
      · intro e he0
        have hmk_ne_ab : ∀ (p q : Fin n) (dir : Bool),
            (p ≠ a ∧ p ≠ b) ∨ (q ≠ a ∧ q ≠ b) →
            mkEdge p q dir ≠ (a, b) ∧ mkEdge p q dir ≠ (b, a) := by
          intro p q dir hor
          cases dir <;> simp only [mkEdge, ↓reduceIte, Bool.false_eq_true, ne_eq, Prod.mk.injEq] <;>
          · rcases hor with ⟨hpa, hpb⟩ | ⟨hqa, hqb⟩
            · exact ⟨fun ⟨h1, h2⟩ => by first | exact hpa h1 | exact hpa h2 | exact hpb h1 | exact hpb h2,
                     fun ⟨h1, h2⟩ => by first | exact hpa h1 | exact hpa h2 | exact hpb h1 | exact hpb h2⟩
            · exact ⟨fun ⟨h1, h2⟩ => by first | exact hqa h1 | exact hqa h2 | exact hqb h1 | exact hqb h2,
                     fun ⟨h1, h2⟩ => by first | exact hqa h1 | exact hqa h2 | exact hqb h1 | exact hqb h2⟩
        fin_cases ea <;> fin_cases eb <;> try (exfalso; exact heab rfl)
        all_goals
          fin_cases e <;> try (exfalso; exact he0 rfl)
          all_goals
            simp only [mkU, fin4Succ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
            first | exact hmk_ne_ab a d (o 0) (Or.inr ⟨had.symm, hbd.symm⟩) |
                    exact hmk_ne_ab b c (o 1) (Or.inr ⟨hac.symm, hbc.symm⟩) |
                    exact hmk_ne_ab c d (o 2) (Or.inl ⟨hac.symm, hbc.symm⟩)
    · intro ⟨⟨a1, b1, c1, d1⟩, ⟨⟨ea1, eb1⟩, o1⟩⟩ h1 ⟨⟨a2, b2, c2, d2⟩, ⟨⟨ea2, eb2⟩, o2⟩⟩ h2 heq
      simp only [Finset.mem_product, quadSet, cfgSet, dirPairs, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true] at h1 h2
      rcases h1 with ⟨hq1, heab1⟩
      rcases h2 with ⟨hq2, heab2⟩
      have he0 := congrFun heq 0; simp only [mkU, ↓reduceIte] at he0
      have ha : a1 = a2 := congrArg Prod.fst he0
      have hb : b1 = b2 := congrArg Prod.snd he0
      subst ha; subst hb
      -- Deduce ea1 = ea2 (unique edge ≠ 0 containing a1)
      have hea : ea1 = ea2 := by
        by_contra hne
        have he := congrFun heq (fin4Succ ea1)
        have hz : fin4Succ ea1 ≠ 0 := fin4Succ_ne_zero ea1
        have hne' : fin4Succ ea1 ≠ fin4Succ ea2 := fun h => hne (fin4Succ_inj h)
        dsimp only [mkU] at he; rw [if_neg hz, if_pos rfl, if_neg hz, if_neg hne'] at he
        by_cases heb' : fin4Succ ea1 = fin4Succ eb2
        · rw [if_pos heb'] at he
          cases ho1 : o1 0 <;> cases ho2 : o2 1 <;>
            simp only [mkEdge, ho1, ho2, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at he
          · exact hq2.1 he.2
          · exact hq2.2.1 he.2
          · exact hq2.2.1 he.1
          · exact hq2.1 he.1
        · rw [if_neg heb'] at he
          cases ho1 : o1 0 <;> cases ho2 : o2 2 <;>
            simp only [mkEdge, ho1, ho2, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at he
          · exact hq2.2.1 he.2
          · exact hq2.2.2.1 he.2
          · exact hq2.2.2.1 he.1
          · exact hq2.2.1 he.1
      subst hea
      -- Deduce d1 = d2 and o1 0 = o2 0 from edge fin4Succ ea1
      have hd_o0 : d1 = d2 ∧ o1 0 = o2 0 := by
        have he := congrFun heq (fin4Succ ea1)
        have hz : fin4Succ ea1 ≠ 0 := fin4Succ_ne_zero ea1
        dsimp only [mkU] at he; rw [if_neg hz, if_pos rfl, if_neg hz, if_pos rfl] at he
        cases ho1 : o1 0 <;> cases ho2 : o2 0 <;>
          simp only [mkEdge, ho1, ho2, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at he
        · exact ⟨he.1, rfl⟩
        · exact absurd he.1 hq1.2.2.1.symm
        · exact absurd he.1 hq2.2.2.1
        · exact ⟨he.2, rfl⟩
      rcases hd_o0 with ⟨hd, ho0⟩; subst hd
      -- Deduce eb1 = eb2 (unique edge ≠ 0 containing b1)
      have heb : eb1 = eb2 := by
        by_contra hne
        have he := congrFun heq (fin4Succ eb1)
        have hz : fin4Succ eb1 ≠ 0 := fin4Succ_ne_zero eb1
        have hnea : fin4Succ eb1 ≠ fin4Succ ea1 := fun h => heab1 (fin4Succ_inj h).symm
        have hneb : fin4Succ eb1 ≠ fin4Succ eb2 := fun h => hne (fin4Succ_inj h)
        dsimp only [mkU] at he
        rw [if_neg hz, if_neg hnea, if_pos rfl, if_neg hz, if_neg hnea, if_neg hneb] at he
        cases ho1 : o1 1 <;> cases ho2 : o2 2 <;>
          simp only [mkEdge, ho1, ho2, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at he
        · exact hq2.2.2.2.1 he.2
        · exact hq2.2.2.2.2.1 he.2
        · exact hq2.2.2.2.2.1 he.1
        · exact hq2.2.2.2.1 he.1
      subst heb
      -- Deduce c1 = c2 and o1 1 = o2 1 from edge fin4Succ eb1
      have hc_o1 : c1 = c2 ∧ o1 1 = o2 1 := by
        have he := congrFun heq (fin4Succ eb1)
        have hz : fin4Succ eb1 ≠ 0 := fin4Succ_ne_zero eb1
        have hnea : fin4Succ eb1 ≠ fin4Succ ea1 := fun h => heab1 (fin4Succ_inj h).symm
        dsimp only [mkU] at he
        rw [if_neg hz, if_neg hnea, if_pos rfl, if_neg hz, if_neg hnea, if_pos rfl] at he
        cases ho1 : o1 1 <;> cases ho2 : o2 1 <;>
          simp only [mkEdge, ho1, ho2, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at he
        · exact ⟨he.1, rfl⟩
        · exact absurd he.1 hq1.2.2.2.1.symm
        · exact absurd he.1 hq2.2.2.2.1
        · exact ⟨he.2, rfl⟩
      rcases hc_o1 with ⟨hc, ho1⟩; subst hc
      -- Deduce o1 2 = o2 2 from the 3rd edge in {1,2,3} \ {ea1, eb1}
      have ho2 : o1 2 = o2 2 := by
        obtain ⟨ec, heca, hecb⟩ := fin3_exists_third heab1
        have he := congrFun heq (fin4Succ ec)
        have hz : fin4Succ ec ≠ 0 := fin4Succ_ne_zero ec
        have hnea : fin4Succ ec ≠ fin4Succ ea1 := fun h => heca (fin4Succ_inj h)
        have hneb : fin4Succ ec ≠ fin4Succ eb1 := fun h => hecb (fin4Succ_inj h)
        dsimp only [mkU] at he
        rw [if_neg hz, if_neg hnea, if_neg hneb, if_neg hz, if_neg hnea, if_neg hneb] at he
        cases h1o : o1 2 <;> cases h2o : o2 2 <;>
          simp only [mkEdge, h1o, h2o, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at he ⊢
        · exact absurd he.1 hq1.2.2.2.2.2.symm
        · exact absurd he.1 hq1.2.2.2.2.2
      have ho : o1 = o2 := by funext i; fin_cases i <;> assumption
      rw [ho]
    · intro u hu
      simp only [S4B, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨hval, hcard, hnodup⟩
      have hall2 : ∀ x ∈ edge4Verts u, edgeVertCount u x = 2 := by
        intro x hx
        have hsum8 := sum_edgeVertCount_verts u
        have hge2 : ∀ y ∈ edge4Verts u, 2 ≤ edgeVertCount u y := fun y hy => by
          have hp := (mem_edge4Verts_iff_count_pos u y).mp hy
          have hn1 := hval.2 y; omega
        by_contra hne2
        have hge3 : 3 ≤ edgeVertCount u x := by have := hge2 x hx; omega
        have hgt : 9 ≤ ∑ y ∈ edge4Verts u, edgeVertCount u y := by
          rw [← Finset.add_sum_erase _ _ hx]
          have hrest : 2 * ((edge4Verts u).erase x).card ≤
              ∑ y ∈ (edge4Verts u).erase x, edgeVertCount u y := by
            have : ∑ _y ∈ (edge4Verts u).erase x, 2 ≤
                ∑ y ∈ (edge4Verts u).erase x, edgeVertCount u y :=
              Finset.sum_le_sum fun y hy => hge2 y (Finset.mem_erase.mp hy).2
            simpa [mul_comm] using this
          rw [Finset.card_erase_of_mem hx, hcard] at hrest
          omega
        omega
      let a := (u 0).1
      let b := (u 0).2
      have hab : a ≠ b := hval.1 0
      -- Unique k ∈ Fin 3 whose edge (fin4Succ k) touches a; unique l ∈ Fin 3 touching b
      have htouch_card : ∀ x, x = a ∨ x = b →
          (Finset.univ.filter fun k : Fin 3 =>
            (u (fin4Succ k)).1 = x ∨ (u (fin4Succ k)).2 = x).card = 1 := by
        intro x hx
        have hx2 : edgeVertCount u x = 2 := hall2 x (by
          unfold edge4Verts; rcases hx with rfl | rfl
          · exact Finset.mem_image.mpr ⟨(0, false), Finset.mem_univ _, rfl⟩
          · exact Finset.mem_image.mpr ⟨(0, true), Finset.mem_univ _, rfl⟩)
        have hstep : ∀ e : Fin 4,
            (if (u e).1 = x then 1 else 0) + (if (u e).2 = x then 1 else 0) =
            if (u e).1 = x ∨ (u e).2 = x then 1 else 0 := by
          intro e
          by_cases h1 : (u e).1 = x
          · have h2 : (u e).2 ≠ x := fun h => hval.1 e (h1.trans h.symm)
            simp [h1, h2]
          · by_cases h2 : (u e).2 = x <;> simp [h1, h2]
        have h0x : (u 0).1 = x ∨ (u 0).2 = x := hx.imp Eq.symm Eq.symm
        have heq_cnt : edgeVertCount u x =
            1 + (Finset.univ.filter fun k : Fin 3 =>
              (u (fin4Succ k)).1 = x ∨ (u (fin4Succ k)).2 = x).card := by
          rw [edgeVertCount_eq_sum_pairs, Finset.card_filter]
          simp_rw [hstep]
          rw [sum_fin4_eq_zero_plus_succ, if_pos h0x]
        omega
      obtain ⟨ea, hea_eq⟩ := Finset.card_eq_one.mp (htouch_card a (Or.inl rfl))
      obtain ⟨eb, heb_eq⟩ := Finset.card_eq_one.mp (htouch_card b (Or.inr rfl))
      have hea_mem : (u (fin4Succ ea)).1 = a ∨ (u (fin4Succ ea)).2 = a := by
        have hm : ea ∈ Finset.univ.filter (fun k : Fin 3 =>
            (u (fin4Succ k)).1 = a ∨ (u (fin4Succ k)).2 = a) := by rw [hea_eq]; simp
        exact (Finset.mem_filter.mp hm).2
      have heb_mem : (u (fin4Succ eb)).1 = b ∨ (u (fin4Succ eb)).2 = b := by
        have hm : eb ∈ Finset.univ.filter (fun k : Fin 3 =>
            (u (fin4Succ k)).1 = b ∨ (u (fin4Succ k)).2 = b) := by rw [heb_eq]; simp
        exact (Finset.mem_filter.mp hm).2
      have heab : ea ≠ eb := by
        intro h; subst h
        have hnd := hnodup (fin4Succ ea) (fin4Succ_ne_zero ea)
        rcases hea_mem with h1 | h1 <;> rcases heb_mem with h2 | h2
        · exact hab (h1.symm.trans h2)
        · exact hnd.1 (Prod.ext h1 h2)
        · exact hnd.2 (Prod.ext h2 h1)
        · exact hab (h1.symm.trans h2)
      let d := if (u (fin4Succ ea)).1 = a then (u (fin4Succ ea)).2 else (u (fin4Succ ea)).1
      let c := if (u (fin4Succ eb)).1 = b then (u (fin4Succ eb)).2 else (u (fin4Succ eb)).1
      -- Pick the 3rd edge ec ∈ Fin 3 \ {ea, eb}
      obtain ⟨ec, heca, hecb⟩ := fin3_exists_third heab
      have hne_a_eb : (u (fin4Succ eb)).1 ≠ a ∧ (u (fin4Succ eb)).2 ≠ a := by
        have hnot : eb ∉ Finset.univ.filter (fun k : Fin 3 =>
            (u (fin4Succ k)).1 = a ∨ (u (fin4Succ k)).2 = a) := by
          rw [hea_eq]; simp [heab.symm]
        simpa [not_or] using hnot
      have hne_b_ea : (u (fin4Succ ea)).1 ≠ b ∧ (u (fin4Succ ea)).2 ≠ b := by
        have hnot : ea ∉ Finset.univ.filter (fun k : Fin 3 =>
            (u (fin4Succ k)).1 = b ∨ (u (fin4Succ k)).2 = b) := by
          rw [heb_eq]; simp [heab]
        simpa [not_or] using hnot
      have hne_a_ec : (u (fin4Succ ec)).1 ≠ a ∧ (u (fin4Succ ec)).2 ≠ a := by
        have hnot : ec ∉ Finset.univ.filter (fun k : Fin 3 =>
            (u (fin4Succ k)).1 = a ∨ (u (fin4Succ k)).2 = a) := by
          rw [hea_eq]; simp [heca]
        simpa [not_or] using hnot
      have hne_b_ec : (u (fin4Succ ec)).1 ≠ b ∧ (u (fin4Succ ec)).2 ≠ b := by
        have hnot : ec ∉ Finset.univ.filter (fun k : Fin 3 =>
            (u (fin4Succ k)).1 = b ∨ (u (fin4Succ k)).2 = b) := by
          rw [heb_eq]; simp [hecb]
        simpa [not_or] using hnot
      have had : a ≠ d := by
        dsimp only [d]; rcases hea_mem with h1 | h2
        · simp [h1]; exact fun h => hval.1 (fin4Succ ea) (h1.trans h)
        · have h1 : (u (fin4Succ ea)).1 ≠ a :=
            fun h => hval.1 (fin4Succ ea) (h.trans h2.symm)
          simp [h1]; exact h1.symm
      have hbd : b ≠ d := by
        dsimp only [d]; split_ifs <;> [exact hne_b_ea.2.symm; exact hne_b_ea.1.symm]
      have hbc : b ≠ c := by
        dsimp only [c]; rcases heb_mem with h1 | h2
        · simp [h1]; exact fun h => hval.1 (fin4Succ eb) (h1.trans h)
        · have h1 : (u (fin4Succ eb)).1 ≠ b :=
            fun h => hval.1 (fin4Succ eb) (h.trans h2.symm)
          simp [h1]; exact h1.symm
      have hac : a ≠ c := by
        dsimp only [c]; split_ifs <;> [exact hne_a_eb.2.symm; exact hne_a_eb.1.symm]
      -- Edge ec cannot hit a or b, and has two distinct endpoints in edge4Verts u \ {a, b} (size 2!)
      have hrem2 : (((edge4Verts u).erase a).erase b).card = 2 := by
        have ha_m : a ∈ edge4Verts u := Finset.mem_image.mpr ⟨(0, false), Finset.mem_univ _, rfl⟩
        have hb_m : b ∈ edge4Verts u := Finset.mem_image.mpr ⟨(0, true), Finset.mem_univ _, rfl⟩
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb_m⟩),
          Finset.card_erase_of_mem ha_m, hcard]
      have hec_eq_rem : ((edge4Verts u).erase a).erase b =
          {(u (fin4Succ ec)).1, (u (fin4Succ ec)).2} := by
        symm
        refine Finset.eq_of_subset_of_card_le ?_
          (by rw [hrem2, Finset.card_pair (hval.1 (fin4Succ ec))])
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_erase.mpr ⟨hne_b_ec.1, Finset.mem_erase.mpr ⟨hne_a_ec.1,
            Finset.mem_image.mpr ⟨(fin4Succ ec, false), Finset.mem_univ _, rfl⟩⟩⟩
        · exact Finset.mem_erase.mpr ⟨hne_b_ec.2, Finset.mem_erase.mpr ⟨hne_a_ec.2,
            Finset.mem_image.mpr ⟨(fin4Succ ec, true), Finset.mem_univ _, rfl⟩⟩⟩
      -- Both c and d belong to this 2-element set, and c ≠ d (else the other vertex of ec has count 1!)
      have hc_in_rem : c ∈ ({(u (fin4Succ ec)).1, (u (fin4Succ ec)).2} : Finset (Fin n)) := by
        rw [← hec_eq_rem]
        refine Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, ?_⟩⟩
        unfold edge4Verts; dsimp only [c]; split_ifs
        · exact Finset.mem_image.mpr ⟨(fin4Succ eb, true), Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨(fin4Succ eb, false), Finset.mem_univ _, rfl⟩
      have hd_in_rem : d ∈ ({(u (fin4Succ ec)).1, (u (fin4Succ ec)).2} : Finset (Fin n)) := by
        rw [← hec_eq_rem]
        refine Finset.mem_erase.mpr ⟨hbd.symm, Finset.mem_erase.mpr ⟨had.symm, ?_⟩⟩
        unfold edge4Verts; dsimp only [d]; split_ifs
        · exact Finset.mem_image.mpr ⟨(fin4Succ ea, true), Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨(fin4Succ ea, false), Finset.mem_univ _, rfl⟩
      have hcd : c ≠ d := by
        intro heq_cd
        have hc2 : edgeVertCount u c = 2 := hall2 c (by
          have : c ∈ ((edge4Verts u).erase a).erase b := by rw [hec_eq_rem]; exact hc_in_rem
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp this).2).2)
        have hstep_c : ∀ e : Fin 4,
            (if (u e).1 = c then 1 else 0) + (if (u e).2 = c then 1 else 0) =
            if (u e).1 = c ∨ (u e).2 = c then 1 else 0 := by
          intro e
          by_cases h1 : (u e).1 = c
          · have h2 : (u e).2 ≠ c := fun h => hval.1 e (h1.trans h.symm)
            simp [h1, h2]
          · by_cases h2 : (u e).2 = c <;> simp [h1, h2]
        have hge3 : 3 ≤ edgeVertCount u c := by
          have hea_c' : (u (fin4Succ ea)).1 = c ∨ (u (fin4Succ ea)).2 = c := by
            rw [heq_cd]; dsimp only [d]; split_ifs <;> simp
          have heb_c' : (u (fin4Succ eb)).1 = c ∨ (u (fin4Succ eb)).2 = c := by
            dsimp only [c]; split_ifs <;> simp
          have hec_c' : (u (fin4Succ ec)).1 = c ∨ (u (fin4Succ ec)).2 = c := by
            simpa [Eq.comm] using hc_in_rem
          rw [edgeVertCount_eq_sum_pairs]
          simp_rw [hstep_c]
          rw [sum_fin4_eq_zero_plus_succ]
          have h3 : (∑ k : Fin 3, if (u (fin4Succ k)).1 = c ∨ (u (fin4Succ k)).2 = c then 1 else 0) = 3 := by
            have hall_k : ∀ k : Fin 3,
                (if (u (fin4Succ k)).1 = c ∨ (u (fin4Succ k)).2 = c then 1 else 0) = 1 := by
              intro k
              rcases fin3_exhaust heab heca hecb k with rfl | rfl | rfl
              · exact if_pos hea_c'
              · exact if_pos heb_c'
              · exact if_pos hec_c'
            simp_rw [hall_k]; simp
          omega
        omega
      have hec_cd : u (fin4Succ ec) = (c, d) ∨ u (fin4Succ ec) = (d, c) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in_rem hd_in_rem
        rcases hc_in_rem with h1 | h1 <;> rcases hd_in_rem with h2 | h2
        · exact absurd (h1.trans h2.symm) hcd
        · left; exact Prod.ext h1.symm h2.symm
        · right; exact Prod.ext h2.symm h1.symm
        · exact absurd (h1.trans h2.symm) hcd
      let o : Fin 3 → Bool := fun i =>
        match i with
        | ⟨0, _⟩ => decide ((u (fin4Succ ea)).1 = a)
        | ⟨1, _⟩ => decide ((u (fin4Succ eb)).1 = b)
        | ⟨2, _⟩ => decide ((u (fin4Succ ec)).1 = c)
      have hne_cd_pair : (d, c) ≠ (c, d) := fun h => hcd (congrArg Prod.fst h).symm
      refine ⟨⟨(a, b, c, d), ((ea, eb), o)⟩, ?_, ?_⟩
      · simp [quadSet, cfgSet, dirPairs, hab, hac, had, hbc, hbd, hcd, heab]
      · funext e; dsimp only [mkU, mkEdge]
        by_cases he0 : e = 0
        · subst he0; simp [a, b]
        · rw [if_neg he0]
          by_cases hea' : e = fin4Succ ea
          · rw [if_pos hea', hea']; dsimp only [o, d]
            rcases hea_mem with h1 | h2
            · simp only [h1, decide_true, ↓reduceIte]; exact Prod.ext h1.symm rfl
            · have h1 : (u (fin4Succ ea)).1 ≠ a :=
                fun h => hval.1 (fin4Succ ea) (h.trans h2.symm)
              simp only [h1, decide_false, ↓reduceIte, Bool.false_eq_true]
              exact Prod.ext rfl h2.symm
          · rw [if_neg hea']
            by_cases heb' : e = fin4Succ eb
            · rw [if_pos heb', heb']; dsimp only [o, c]
              rcases heb_mem with h1 | h2
              · simp only [h1, decide_true, ↓reduceIte]; exact Prod.ext h1.symm rfl
              · have h1 : (u (fin4Succ eb)).1 ≠ b :=
                  fun h => hval.1 (fin4Succ eb) (h.trans h2.symm)
                simp only [h1, decide_false, ↓reduceIte, Bool.false_eq_true]
                exact Prod.ext rfl h2.symm
            · rw [if_neg heb']
              have hec' : e = fin4Succ ec := by
                obtain ⟨k, hk_eq⟩ := fin4_exists_pred he0
                rcases fin3_exhaust heab heca hecb k with rfl | rfl | rfl
                · exact absurd hk_eq hea'
                · exact absurd hk_eq heb'
                · exact hk_eq
              rw [hec']; dsimp only [o]
              rcases hec_cd with h | h <;> simp [h, hcd, hcd.symm]
    · intro ⟨⟨a, b, c, d⟩, ⟨⟨ea, eb⟩, o⟩⟩ hp
      simp only [Finset.mem_product, quadSet, cfgSet, dirPairs, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true] at hp
      rcases hp with ⟨hq, heab⟩
      have hA : ∏ e : Fin 4, C (A (mkU ((a, b, c, d), ((ea, eb), o)) e).1
          (mkU ((a, b, c, d), ((ea, eb), o)) e).2) =
          C (A a b * A b c * A c d * A d a) := by
        have hmk : ∀ p q dir, A (mkEdge p q dir).1 (mkEdge p q dir).2 = A p q := by
          intro p q dir; cases dir <;> simp [mkEdge, hsym q p]
        fin_cases ea <;> fin_cases eb <;> try (exfalso; exact heab rfl)
        all_goals
          rw [Fin.prod_univ_four]
          dsimp only [mkU, fin4Succ]
          simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, hmk, ← map_mul]
          congr 1; rw [hsym d a]; try ring
      have hmu : ∏ x : Fin n, muPoly (edgeVertCount (mkU ((a, b, c, d), ((ea, eb), o))) x) =
          (muPoly 2) ^ 4 := by
        have hprod : ∏ x : Fin n, muPoly (edgeVertCount (mkU ((a, b, c, d), ((ea, eb), o))) x) =
            ∏ _x ∈ ({a, b, c, d} : Finset (Fin n)), muPoly 2 := by
          rw [← Finset.prod_subset (Finset.subset_univ ({a, b, c, d} : Finset (Fin n)))]
          · refine Finset.prod_congr rfl fun x hx => ?_
            rw [hcnt_mk a b c d hq ea eb heab o x, if_pos (by simpa using hx)]
          · intro x _ hx
            rw [hcnt_mk a b c d hq ea eb heab o x, if_neg (by simpa using hx)]; rfl
        rw [hprod, Finset.prod_const,
          Finset.card_insert_of_notMem (by simp [hq.1, hq.2.1, hq.2.2.1]),
          Finset.card_insert_of_notMem (by simp [hq.2.2.2.1, hq.2.2.2.2.1]),
          Finset.card_pair hq.2.2.2.2.2]
      rw [hA, hmu]
  rw [hbij, ← Finset.sum_mul, Finset.sum_product]
  have hdp : dirPairs.card = 6 := by decide
  have hcfg : cfgSet.card = 48 := by
    dsimp only [cfgSet]; rw [Finset.card_product, hdp]; simp
  have hsum : ∑ q ∈ quadSet, ∑ _cfg ∈ cfgSet,
      C (A q.1 q.2.1 * A q.2.1 q.2.2.1 * A q.2.2.1 q.2.2.2 * A q.2.2.2 q.1) =
      C (48 * (invU A - 2 * invR A + invF A)) := by
    simp only [Finset.sum_const, hcfg, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum, ← map_sum]
    rw [show (48 : ℝ[X]) = C 48 from (map_ofNat C 48).symm, ← map_mul]
    congr 1
    rw [show (48 : ℝ) * ∑ q ∈ quadSet,
        A q.1 q.2.1 * A q.2.1 q.2.2.1 * A q.2.2.1 q.2.2.2 * A q.2.2.2 q.1 =
        48 * (invU A - 2 * invR A + invF A) by
      congr 1
      rw [← sum_distinct4_cycle hsym hdiag]
      dsimp only [quadSet]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.sum_prod_type]]
  rw [hsum]

/-- Master 4-edge polynomial evaluation (Eq. 1 in polynomial form). -/
private theorem edge4_poly_sum {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0) :
    ∑ u : Fin 4 → Fin n × Fin n,
      (∏ e : Fin 4, C (A (u e).1 (u e).2)) * ∏ x : Fin n, muPoly (edgeVertCount u x) =
    let vP : ℝ[X] := 4 * X
    let pP : ℝ[X] := 8 * X * (1 - X)
    let qP : ℝ[X] := 16 * X * (1 + X) ^ 2 - 96 * X ^ 2
    C (12 * (invS A) ^ 2 + 48 * invU A) * vP ^ 4 +
    C (48 * invR A) * qP * vP ^ 2 +
    C (8 * invF A) * qP ^ 2 +
    C (96 * invT A) * pP ^ 2 * vP := by
  let S_val := Finset.univ.filter (fun u : Fin 4 → Fin n × Fin n => validEdge4 u)
  have hdrop : ∑ u : Fin 4 → Fin n × Fin n,
      (∏ e : Fin 4, C (A (u e).1 (u e).2)) * ∏ x : Fin n, muPoly (edgeVertCount u x) =
      ∑ u ∈ S_val,
        (∏ e : Fin 4, C (A (u e).1 (u e).2)) * ∏ x : Fin n, muPoly (edgeVertCount u x) := by
    rw [← Finset.sum_subset (Finset.subset_univ S_val)]
    intro u _ hu
    have hnv : ¬ validEdge4 u := fun hv => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hv⟩)
    simp only [validEdge4, not_and_or, not_forall, not_ne_iff] at hnv
    rcases hnv with ⟨e, he⟩ | ⟨x, hx⟩
    · have h0 : ∏ e' : Fin 4, C (A (u e').1 (u e').2) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ e) (by rw [he, hdiag, map_zero])
      rw [h0, zero_mul]
    · have h0 : ∏ y : Fin n, muPoly (edgeVertCount u y) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ x) (by rw [hx]; rfl)
      rw [h0, mul_zero]
  rw [hdrop]
  -- Partition S_val into the 5 disjoint classes
  let f : (Fin 4 → Fin n × Fin n) → ℝ[X] := fun u =>
    (∏ e : Fin 4, C (A (u e).1 (u e).2)) * ∏ x : Fin n, muPoly (edgeVertCount u x)
  have hsplit : ∑ u ∈ S_val, f u =
      (∑ u ∈ Finset.univ.filter (fun u => validEdge4 u ∧ (edge4Verts u).card = 2), f u) +
      (∑ u ∈ Finset.univ.filter (fun u => validEdge4 u ∧ (edge4Verts u).card = 3 ∧
          ∃ a, edgeVertCount u a = 4), f u) +
      (∑ u ∈ Finset.univ.filter (fun u => validEdge4 u ∧ (edge4Verts u).card = 3 ∧
          ¬ ∃ a, edgeVertCount u a = 4), f u) +
      (∑ u ∈ Finset.univ.filter (fun u => validEdge4 u ∧ (edge4Verts u).card = 4 ∧
          ∃ e : Fin 4, e ≠ 0 ∧ (u e = u 0 ∨ u e = ((u 0).2, (u 0).1))), f u) +
      (∑ u ∈ Finset.univ.filter (fun u => validEdge4 u ∧ (edge4Verts u).card = 4 ∧
          ∀ e : Fin 4, e ≠ 0 → u e ≠ u 0 ∧ u e ≠ ((u 0).2, (u 0).1)), f u) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not S_val (fun u => (edge4Verts u).card = 2) f).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not
      (S_val.filter fun u => ¬ (edge4Verts u).card = 2) (fun u => (edge4Verts u).card = 3) f).symm
    have h3 := (Finset.sum_filter_add_sum_filter_not
      ((S_val.filter fun u => ¬ (edge4Verts u).card = 2).filter fun u => (edge4Verts u).card = 3)
      (fun u => ∃ a, edgeVertCount u a = 4) f).symm
    have h4 := (Finset.sum_filter_add_sum_filter_not
      ((S_val.filter fun u => ¬ (edge4Verts u).card = 2).filter fun u => ¬ (edge4Verts u).card = 3)
      (fun u => ∃ e : Fin 4, e ≠ 0 ∧ (u e = u 0 ∨ u e = ((u 0).2, (u 0).1))) f).symm
    rw [h1, h2, h3, h4]
    have e1 : S_val.filter (fun u => (edge4Verts u).card = 2) =
        Finset.univ.filter (fun u => validEdge4 u ∧ (edge4Verts u).card = 2) := by
      ext u; simp [S_val]
    have e2 : ((S_val.filter fun u => ¬ (edge4Verts u).card = 2).filter fun u =>
        (edge4Verts u).card = 3).filter (fun u => ∃ a, edgeVertCount u a = 4) =
        Finset.univ.filter (fun u => validEdge4 u ∧ (edge4Verts u).card = 3 ∧
          ∃ a, edgeVertCount u a = 4) := by
      ext u; simp only [S_val, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨⟨hv, _⟩, h3'⟩, hex⟩ => ⟨hv, h3', hex⟩,
        fun ⟨hv, h3', hex⟩ => ⟨⟨⟨hv, by omega⟩, h3'⟩, hex⟩⟩
    have e3 : ((S_val.filter fun u => ¬ (edge4Verts u).card = 2).filter fun u =>
        (edge4Verts u).card = 3).filter (fun u => ¬ ∃ a, edgeVertCount u a = 4) =
        Finset.univ.filter (fun u => validEdge4 u ∧ (edge4Verts u).card = 3 ∧
          ¬ ∃ a, edgeVertCount u a = 4) := by
      ext u; simp only [S_val, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨⟨hv, _⟩, h3'⟩, hex⟩ => ⟨hv, h3', hex⟩,
        fun ⟨hv, h3', hex⟩ => ⟨⟨⟨hv, by omega⟩, h3'⟩, hex⟩⟩
    have e4 : ((S_val.filter fun u => ¬ (edge4Verts u).card = 2).filter fun u =>
        ¬ (edge4Verts u).card = 3).filter
          (fun u => ∃ e : Fin 4, e ≠ 0 ∧ (u e = u 0 ∨ u e = ((u 0).2, (u 0).1))) =
        Finset.univ.filter (fun u => validEdge4 u ∧ (edge4Verts u).card = 4 ∧
          ∃ e : Fin 4, e ≠ 0 ∧ (u e = u 0 ∨ u e = ((u 0).2, (u 0).1))) := by
      ext u; simp only [S_val, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨hv, h2'⟩, h3'⟩, he⟩
        have h4' := validEdge4_card_mem hv
        exact ⟨hv, by omega, he⟩
      · rintro ⟨hv, h4', he⟩
        exact ⟨⟨⟨hv, by omega⟩, by omega⟩, he⟩
    have e5 : ((S_val.filter fun u => ¬ (edge4Verts u).card = 2).filter fun u =>
        ¬ (edge4Verts u).card = 3).filter
          (fun u => ¬ ∃ e : Fin 4, e ≠ 0 ∧ (u e = u 0 ∨ u e = ((u 0).2, (u 0).1))) =
        Finset.univ.filter (fun u => validEdge4 u ∧ (edge4Verts u).card = 4 ∧
          ∀ e : Fin 4, e ≠ 0 → u e ≠ u 0 ∧ u e ≠ ((u 0).2, (u 0).1)) := by
      ext u; simp only [S_val, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨hv, h2'⟩, h3'⟩, hne⟩
        have h4' := validEdge4_card_mem hv
        push_neg at hne
        exact ⟨hv, by omega, hne⟩
      · rintro ⟨hv, h4', hall⟩
        exact ⟨⟨⟨hv, by omega⟩, by omega⟩, by push_neg; exact hall⟩
    rw [e1, e2, e3, e4, e5]; ring
  rw [hsplit, edge4_sum_P2 hsym hdiag, edge4_sum_P422 hsym hdiag, edge4_sum_P332 hsym hdiag,
    edge4_sum_P4A hsym hdiag, edge4_sum_P4B hsym hdiag]
  dsimp only [muPoly]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

/-! ### Final Slice Moment Formulas (Eq. 2) -/

/-- Slice second moment: `E[((1/2) xᵀ A x)^2] = V_2 * s / 2`. -/
theorem sliceExpect_quad_sq {m : ℕ} (hm : 4 ≤ m) {A : Fin (2 * m) → Fin (2 * m) → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0)
    (hrow : ∀ i, ∑ j : Fin (2 * m), A i j = 0) :
    sliceExpect m (fun x => ((1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j) ^ 2) =
      sliceV m 2 * invS A / 2 := by
  let Q : (Fin (2 * m) → ℝ) → ℝ := fun x => ∑ i, ∑ j, A i j * x i * x j
  let P_gen : ℝ[X] := ∑ P ∈ (Finset.univ : Finset (Fin (2 * m))).powerset,
    C ((Q (signOfSubset m P)) ^ 2) * X ^ P.card
  -- Compute (1 + X)^4 * P_gen via zPoly
  have hgen_mul : (1 + X) ^ 4 * P_gen =
      (1 + X) ^ 4 * (C (2 * invS A) * ((1 + X) ^ (2 * m - 4) * (4 * X) ^ 2)) := by
    dsimp only [P_gen]
    rw [Finset.mul_sum]
    have hstep : ∀ P : Finset (Fin (2 * m)),
        (1 + X) ^ 4 * (C ((Q (signOfSubset m P)) ^ 2) * X ^ P.card) =
        X ^ P.card * ∑ u : Fin 2 → Fin (2 * m) × Fin (2 * m),
          (∏ e : Fin 2, C (A (u e).1 (u e).2)) *
          ∏ p : Fin 2 × Bool, zPoly (if edgeEndpoint u p ∈ P then 1 else -1) := by
      intro P
      have hsq : (1 + X) ^ 4 * C ((Q (signOfSubset m P)) ^ 2) =
          ((1 + X) ^ 2 * C (Q (signOfSubset m P))) ^ 2 := by
        rw [mul_pow, ← pow_mul, map_pow]
      rw [← mul_assoc, hsq, quad_zPoly_eq hsym hrow (signOfSubset m P), mul_comm _ (X ^ P.card)]
      congr 1
      have hsq_sum : (∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
            C (A i j) * zPoly (signOfSubset m P i) * zPoly (signOfSubset m P j)) ^ 2 =
          ∑ u : Fin 2 → Fin (2 * m) × Fin (2 * m),
            (∏ e : Fin 2, C (A (u e).1 (u e).2)) *
            ∏ p : Fin 2 × Bool, zPoly (if edgeEndpoint u p ∈ P then 1 else -1) := by
        have h1 : (∑ p : Fin (2 * m) × Fin (2 * m),
              C (A p.1 p.2) * zPoly (signOfSubset m P p.1) * zPoly (signOfSubset m P p.2)) ^ 2 =
            ∑ u : Fin 2 → Fin (2 * m) × Fin (2 * m),
              ∏ e : Fin 2, (C (A (u e).1 (u e).2) *
                zPoly (signOfSubset m P (u e).1) * zPoly (signOfSubset m P (u e).2)) := by
          rw [sq, Fintype.sum_mul_sum]
          symm
          let heq : (Fin 2 → Fin (2 * m) × Fin (2 * m)) ≃
              (Fin (2 * m) × Fin (2 * m)) × (Fin (2 * m) × Fin (2 * m)) :=
            { toFun := fun u => (u 0, u 1)
              invFun := fun p e => if e = 0 then p.1 else p.2
              left_inv := fun u => by funext e; fin_cases e <;> rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          rw [Fintype.sum_equiv heq _ (fun p =>
            (C (A p.1.1 p.1.2) * zPoly (signOfSubset m P p.1.1) * zPoly (signOfSubset m P p.1.2)) *
            (C (A p.2.1 p.2.2) * zPoly (signOfSubset m P p.2.1) * zPoly (signOfSubset m P p.2.2)))
            (fun u => by rw [Fin.prod_univ_two]; rfl)]
          exact Fintype.sum_prod_type _
        rw [← Fintype.sum_prod_type', h1]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Fin.prod_univ_two, Fin.prod_univ_two, Fintype.prod_prod_type, Fin.prod_univ_two,
          Fintype.prod_bool, Fintype.prod_bool]
        dsimp only [edgeEndpoint, signOfSubset]
        simp only [↓reduceIte, Bool.false_eq_true]
        ring
      exact hsq_sum
    rw [Finset.sum_congr rfl fun P _ => hstep P]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ u : Fin 2 → Fin (2 * m) × Fin (2 * m),
        (∑ P ∈ (Finset.univ : Finset (Fin (2 * m))).powerset,
          X ^ P.card * ((∏ e : Fin 2, C (A (u e).1 (u e).2)) *
            ∏ p : Fin 2 × Bool, zPoly (if edgeEndpoint u p ∈ P then 1 else -1))) =
        (1 + X) ^ (2 * m) * ((∏ e : Fin 2, C (A (u e).1 (u e).2)) *
          ∏ x : Fin (2 * m), muPoly (edgeVertCount u x)) := by
      intro u
      by_cases hloop : ∀ e : Fin 2, (u e).1 ≠ (u e).2
      · have hpull : ∀ P : Finset (Fin (2 * m)),
            X ^ P.card * ((∏ e : Fin 2, C (A (u e).1 (u e).2)) *
              ∏ p : Fin 2 × Bool, zPoly (if edgeEndpoint u p ∈ P then 1 else -1)) =
            (∏ e : Fin 2, C (A (u e).1 (u e).2)) *
              (X ^ P.card * ∏ p : Fin 2 × Bool, zPoly (if edgeEndpoint u p ∈ P then 1 else -1)) :=
          fun _ => by ring
        simp_rw [hpull, ← Finset.mul_sum]
        have hcnt : ∀ i : Fin (2 * m),
            (Finset.univ.filter (fun p : Fin 2 × Bool => edgeEndpoint u p = i)).card ≤ 4 :=
          fun i => (edgeVertCount_le u hloop i).trans (by omega)
        -- Adapt poly_sum_prod_zPoly to index type Fin 2 × Bool via equiv to Fin 4
        have hfib : ∑ P ∈ (Finset.univ : Finset (Fin (2 * m))).powerset,
            X ^ P.card * ∏ p : Fin 2 × Bool, zPoly (if edgeEndpoint u p ∈ P then 1 else -1) =
            (1 + X) ^ (2 * m) * ∏ x : Fin (2 * m), muPoly (edgeVertCount u x) := by
          have hpg : ∀ P : Finset (Fin (2 * m)),
              X ^ P.card * ∏ p : Fin 2 × Bool, zPoly (if edgeEndpoint u p ∈ P then 1 else -1) =
              (∏ i ∈ P, X * (2 : ℝ[X]) ^ edgeVertCount u i) *
              (∏ i ∈ Finset.univ \ P, ((-2 : ℝ[X]) * X) ^ edgeVertCount u i) := by
            intro P
            have hf : ∏ p : Fin 2 × Bool, zPoly (if edgeEndpoint u p ∈ P then 1 else -1) =
                ∏ i : Fin (2 * m), (zPoly (if i ∈ P then 1 else -1)) ^ edgeVertCount u i := by
              rw [← Finset.prod_fiberwise_of_maps_to (g := edgeEndpoint u) (t := Finset.univ)
                (fun _ _ => Finset.mem_univ _)]
              refine Finset.prod_congr rfl fun i _ => ?_
              have hc : ∀ p ∈ Finset.univ.filter (fun p : Fin 2 × Bool => edgeEndpoint u p = i),
                  zPoly (if edgeEndpoint u p ∈ P then 1 else -1) = zPoly (if i ∈ P then 1 else -1) :=
                fun p hp => by rw [(Finset.mem_filter.mp hp).2]
              rw [Finset.prod_congr rfl hc, Finset.prod_const]; rfl
            rw [hf]
            have hun : (Finset.univ : Finset (Fin (2 * m))) = P ∪ (Finset.univ \ P) := by
              ext i; simp
            conv_lhs => rw [hun, Finset.prod_union Finset.disjoint_sdiff]
            rw [← mul_assoc]
            congr 1
            · rw [Finset.prod_mul_distrib, Finset.prod_const]
              congr 1
              refine Finset.prod_congr rfl fun i hi => by rw [if_pos hi, zPoly_one]
            · refine Finset.prod_congr rfl fun i hi => by
                rw [if_neg (Finset.mem_sdiff.mp hi).2, zPoly_neg_one]
          rw [Finset.sum_congr rfl fun P _ => hpg P, ← Finset.prod_add]
          have hfac := Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) =>
            single_coord_poly_moment (edgeVertCount u i) (hcnt i)
          rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hfib]; ring
      · push_neg at hloop; obtain ⟨e, he⟩ := hloop
        have h0 : ∏ e' : Fin 2, C (A (u e').1 (u e').2) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ e) (by rw [he, hdiag, map_zero])
        simp [h0]
    simp_rw [hinner, ← Finset.mul_sum, edge2_poly_sum hsym hdiag]
    have hpow : (1 + (X : ℝ[X])) ^ (2 * m) = (1 + X) ^ 4 * (1 + X) ^ (2 * m - 4) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; ring
  have h1X_ne : (1 + (X : ℝ[X])) ^ 4 ≠ 0 := by
    refine pow_ne_zero 4 fun h => ?_
    have := congrArg (fun p : ℝ[X] => p.coeff 0) h
    simp at this
  have hP_eq : P_gen = C (2 * invS A) * ((1 + X) ^ (2 * m - 4) * (4 * X) ^ 2) :=
    mul_left_cancel₀ h1X_ne hgen_mul
  -- Extract coeff m of P_gen
  have hcoeff_lhs : P_gen.coeff m = ∑ x ∈ balancedSlice m, (Q x) ^ 2 := by
    dsimp only [P_gen]
    rw [finset_sum_coeff, sum_balancedSlice_eq_powersetCard]
    have hterm : ∀ P : Finset (Fin (2 * m)),
        (C ((Q (signOfSubset m P)) ^ 2) * X ^ P.card).coeff m =
        if P.card = m then (Q (signOfSubset m P)) ^ 2 else 0 := by
      intro P
      rw [coeff_C_mul_X_pow]
      by_cases h : P.card = m
      · rw [if_pos h.symm, if_pos h]
      · rw [if_neg (Ne.symm h), if_neg h]
    simp_rw [hterm, ← Finset.sum_filter]
    congr 1; ext P; simp [Finset.mem_powersetCard]
  have hcoeff_rhs : (C (2 * invS A) * ((1 + X) ^ (2 * m - 4) * (4 * X) ^ 2)).coeff m =
      2 * invS A * ((4 : ℝ) ^ 2 * (Nat.choose (2 * m - 4) (m - 2) : ℝ)) := by
    rw [coeff_C_mul]
    have h2 := coeff_pow_one_add_X_mul_four_X_pow m 2 (by omega)
    simpa [show 2 * 2 = 4 by omega] using congrArg (2 * invS A * ·) h2
  have hsum_eq : ∑ x ∈ balancedSlice m, (Q x) ^ 2 =
      2 * invS A * ((4 : ℝ) ^ 2 * (Nat.choose (2 * m - 4) (m - 2) : ℝ)) := by
    rw [← hcoeff_lhs, hP_eq, hcoeff_rhs]
  unfold sliceExpect sliceV
  rw [card_balancedSlice]
  have hscale : ∑ x ∈ balancedSlice m, ((1 / 2 : ℝ) * Q x) ^ 2 =
      (1 / 4 : ℝ) * ∑ x ∈ balancedSlice m, (Q x) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
  change (∑ x ∈ balancedSlice m, ((1 / 2 : ℝ) * Q x) ^ 2) / (Nat.choose (2 * m) m : ℝ) = _
  rw [hscale, hsum_eq, show 2 * 2 = 4 by omega]
  ring

/-- Slice fourth moment (Eq. 2):
`E[((1/2) xᵀ A x)^4] / V_4 = (3/4) s^2 + 3 U - (6 + 12/d) R + (2 + 8(d+5)/(d(d+2))) F - (24/d) T`
where `d = 2m - 6`. -/
theorem sliceExpect_quad_pow_four_div {m : ℕ} (hm : 4 ≤ m) {A : Fin (2 * m) → Fin (2 * m) → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0)
    (hrow : ∀ i, ∑ j : Fin (2 * m), A i j = 0) :
    let d : ℝ := 2 * (m : ℝ) - 6
    sliceExpect m (fun x => ((1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j) ^ 4) / sliceV m 4 =
      (3 / 4 : ℝ) * (invS A) ^ 2 + 3 * invU A -
      (6 + 12 / d) * invR A +
      (2 + 8 * (d + 5) / (d * (d + 2))) * invF A -
      (24 / d) * invT A := by
  intro d
  let Q : (Fin (2 * m) → ℝ) → ℝ := fun x => ∑ i, ∑ j, A i j * x i * x j
  let P_gen : ℝ[X] := ∑ P ∈ (Finset.univ : Finset (Fin (2 * m))).powerset,
    C ((Q (signOfSubset m P)) ^ 4) * X ^ P.card
  -- Express RHS of edge4_poly_sum in powers of (1+X)^(2m - 2j) * (4X)^j for j ∈ {2, 3, 4}
  let B4 : ℝ[X] := (1 + X) ^ (2 * m - 8) * (4 * X) ^ 4
  let B3 : ℝ[X] := (1 + X) ^ (2 * m - 6) * (4 * X) ^ 3
  let B2 : ℝ[X] := (1 + X) ^ (2 * m - 4) * (4 * X) ^ 2
  let R_poly : ℝ[X] :=
    C (12 * (invS A) ^ 2 + 48 * invU A - 288 * invR A + 288 * invF A - 384 * invT A) * B4 +
    C (192 * invR A - 384 * invF A + 384 * invT A) * B3 +
    C (128 * invF A) * B2
  have hgen_mul : (1 + X) ^ 8 * P_gen = (1 + X) ^ 8 * R_poly := by
    dsimp only [P_gen]
    rw [Finset.mul_sum]
    have hstep : ∀ P : Finset (Fin (2 * m)),
        (1 + X) ^ 8 * (C ((Q (signOfSubset m P)) ^ 4) * X ^ P.card) =
        X ^ P.card * ∑ u : Fin 4 → Fin (2 * m) × Fin (2 * m),
          (∏ e : Fin 4, C (A (u e).1 (u e).2)) *
          ∏ p : Fin 4 × Bool, zPoly (if edgeEndpoint u p ∈ P then 1 else -1) := by
      intro P
      have hq4 : (1 + X) ^ 8 * C ((Q (signOfSubset m P)) ^ 4) =
          ((1 + X) ^ 2 * C (Q (signOfSubset m P))) ^ 4 := by
        rw [mul_pow, ← pow_mul, map_pow]
      rw [← mul_assoc, hq4, quad_zPoly_eq hsym hrow (signOfSubset m P), mul_comm _ (X ^ P.card)]
      congr 1
      have hpow4 : (∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
            C (A i j) * zPoly (signOfSubset m P i) * zPoly (signOfSubset m P j)) ^ 4 =
          ∑ u : Fin 4 → Fin (2 * m) × Fin (2 * m),
            (∏ e : Fin 4, C (A (u e).1 (u e).2)) *
            ∏ p : Fin 4 × Bool, zPoly (if edgeEndpoint u p ∈ P then 1 else -1) := by
        let g : Fin (2 * m) × Fin (2 * m) → ℝ[X] := fun p =>
          C (A p.1 p.2) * zPoly (signOfSubset m P p.1) * zPoly (signOfSubset m P p.2)
        have h1 : (∑ p : Fin (2 * m) × Fin (2 * m), g p) ^ 4 =
            ∑ u : Fin 4 → Fin (2 * m) × Fin (2 * m), ∏ e : Fin 4, g (u e) := by
          have hpow : (∑ p : Fin (2 * m) × Fin (2 * m), g p) ^ 4 =
              ∏ _e : Fin 4, ∑ p : Fin (2 * m) × Fin (2 * m), g p := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [hpow, Fintype.prod_sum]
        rw [← Fintype.sum_prod_type', h1]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [g]
        rw [Fin.prod_univ_four, Fin.prod_univ_four, Fintype.prod_prod_type, Fin.prod_univ_four,
          Fintype.prod_bool, Fintype.prod_bool, Fintype.prod_bool, Fintype.prod_bool]
        dsimp only [edgeEndpoint, signOfSubset]
        simp only [↓reduceIte, Bool.false_eq_true]
        ring
      exact hpow4
    rw [Finset.sum_congr rfl fun P _ => hstep P]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ u : Fin 4 → Fin (2 * m) × Fin (2 * m),
        (∑ P ∈ (Finset.univ : Finset (Fin (2 * m))).powerset,
          X ^ P.card * ((∏ e : Fin 4, C (A (u e).1 (u e).2)) *
            ∏ p : Fin 4 × Bool, zPoly (if edgeEndpoint u p ∈ P then 1 else -1))) =
        (1 + X) ^ (2 * m) * ((∏ e : Fin 4, C (A (u e).1 (u e).2)) *
          ∏ x : Fin (2 * m), muPoly (edgeVertCount u x)) := by
      intro u
      by_cases hloop : ∀ e : Fin 4, (u e).1 ≠ (u e).2
      · have hpull : ∀ P : Finset (Fin (2 * m)),
            X ^ P.card * ((∏ e : Fin 4, C (A (u e).1 (u e).2)) *
              ∏ p : Fin 4 × Bool, zPoly (if edgeEndpoint u p ∈ P then 1 else -1)) =
            (∏ e : Fin 4, C (A (u e).1 (u e).2)) *
              (X ^ P.card * ∏ p : Fin 4 × Bool, zPoly (if edgeEndpoint u p ∈ P then 1 else -1)) :=
          fun _ => by ring
        simp_rw [hpull, ← Finset.mul_sum]
        have hcnt : ∀ i : Fin (2 * m), edgeVertCount u i ≤ 4 := edgeVertCount_le u hloop
        have hfib : ∑ P ∈ (Finset.univ : Finset (Fin (2 * m))).powerset,
            X ^ P.card * ∏ p : Fin 4 × Bool, zPoly (if edgeEndpoint u p ∈ P then 1 else -1) =
            (1 + X) ^ (2 * m) * ∏ x : Fin (2 * m), muPoly (edgeVertCount u x) := by
          have hpg : ∀ P : Finset (Fin (2 * m)),
              X ^ P.card * ∏ p : Fin 4 × Bool, zPoly (if edgeEndpoint u p ∈ P then 1 else -1) =
              (∏ i ∈ P, X * (2 : ℝ[X]) ^ edgeVertCount u i) *
              (∏ i ∈ Finset.univ \ P, ((-2 : ℝ[X]) * X) ^ edgeVertCount u i) := by
            intro P
            have hf : ∏ p : Fin 4 × Bool, zPoly (if edgeEndpoint u p ∈ P then 1 else -1) =
                ∏ i : Fin (2 * m), (zPoly (if i ∈ P then 1 else -1)) ^ edgeVertCount u i := by
              rw [← Finset.prod_fiberwise_of_maps_to (g := edgeEndpoint u) (t := Finset.univ)
                (fun _ _ => Finset.mem_univ _)]
              refine Finset.prod_congr rfl fun i _ => ?_
              have hc : ∀ p ∈ Finset.univ.filter (fun p : Fin 4 × Bool => edgeEndpoint u p = i),
                  zPoly (if edgeEndpoint u p ∈ P then 1 else -1) = zPoly (if i ∈ P then 1 else -1) :=
                fun p hp => by rw [(Finset.mem_filter.mp hp).2]
              rw [Finset.prod_congr rfl hc, Finset.prod_const]; rfl
            rw [hf]
            have hun : (Finset.univ : Finset (Fin (2 * m))) = P ∪ (Finset.univ \ P) := by
              ext i; simp
            conv_lhs => rw [hun, Finset.prod_union Finset.disjoint_sdiff]
            rw [← mul_assoc]
            congr 1
            · rw [Finset.prod_mul_distrib, Finset.prod_const]
              congr 1
              refine Finset.prod_congr rfl fun i hi => by rw [if_pos hi, zPoly_one]
            · refine Finset.prod_congr rfl fun i hi => by
                rw [if_neg (Finset.mem_sdiff.mp hi).2, zPoly_neg_one]
          rw [Finset.sum_congr rfl fun P _ => hpg P, ← Finset.prod_add]
          have hfac := Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) =>
            single_coord_poly_moment (edgeVertCount u i) (hcnt i)
          rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hfib]; ring
      · push_neg at hloop; obtain ⟨e, he⟩ := hloop
        have h0 : ∏ e' : Fin 4, C (A (u e').1 (u e').2) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ e) (by rw [he, hdiag, map_zero])
        simp [h0]
    simp_rw [hinner, ← Finset.mul_sum, edge4_poly_sum hsym hdiag]
    -- Factor out (1+X)^(2m - 8) so both sides are explicit polynomials in X and (1+X)
    have hp2m : (1 + (X : ℝ[X])) ^ (2 * m) = (1 + X) ^ 8 * (1 + X) ^ (2 * m - 8) := by
      rw [← pow_add]; congr 1; omega
    have hp6 : (1 + (X : ℝ[X])) ^ (2 * m - 6) = (1 + X) ^ 2 * (1 + X) ^ (2 * m - 8) := by
      rw [← pow_add]; congr 1; omega
    have hp4 : (1 + (X : ℝ[X])) ^ (2 * m - 4) = (1 + X) ^ 4 * (1 + X) ^ (2 * m - 8) := by
      rw [← pow_add]; congr 1; omega
    dsimp only [R_poly, B4, B3, B2]
    rw [hp2m, hp6, hp4]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  have h1X_ne : (1 + (X : ℝ[X])) ^ 8 ≠ 0 := by
    refine pow_ne_zero 8 fun h => ?_
    have := congrArg (fun p : ℝ[X] => p.coeff 0) h
    simp at this
  have hP_eq : P_gen = R_poly := mul_left_cancel₀ h1X_ne hgen_mul
  -- Extract coeff m on both sides
  have hcoeff_lhs : P_gen.coeff m = ∑ x ∈ balancedSlice m, (Q x) ^ 4 := by
    dsimp only [P_gen]
    rw [finset_sum_coeff, sum_balancedSlice_eq_powersetCard]
    have hterm : ∀ P : Finset (Fin (2 * m)),
        (C ((Q (signOfSubset m P)) ^ 4) * X ^ P.card).coeff m =
        if P.card = m then (Q (signOfSubset m P)) ^ 4 else 0 := by
      intro P
      rw [coeff_C_mul_X_pow]
      by_cases h : P.card = m
      · rw [if_pos h.symm, if_pos h]
      · rw [if_neg (Ne.symm h), if_neg h]
    simp_rw [hterm, ← Finset.sum_filter]
    congr 1; ext P; simp [Finset.mem_powersetCard]
  have hB4 : B4.coeff m = sliceV m 4 * (Nat.choose (2 * m) m : ℝ) := by
    unfold sliceV
    have hch : (Nat.choose (2 * m) m : ℝ) ≠ 0 :=
      ne_of_gt (by exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m))
    rw [div_mul_cancel₀ _ hch]
    simpa [B4, show 2 * 4 = 8 by omega] using coeff_pow_one_add_X_mul_four_X_pow m 4 (by omega)
  have hB3 : B3.coeff m = sliceV m 3 * (Nat.choose (2 * m) m : ℝ) := by
    unfold sliceV
    have hch : (Nat.choose (2 * m) m : ℝ) ≠ 0 :=
      ne_of_gt (by exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m))
    rw [div_mul_cancel₀ _ hch]
    simpa [B3, show 2 * 3 = 6 by omega] using coeff_pow_one_add_X_mul_four_X_pow m 3 (by omega)
  have hB2 : B2.coeff m = sliceV m 2 * (Nat.choose (2 * m) m : ℝ) := by
    unfold sliceV
    have hch : (Nat.choose (2 * m) m : ℝ) ≠ 0 :=
      ne_of_gt (by exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m))
    rw [div_mul_cancel₀ _ hch]
    simpa [B2, show 2 * 2 = 4 by omega] using coeff_pow_one_add_X_mul_four_X_pow m 2 (by omega)
  have hcoeff_rhs : R_poly.coeff m =
      ((12 * (invS A) ^ 2 + 48 * invU A - 288 * invR A + 288 * invF A - 384 * invT A) * sliceV m 4 +
       (192 * invR A - 384 * invF A + 384 * invT A) * sliceV m 3 +
       (128 * invF A) * sliceV m 2) * (Nat.choose (2 * m) m : ℝ) := by
    dsimp only [R_poly]
    rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, hB4, hB3, hB2]
    ring
  have hsum_eq : ∑ x ∈ balancedSlice m, (Q x) ^ 4 =
      ((12 * (invS A) ^ 2 + 48 * invU A - 288 * invR A + 288 * invF A - 384 * invT A) * sliceV m 4 +
       (192 * invR A - 384 * invF A + 384 * invT A) * sliceV m 3 +
       (128 * invF A) * sliceV m 2) * (Nat.choose (2 * m) m : ℝ) := by
    rw [← hcoeff_lhs, hP_eq, hcoeff_rhs]
  -- Divide by 16 * C(2m, m) * V_4 and substitute V_3/V_4 = (d-1)/d, V_2/V_3 = (d+1)/(d+2)
  have hch : (Nat.choose (2 * m) m : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m))
  have hV4_ne : sliceV m 4 ≠ 0 := ne_of_gt (sliceV_pos (by omega : 4 ≤ m))
  have hV3_ne : sliceV m 3 ≠ 0 := ne_of_gt (sliceV_pos (by omega : 3 ≤ m))
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hd_ne : d ≠ 0 := by dsimp only [d]; linarith
  have hd2_ne : d + 2 ≠ 0 := by dsimp only [d]; linarith
  have hr34 : sliceV m 3 = ((d - 1) / d) * sliceV m 4 := by
    have h := sliceV_ratio_3_4 hm
    have heq : (2 * (m : ℝ) - 7) / (2 * (m : ℝ) - 6) = (d - 1) / d := by dsimp only [d]; ring
    rw [heq] at h
    exact (div_eq_iff hV4_ne).mp h
  have hr23 : sliceV m 2 = ((d + 1) / (d + 2)) * sliceV m 3 := by
    have h := sliceV_ratio_2_3 hm
    have heq : (2 * (m : ℝ) - 5) / (2 * (m : ℝ) - 4) = (d + 1) / (d + 2) := by dsimp only [d]; ring
    rw [heq] at h
    exact (div_eq_iff hV3_ne).mp h
  have hscale : ∑ x ∈ balancedSlice m, ((1 / 2 : ℝ) * Q x) ^ 4 =
      (1 / 16 : ℝ) * ∑ x ∈ balancedSlice m, (Q x) ^ 4 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
  unfold sliceExpect
  rw [card_balancedSlice]
  change (∑ x ∈ balancedSlice m, ((1 / 2 : ℝ) * Q x) ^ 4) / (Nat.choose (2 * m) m : ℝ) / sliceV m 4 = _
  rw [hscale, hsum_eq, hr23, hr34]
  field_simp
  ring

end BalancedSliceKurtosis
