/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Real.Basic

set_option autoImplicit false

@[expose] public section

namespace BalancedSliceKurtosis

open Classical in
/-- The balanced sign slice `Ω_m = {x ∈ {-1, 1}^(2m) : ∑ i, x i = 0}`. -/
noncomputable def balancedSlice (m : ℕ) : Finset (Fin (2 * m) → ℝ) :=
  (Fintype.piFinset fun _ : Fin (2 * m) => ({(-1 : ℝ), 1} : Finset ℝ)).filter
    (fun x => ∑ i : Fin (2 * m), x i = 0)

/-- Expectation of `f` under the uniform distribution on `balancedSlice m`. -/
noncomputable def sliceExpect (m : ℕ) (f : (Fin (2 * m) → ℝ) → ℝ) : ℝ :=
  (∑ x ∈ balancedSlice m, f x) / ((balancedSlice m).card : ℝ)

/-- Centered quadratic form `Q(x) = ∑_{i < j} a i j * (x i * x j + 1 / (2m - 1))`. -/
noncomputable def centeredQuadForm (m : ℕ) (a : Fin (2 * m) → Fin (2 * m) → ℝ)
    (x : Fin (2 * m) → ℝ) : ℝ :=
  ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) => i < j),
    a i j * (x i * x j + 1 / (2 * (m : ℝ) - 1))

/-- Value `b_k = (2k - m)^2 - m^2 / (2m - 1)` of a centered half-slice square with `k` pluses. -/
noncomputable def sliceBlockVal (m k : ℕ) : ℝ :=
  (2 * (k : ℝ) - (m : ℝ)) ^ 2 - (m : ℝ) ^ 2 / (2 * (m : ℝ) - 1)

/-- Extremal `r`-th moment `M_r = (∑_{k=0}^m C(m, k)^2 * b_k^r) / C(2m, m)`. -/
noncomputable def extremalMoment (m r : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (m + 1),
    ((Nat.choose m k : ℝ) ^ 2) * (sliceBlockVal m k) ^ r) /
    (Nat.choose (2 * m) m : ℝ)

/-- Centered squared half-slice sum `(∑_{i ∈ S} x i)^2 - m^2 / (2m - 1)`. -/
noncomputable def halfSliceQuad (m : ℕ) (S : Finset (Fin (2 * m)))
    (x : Fin (2 * m) → ℝ) : ℝ :=
  (∑ i ∈ S, x i) ^ 2 - (m : ℝ) ^ 2 / (2 * (m : ℝ) - 1)

/-- The extremal second moment `M_2` is strictly positive for all `m ≥ 4`. -/
theorem extremalMoment_two_pos {m : ℕ} (hm : 4 ≤ m) :
    0 < extremalMoment m 2 := by
  sorry

/-- Sharp kurtosis upper bound `E[Q(X)^4] / E[Q(X)^2]^2 ≤ M_4 / M_2^2` on the balanced sign slice. -/
theorem balanced_slice_quadratic_kurtosis_le {m : ℕ} (hm : 4 ≤ m)
    (a : Fin (2 * m) → Fin (2 * m) → ℝ)
    (hpos : 0 < sliceExpect m (fun x => (centeredQuadForm m a x) ^ 2)) :
    sliceExpect m (fun x => (centeredQuadForm m a x) ^ 4) /
        (sliceExpect m (fun x => (centeredQuadForm m a x) ^ 2)) ^ 2 ≤
      extremalMoment m 4 / (extremalMoment m 2) ^ 2 := by
  sorry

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
  sorry

end BalancedSliceKurtosis
