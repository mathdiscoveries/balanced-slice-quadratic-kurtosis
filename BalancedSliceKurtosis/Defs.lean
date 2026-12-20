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
import Mathlib.Algebra.BigOperators.Ring.Finset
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

/-! ### Basic Properties of the Balanced Sign Slice -/

theorem mem_balancedSlice {m : ℕ} {x : Fin (2 * m) → ℝ} :
    x ∈ balancedSlice m ↔ (∀ i, x i = -1 ∨ x i = 1) ∧ ∑ i : Fin (2 * m), x i = 0 := by
  unfold balancedSlice
  simp [Finset.mem_filter, Fintype.mem_piFinset]

theorem sq_eq_one_of_mem_balancedSlice {m : ℕ} {x : Fin (2 * m) → ℝ}
    (hx : x ∈ balancedSlice m) (i : Fin (2 * m)) : x i ^ 2 = 1 := by
  rcases (mem_balancedSlice.mp hx).1 i with h | h <;> rw [h] <;> norm_num

/-- Sign vector with `+1` on `P` and `-1` off `P`. -/
noncomputable def signOfSubset (m : ℕ) (P : Finset (Fin (2 * m))) : Fin (2 * m) → ℝ :=
  fun i => if i ∈ P then 1 else -1

/-- Positive-coordinate subset of a sign vector. -/
noncomputable def posSetOfSign (m : ℕ) (x : Fin (2 * m) → ℝ) : Finset (Fin (2 * m)) :=
  letI := Classical.decEq ℝ
  Finset.univ.filter (fun i => x i = 1)

theorem sum_signOfSubset (m : ℕ) (P S : Finset (Fin (2 * m))) :
    ∑ i ∈ S, signOfSubset m P i = 2 * ((P ∩ S).card : ℝ) - (S.card : ℝ) := by
  have hsplit : ∑ i ∈ S, signOfSubset m P i =
      ∑ i ∈ S, (if i ∈ P then (2 : ℝ) else 0) - ∑ _i ∈ S, (1 : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold signOfSubset
    split_ifs <;> ring
  rw [hsplit, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt : ∑ i ∈ S, (if i ∈ P then (2 : ℝ) else 0) =
      2 * ((S.filter (· ∈ P)).card : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hfilt]
  have heq : S.filter (· ∈ P) = P ∩ S := by
    ext i; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
  rw [heq]

theorem signOfSubset_mem_balancedSlice_iff (m : ℕ) (P : Finset (Fin (2 * m))) :
    signOfSubset m P ∈ balancedSlice m ↔ P.card = m := by
  rw [mem_balancedSlice]
  have hsign : ∀ i : Fin (2 * m), signOfSubset m P i = -1 ∨ signOfSubset m P i = 1 := fun i => by
    unfold signOfSubset; split_ifs <;> simp
  have hsum : ∑ i : Fin (2 * m), signOfSubset m P i = 2 * (P.card : ℝ) - (2 * m : ℝ) := by
    have h := sum_signOfSubset m P Finset.univ
    simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at h
    exact h
  constructor
  · intro ⟨_, h0⟩
    rw [hsum] at h0
    have hcast : (P.card : ℝ) = (m : ℝ) := by linarith
    exact Nat.cast_injective hcast
  · intro hcard
    refine ⟨hsign, ?_⟩
    rw [hsum, hcard]; ring

theorem posSetOfSign_signOfSubset (m : ℕ) (P : Finset (Fin (2 * m))) :
    posSetOfSign m (signOfSubset m P) = P := by
  ext i
  simp only [posSetOfSign, signOfSubset, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i ∈ P
  · simp [hi]
  · simp [hi]; norm_num

theorem signOfSubset_posSetOfSign {m : ℕ} {x : Fin (2 * m) → ℝ}
    (hx : x ∈ balancedSlice m) : signOfSubset m (posSetOfSign m x) = x := by
  funext i
  simp only [signOfSubset, posSetOfSign, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases (mem_balancedSlice.mp hx).1 i with h | h
  · rw [h]; split_ifs with h1
    · norm_num at h1
    · rfl
  · rw [h]; simp

theorem posSetOfSign_card {m : ℕ} {x : Fin (2 * m) → ℝ}
    (hx : x ∈ balancedSlice m) : (posSetOfSign m x).card = m := by
  rw [← signOfSubset_mem_balancedSlice_iff, signOfSubset_posSetOfSign hx]
  exact hx

theorem card_balancedSlice (m : ℕ) : (balancedSlice m).card = Nat.choose (2 * m) m := by
  have hbij : (balancedSlice m).card =
      (Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).card := by
    refine Finset.card_bij (fun x _ => posSetOfSign m x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, posSetOfSign_card hx⟩
    · intro x hx y hy hxy
      rw [← signOfSubset_posSetOfSign hx, ← signOfSubset_posSetOfSign hy, hxy]
    · intro P hP
      rw [Finset.mem_powersetCard] at hP
      exact ⟨signOfSubset m P, (signOfSubset_mem_balancedSlice_iff m P).mpr hP.2,
        posSetOfSign_signOfSubset m P⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem sum_balancedSlice_eq_powersetCard (m : ℕ) (f : (Fin (2 * m) → ℝ) → ℝ) :
    ∑ x ∈ balancedSlice m, f x =
      ∑ P ∈ Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m))),
        f (signOfSubset m P) := by
  symm
  refine Finset.sum_bij (fun P _ => signOfSubset m P) ?_ ?_ ?_ ?_
  · intro P hP
    rw [Finset.mem_powersetCard] at hP
    exact (signOfSubset_mem_balancedSlice_iff m P).mpr hP.2
  · intro P _ Q _ hPQ
    have := congrArg (posSetOfSign m) hPQ
    rwa [posSetOfSign_signOfSubset, posSetOfSign_signOfSubset] at this
  · intro x hx
    exact ⟨posSetOfSign m x, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, posSetOfSign_card hx⟩,
      signOfSubset_posSetOfSign hx⟩
  · intro _ _; rfl

theorem card_powersetCard_inter_eq {m : ℕ} {S : Finset (Fin (2 * m))} (hS : S.card = m)
    {k : ℕ} (hk : k ≤ m) :
    ((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter
      (fun P => (P ∩ S).card = k)).card = Nat.choose m k ^ 2 := by
  have hSc : Sᶜ.card = m := by
    have := Finset.card_compl S
    rw [Fintype.card_fin, hS] at this
    omega
  have hbij : ((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter
      (fun P => (P ∩ S).card = k)).card =
      ((Finset.powersetCard k S) ×ˢ (Finset.powersetCard (m - k) Sᶜ)).card := by
    refine Finset.card_bij (fun P _ => (P ∩ S, P \ S)) ?_ ?_ ?_
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hP
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_right, hP.2⟩, ⟨?_, ?_⟩⟩
      · intro i hi
        rw [Finset.mem_sdiff] at hi
        exact Finset.mem_compl.mpr hi.2
      · dsimp only
        have hpart := Finset.card_sdiff_add_card_inter P S
        omega
    · intro P _ Q _ hPQ
      have h1 : P ∩ S = Q ∩ S := congrArg Prod.fst hPQ
      have h2 : P \ S = Q \ S := congrArg Prod.snd hPQ
      calc P = (P \ S) ∪ (P ∩ S) := (Finset.sdiff_union_inter P S).symm
        _ = (Q \ S) ∪ (Q ∩ S) := by rw [h1, h2]
        _ = Q := Finset.sdiff_union_inter Q S
    · intro ⟨A, B⟩ hAB
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
      rcases hAB with ⟨⟨hAS, hAk⟩, ⟨hBSc, hBmk⟩⟩
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro i hiA hiB
        exact (Finset.mem_compl.mp (hBSc hiB)) (hAS hiA)
      have hinter : (A ∪ B) ∩ S = A := by
        ext i; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hiA | hiB, hiS⟩
          · exact hiA
          · exact absurd hiS (Finset.mem_compl.mp (hBSc hiB))
        · intro hiA; exact ⟨Or.inl hiA, hAS hiA⟩
      have hsdiff : (A ∪ B) \ S = B := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hiA | hiB, hniS⟩
          · exact absurd (hAS hiA) hniS
          · exact hiB
        · intro hiB; exact ⟨Or.inr hiB, Finset.mem_compl.mp (hBSc hiB)⟩
      refine ⟨A ∪ B, ?_, Prod.ext hinter hsdiff⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨?_, by rw [hinter]; exact hAk⟩
      rw [Finset.card_union_of_disjoint hdisj, hAk, hBmk]; omega
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    hS, hSc, Nat.choose_symm hk, sq]

theorem sliceExpect_halfSliceQuad_pow {m : ℕ} {S : Finset (Fin (2 * m))} (hS : S.card = m) (r : ℕ) :
    sliceExpect m (fun x => (halfSliceQuad m S x) ^ r) = extremalMoment m r := by
  unfold sliceExpect extremalMoment
  rw [card_balancedSlice, sum_balancedSlice_eq_powersetCard]
  congr 1
  have hval : ∀ P ∈ Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m))),
      (halfSliceQuad m S (signOfSubset m P)) ^ r = (sliceBlockVal m (P ∩ S).card) ^ r := by
    intro P _
    unfold halfSliceQuad sliceBlockVal
    rw [sum_signOfSubset, hS]
  rw [Finset.sum_congr rfl hval]
  have hmaps : ∀ P ∈ Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m))),
      (P ∩ S).card ∈ Finset.range (m + 1) := by
    intro P _
    rw [Finset.mem_range]
    have hle : (P ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hconst : ∀ P ∈ (Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter
      (fun P => (P ∩ S).card = k),
      (sliceBlockVal m (P ∩ S).card) ^ r = (sliceBlockVal m k) ^ r := by
    intro P hP
    rw [(Finset.mem_filter.mp hP).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    card_powersetCard_inter_eq hS hkm, Nat.cast_pow]

/-- The extremal second moment `M_2` is strictly positive for all `m ≥ 4`. -/
theorem extremalMoment_two_pos {m : ℕ} (hm : 4 ≤ m) :
    0 < extremalMoment m 2 := by
  unfold extremalMoment
  have hch : (0 : ℝ) < (Nat.choose (2 * m) m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m)
  refine div_pos ?_ hch
  have hterm_nonneg : ∀ k ∈ Finset.range (m + 1),
      0 ≤ ((Nat.choose m k : ℝ) ^ 2) * (sliceBlockVal m k) ^ 2 := fun k _ => by positivity
  have hm_mem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  have hle : ((Nat.choose m m : ℝ) ^ 2) * (sliceBlockVal m m) ^ 2 ≤
      ∑ k ∈ Finset.range (m + 1), ((Nat.choose m k : ℝ) ^ 2) * (sliceBlockVal m k) ^ 2 :=
    Finset.single_le_sum hterm_nonneg hm_mem
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hden : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hbm_pos : 0 < sliceBlockVal m m := by
    unfold sliceBlockVal
    have h4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have heq : (2 * (m : ℝ) - (m : ℝ)) ^ 2 - (m : ℝ) ^ 2 / (2 * (m : ℝ) - 1) =
        (m : ℝ) ^ 2 * (2 * (m : ℝ) - 2) / (2 * (m : ℝ) - 1) := by
      field_simp; ring
    rw [heq]
    have h2 : (0 : ℝ) < 2 * (m : ℝ) - 2 := by linarith
    positivity
  have hlast_pos : 0 < ((Nat.choose m m : ℝ) ^ 2) * (sliceBlockVal m m) ^ 2 := by
    rw [Nat.choose_self, Nat.cast_one, one_pow, one_mul]
    positivity
  linarith

end BalancedSliceKurtosis
