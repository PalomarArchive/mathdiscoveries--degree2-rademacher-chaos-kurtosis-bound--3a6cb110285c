/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Degree2RademacherChaos.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Matrix Cauchy-Schwarz Bounds for Hollow Symmetric Weights

Establishes the row-erased pairwise Cauchy-Schwarz bound
`(W²)ᵢₖ² ≤ (dᵢ - Wᵢₖ²)(dₖ - Wᵢₖ²)` and sums over `i ≠ k` to obtain
`O + 3 D ≤ t² + Q` with equality on `J_n - I_n`.
-/

@[expose] public section

namespace Degree2RademacherChaos.Internal

/-- Row square-sum `d_i = ∑_j W_ij²` written out as a sum with one term removed. -/
theorem sum_sq_erase_eq (n : ℕ) (W : Fin n → Fin n → ℝ) (i k : Fin n) :
    (∑ j : Fin n, (if j = k then (0 : ℝ) else W i j) ^ 2) =
      (∑ j : Fin n, W i j ^ 2) - W i k ^ 2 := by
  have hpt : ∀ j : Fin n, (if j = k then (0 : ℝ) else W i j) ^ 2 =
      W i j ^ 2 - (if k = j then W i j ^ 2 else 0) := by
    intro j
    by_cases h : j = k
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]; ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

/-- Pairwise Cauchy–Schwarz on rows `i ≠ k` with the shared edge `ik` removed:
`(W²)_ik² ≤ (d_i - W_ik²)(d_k - W_ik²)`. -/
theorem hollow_pair_cauchy_schwarz (n : ℕ) (W : Fin n → Fin n → ℝ)
    (hW : IsHollowSym W) (i k : Fin n) (hik : i ≠ k) :
    (∑ j : Fin n, W i j * W j k) ^ 2 ≤
      ((∑ j : Fin n, W i j ^ 2) - W i k ^ 2) *
        ((∑ j : Fin n, W k j ^ 2) - W i k ^ 2) := by
  have hprod : ∀ j : Fin n, W i j * W j k =
      (if j = k then (0 : ℝ) else W i j) * (if j = i then (0 : ℝ) else W k j) := by
    intro j
    by_cases h1 : j = k
    · subst h1; rw [hW.2 j]; simp
    · by_cases h2 : j = i
      · subst h2; rw [hW.2 j]; simp
      · rw [if_neg h1, if_neg h2, hW.1 j k]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun j => if j = k then (0 : ℝ) else W i j)
    (fun j => if j = i then (0 : ℝ) else W k j)
  rw [sum_sq_erase_eq n W i k, sum_sq_erase_eq n W k i, hW.1 k i] at hcs
  calc (∑ j : Fin n, W i j * W j k) ^ 2
      = (∑ j : Fin n, (if j = k then (0 : ℝ) else W i j) *
          (if j = i then (0 : ℝ) else W k j)) ^ 2 := by
        congr 1; exact Finset.sum_congr rfl (fun j _ => hprod j)
    _ ≤ _ := hcs

/-- `∑_{i,k} W_ik² d_k = D` (column sums equal row sums by symmetry). -/
theorem hollow_sum_sq_mul_col (n : ℕ) (W : Fin n → Fin n → ℝ)
    (hW : IsHollowSym W) :
    (∑ i : Fin n, ∑ k : Fin n, W i k ^ 2 * ∑ j : Fin n, W k j ^ 2) =
      ∑ i : Fin n, (∑ j : Fin n, W i j ^ 2) ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Finset.sum_mul, sq]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by rw [hW.1 i k])

/-- `∑_{i,k} W_ik² d_i = D`. -/
theorem hollow_sum_sq_mul_row (n : ℕ) (W : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ k : Fin n, W i k ^ 2 * ∑ j : Fin n, W i j ^ 2) =
      ∑ i : Fin n, (∑ j : Fin n, W i j ^ 2) ^ 2 := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_mul, sq]

/-- Four-index inequality: `O + 3D ≤ t² + Q` for hollow
symmetric `W`; equality on `J_n - I_n`. -/
theorem hollow_four_index_sos_bound (n : ℕ) (W : Fin n → Fin n → ℝ)
    (hW : IsHollowSym W) :
    (∑ i : Fin n, ∑ k : Fin n, if i = k then 0 else (∑ j : Fin n, W i j * W j k) ^ 2)
        + 3 * ∑ i : Fin n, (∑ j : Fin n, W i j ^ 2) ^ 2 ≤
      (∑ i : Fin n, ∑ j : Fin n, W i j ^ 2) ^ 2 + ∑ i : Fin n, ∑ j : Fin n, W i j ^ 4 := by
  obtain ⟨d, hd⟩ : ∃ d : Fin n → ℝ, d = fun i => ∑ j : Fin n, W i j ^ 2 := ⟨_, rfl⟩
  have hdi : ∀ i : Fin n, (∑ j : Fin n, W i j ^ 2) = d i := by
    intro i; rw [hd]
  -- pointwise bound, with the diagonal absorbed
  have hpt : ∀ i k : Fin n,
      (if i = k then 0 else (∑ j : Fin n, W i j * W j k) ^ 2) ≤
        d i * d k - W i k ^ 2 * d k - W i k ^ 2 * d i + W i k ^ 4
          - (if i = k then d i ^ 2 else 0) := by
    intro i k
    by_cases h : i = k
    · subst h; rw [if_pos rfl, if_pos rfl, hW.2 i]; ring_nf; exact le_rfl
    · rw [if_neg h, if_neg h, sub_zero]
      have := hollow_pair_cauchy_schwarz n W hW i k h
      rw [hdi i, hdi k] at this
      linarith
  have hO : (∑ i : Fin n, ∑ k : Fin n,
      if i = k then 0 else (∑ j : Fin n, W i j * W j k) ^ 2) ≤
      ∑ i : Fin n, ∑ k : Fin n,
        (d i * d k - W i k ^ 2 * d k - W i k ^ 2 * d i + W i k ^ 4
          - (if i = k then d i ^ 2 else 0)) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => hpt i k))
  have hR : (∑ i : Fin n, ∑ k : Fin n,
        (d i * d k - W i k ^ 2 * d k - W i k ^ 2 * d i + W i k ^ 4
          - (if i = k then d i ^ 2 else 0))) =
      (∑ i : Fin n, ∑ k : Fin n, d i * d k)
        - (∑ i : Fin n, ∑ k : Fin n, W i k ^ 2 * d k)
        - (∑ i : Fin n, ∑ k : Fin n, W i k ^ 2 * d i)
        + (∑ i : Fin n, ∑ k : Fin n, W i k ^ 4)
        - (∑ i : Fin n, ∑ k : Fin n, if i = k then d i ^ 2 else 0) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin n, ∑ k : Fin n, d i * d k) = (∑ i : Fin n, d i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  have h2 : (∑ i : Fin n, ∑ k : Fin n, W i k ^ 2 * d k) =
      ∑ i : Fin n, d i ^ 2 := by
    have := hollow_sum_sq_mul_col n W hW
    simp only [hdi] at this
    exact this
  have h3 : (∑ i : Fin n, ∑ k : Fin n, W i k ^ 2 * d i) =
      ∑ i : Fin n, d i ^ 2 := by
    have := hollow_sum_sq_mul_row n W
    simp only [hdi] at this
    exact this
  have h4 : (∑ i : Fin n, ∑ k : Fin n, if i = k then d i ^ 2 else 0) =
      ∑ i : Fin n, d i ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_ite_eq]; simp
  rw [hR, h1, h2, h3, h4] at hO
  simp only [hdi]
  linarith

end Degree2RademacherChaos.Internal
