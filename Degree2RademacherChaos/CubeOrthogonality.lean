/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Degree2RademacherChaos.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Boolean-Cube Orthogonality and Exact Second Moment of `chaos2`

Establishes coordinate-flip sign cancellation, orthogonality of degree-2
Rademacher characters `ε_i ε_j` (`i < j`), and the exact identity
`moment2 W = ∑_{i < j} W_{ij}²`.
-/

@[expose] public section

namespace Degree2RademacherChaos.Internal

/-- Flip coordinate `p` of a Boolean vector. -/
def flipAt {n : ℕ} (p : Fin n) (ε : Fin n → Bool) : Fin n → Bool :=
  Function.update ε p (!ε p)

theorem flipAt_flipAt {n : ℕ} (p : Fin n) (ε : Fin n → Bool) :
    flipAt p (flipAt p ε) = ε := by
  funext x
  unfold flipAt
  rw [Function.update_apply, Function.update_apply]
  by_cases h : x = p
  · subst h; simp
  · rw [if_neg h, Function.update_apply, if_neg h]

theorem sign_flipAt {n : ℕ} (p x : Fin n) (ε : Fin n → Bool) :
    sign (flipAt p ε x) = if x = p then -sign (ε x) else sign (ε x) := by
  unfold flipAt
  rw [Function.update_apply]
  by_cases h : x = p
  · subst h
    rw [if_pos rfl, if_pos rfl]
    cases ε x <;> simp [sign]
  · rw [if_neg h, if_neg h]

/-- The coordinate flip as an involutive equivalence of the cube. -/
def flipEquiv {n : ℕ} (p : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := flipAt p
  invFun := flipAt p
  left_inv := flipAt_flipAt p
  right_inv := flipAt_flipAt p

/-- A function that changes sign under one coordinate flip sums to zero. -/
theorem sum_eq_zero_of_flip_neg {n : ℕ} (p : Fin n)
    (F : (Fin n → Bool) → ℝ) (hF : ∀ ε, F (flipAt p ε) = -F ε) :
    ∑ ε, F ε = 0 := by
  have h1 : ∑ ε, F (flipEquiv p ε) = ∑ ε, F ε := Equiv.sum_comp (flipEquiv p) F
  have h2 : ∑ ε, F (flipEquiv p ε) = -∑ ε, F ε := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun ε _ => hF ε)
  linarith

/-- Orthogonality of degree-2 characters `ε_i ε_j` and `ε_k ε_l` (`i < j`, `k < l`). -/
theorem sum_sign_four {n : ℕ} (i j k l : Fin n) (hij : i < j) (hkl : k < l) :
    ∑ ε : Fin n → Bool, sign (ε i) * sign (ε j) * sign (ε k) * sign (ε l) =
      if i = k ∧ j = l then (2 : ℝ) ^ n else 0 := by
  by_cases he : i = k ∧ j = l
  · rw [if_pos he]
    obtain ⟨rfl, rfl⟩ := he
    have hpt : ∀ ε : Fin n → Bool,
        sign (ε i) * sign (ε j) * sign (ε i) * sign (ε j) = 1 := by
      intro ε; cases ε i <;> cases ε j <;> norm_num [sign]
    simp [hpt, Fintype.card_pi, Fintype.card_bool]
  · rw [if_neg he]
    by_cases hi : i ≠ k ∧ i ≠ l
    · apply sum_eq_zero_of_flip_neg i
      intro ε
      rw [sign_flipAt, sign_flipAt, sign_flipAt, sign_flipAt,
        if_pos (rfl : i = i), if_neg (ne_of_lt hij).symm,
        if_neg (Ne.symm hi.1), if_neg (Ne.symm hi.2)]
      ring
    · have h1 : i.val < j.val := hij
      have h2 : k.val < l.val := hkl
      have he' : ¬(i.val = k.val ∧ j.val = l.val) :=
        fun h => he ⟨Fin.ext h.1, Fin.ext h.2⟩
      have hi' : i.val = k.val ∨ i.val = l.val := by
        by_contra hc
        push Not at hc
        exact hi ⟨fun h => hc.1 (congrArg Fin.val h),
          fun h => hc.2 (congrArg Fin.val h)⟩
      have hjk : k ≠ j := fun h => by have := congrArg Fin.val h; omega
      have hjl : l ≠ j := fun h => by have := congrArg Fin.val h; omega
      apply sum_eq_zero_of_flip_neg j
      intro ε
      rw [sign_flipAt, sign_flipAt, sign_flipAt, sign_flipAt,
        if_neg (ne_of_lt hij), if_pos (rfl : j = j), if_neg hjk, if_neg hjl]
      ring

/-- Product of two truncated summands of `chaos2` as one guarded term. -/
theorem chaos2_term_mul {n : ℕ} (W : Fin n → Fin n → ℝ) (ε : Fin n → Bool)
    (i j k l : Fin n) :
    (if i < j then W i j * sign (ε i) * sign (ε j) else 0) *
        (if k < l then W k l * sign (ε k) * sign (ε l) else 0) =
      if i < j ∧ k < l then
        W i j * W k l * (sign (ε i) * sign (ε j) * sign (ε k) * sign (ε l))
      else 0 := by
  by_cases h1 : i < j <;> by_cases h2 : k < l
  · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]; ring
  · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]; ring
  · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 h.1)]; ring
  · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 h.1)]; ring

/-- Expansion of `chaos2 W ε ^ 2` as a four-index sum. -/
theorem chaos2_sq_expand {n : ℕ} (W : Fin n → Fin n → ℝ) (ε : Fin n → Bool) :
    chaos2 W ε ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        if i < j ∧ k < l then
          W i j * W k l * (sign (ε i) * sign (ε j) * sign (ε k) * sign (ε l))
        else 0 := by
  unfold chaos2
  rw [sq]
  simp_rw [Finset.sum_mul, Finset.mul_sum, chaos2_term_mul]

/-- **Exact second moment:** `E_ε[f_W(ε)²] = ∑_{i<j} W_ij²`. -/
theorem moment2_eq {n : ℕ} (W : Fin n → Fin n → ℝ) :
    moment2 W = ∑ i : Fin n, ∑ j : Fin n, if i < j then W i j ^ 2 else 0 := by
  unfold moment2
  simp_rw [chaos2_sq_expand]
  -- move the cube sum innermost
  have hcomm : (∑ ε : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      ∑ l : Fin n, if i < j ∧ k < l then
        W i j * W k l * (sign (ε i) * sign (ε j) * sign (ε k) * sign (ε l))
      else 0) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ∑ ε : Fin n → Bool, if i < j ∧ k < l then
          W i j * W k l * (sign (ε i) * sign (ε j) * sign (ε k) * sign (ε l))
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_comm]
  rw [hcomm]
  have hinner : ∀ i j k l : Fin n,
      (∑ ε : Fin n → Bool, if i < j ∧ k < l then
          W i j * W k l * (sign (ε i) * sign (ε j) * sign (ε k) * sign (ε l))
        else 0) =
      if k = i ∧ l = j then (if i < j then W i j ^ 2 * (2 : ℝ) ^ n else 0)
      else 0 := by
    intro i j k l
    by_cases hc : i < j ∧ k < l
    · simp_rw [if_pos hc]
      rw [← Finset.mul_sum, sum_sign_four i j k l hc.1 hc.2]
      by_cases he : i = k ∧ j = l
      · obtain ⟨rfl, rfl⟩ := he
        rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, if_pos hc.1]; ring
      · rw [if_neg he, if_neg (fun h => he ⟨h.1.symm, h.2.symm⟩)]; ring
    · simp_rw [if_neg hc]
      rw [Finset.sum_const_zero]
      by_cases he : k = i ∧ l = j
      · obtain ⟨rfl, rfl⟩ := he
        rw [if_pos ⟨rfl, rfl⟩, if_neg (fun h => hc ⟨h, h⟩)]
      · rw [if_neg he]
  simp_rw [hinner]
  have hcol : ∀ i j : Fin n,
      (∑ k : Fin n, ∑ l : Fin n,
        if k = i ∧ l = j then (if i < j then W i j ^ 2 * (2 : ℝ) ^ n else 0)
        else 0) = if i < j then W i j ^ 2 * (2 : ℝ) ^ n else 0 := by
    intro i j
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · rw [if_pos ⟨rfl, rfl⟩]
    · intro b _ hb; rw [if_neg (fun h => hb h.2)]
    · intro h; exact absurd (Finset.mem_univ j) h
    · intro b _ hb
      exact Finset.sum_eq_zero (fun l _ => if_neg (fun h => hb h.1))
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [hcol]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : i < j
  · rw [if_pos h, if_pos h]; field_simp
  · rw [if_neg h, if_neg h, mul_zero]

end Degree2RademacherChaos.Internal
