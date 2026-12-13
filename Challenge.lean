/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Palomar Challenge Specification: Degree-2 Rademacher Chaos Kurtosis Bound

Defines the homogeneous degree-2 Rademacher chaos on `{-1, +1}^n` for hollow
symmetric real weight matrices `W` and states all six compared theorems.
-/

@[expose] public section

namespace Degree2RademacherChaos

/-- Sign function mapping `Bool` to `±1` in `ℝ`. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- A real `n × n` matrix `W` is hollow symmetric if `W i j = W j i` and `W i i = 0`. -/
def IsHollowSym {n : ℕ} (W : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, W i j = W j i) ∧ (∀ i, W i i = 0)

/-- Homogeneous degree-2 Rademacher chaos `f_W(ε) = ∑_{i < j} W_{ij} ε_i ε_j`. -/
def chaos2 {n : ℕ} (W : Fin n → Fin n → ℝ) (ε : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then W i j * sign (ε i) * sign (ε j) else 0

/-- Second moment `E_ε[f_W(ε)²]` on `{±1}^n`. -/
noncomputable def moment2 {n : ℕ} (W : Fin n → Fin n → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, (chaos2 W ε) ^ 2

/-- Fourth moment `E_ε[f_W(ε)⁴]` on `{±1}^n`. -/
noncomputable def moment4 {n : ℕ} (W : Fin n → Fin n → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, (chaos2 W ε) ^ 4

/-- Complete-graph uniform weight matrix `W_{ij} = 1` for `i ≠ j` and `0` on the diagonal. -/
def completeW (n : ℕ) : Fin n → Fin n → ℝ :=
  fun i j => if i = j then 0 else 1

/-- Main theorem: sharp finite-dimensional kurtosis bound for every `n ≥ 2` and
hollow symmetric real weight matrix `W`. -/
theorem degree2_rademacher_chaos_kurtosis_le
    (n : ℕ) (hn : 2 ≤ n)
    (W : Fin n → Fin n → ℝ) (hW : IsHollowSym W) :
    ((n : ℝ) * ((n : ℝ) - 1)) * moment4 W ≤
      (15 * (n : ℝ) ^ 2 - 63 * (n : ℝ) + 68) * (moment2 W) ^ 2 := by
  sorry

/-- Universal exact sharpness for all `n ≥ 2` on the complete-graph uniform chaos `completeW n`. -/
theorem complete_graph_sharp_all_n (n : ℕ) (hn : 2 ≤ n) :
    IsHollowSym (completeW n) ∧
    ((n : ℝ) * ((n : ℝ) - 1)) * moment4 (completeW n) =
      (15 * (n : ℝ) ^ 2 - 63 * (n : ℝ) + 68) * (moment2 (completeW n)) ^ 2 := by
  sorry

/-- Direct `n = 2` kurtosis bound. The statement is the one-sided inequality;
its proof computes `2 · moment4 W = 2 · (moment2 W)²` internally, but this
declaration exports only `≤` and cannot be used as a rewrite equality. -/
theorem degree2_rademacher_chaos_kurtosis_n2
    (W : Fin 2 → Fin 2 → ℝ) (hW : IsHollowSym W) :
    ((2 : ℝ) * ((2 : ℝ) - 1)) * moment4 W ≤
      (15 * (2 : ℝ) ^ 2 - 63 * (2 : ℝ) + 68) * (moment2 W) ^ 2 := by
  sorry

/-- Direct `n = 3` kurtosis bound (`6 · moment4 W ≤ 14 · (moment2 W)²`). -/
theorem degree2_rademacher_chaos_kurtosis_n3
    (W : Fin 3 → Fin 3 → ℝ) (hW : IsHollowSym W) :
    ((3 : ℝ) * ((3 : ℝ) - 1)) * moment4 W ≤
      (15 * (3 : ℝ) ^ 2 - 63 * (3 : ℝ) + 68) * (moment2 W) ^ 2 := by
  sorry

/-- Scalar inequality: for every `n ≥ 3`, the sharp Rademacher ceiling
`(15 n² - 63 n + 68) / (n (n - 1))` is strictly below
`(15 n² - 39 n + 36) / (n (n - 1))`. Informally the right side is the kurtosis
of the Gaussian quadratic form `(1/2) gᵀ (J_n - I_n) g`; that identification is
not part of this statement. -/
theorem gaussian_chaos_exceeds_all_n_ge_3 (n : ℕ) (hn : 3 ≤ n) :
    (15 * (n : ℝ) ^ 2 - 63 * (n : ℝ) + 68) / ((n : ℝ) * ((n : ℝ) - 1)) <
      (15 * (n : ℝ) ^ 2 - 39 * (n : ℝ) + 36) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  sorry

/-- Strict failure of separate spectral/degree decoupling at `n = 4`: this
compared existential statement asserts existence of a hollow symmetric `4 × 4`
weight matrix `W` with `A = 2` and `6 ∑ d_j² - 4 ∑ W_{ij}⁴ < 64 / 3` (witnessed
internally in the proof by the perfect matching `M₂` with value `16 < 64 / 3`). -/
theorem decoupled_degree_penalty_fails_n4 :
    ∃ W : Fin 4 → Fin 4 → ℝ,
      IsHollowSym W ∧
      (∑ i : Fin 4, ∑ j : Fin 4, if i < j then (W i j) ^ 2 else 0) = 2 ∧
      6 * (∑ j : Fin 4, (∑ i : Fin 4, (W i j) ^ 2) ^ 2) -
        4 * (∑ i : Fin 4, ∑ j : Fin 4, if i < j then (W i j) ^ 4 else 0) <
        ((24 * (4 : ℝ) - 32) / (4 * 3)) *
          (∑ i : Fin 4, ∑ j : Fin 4, if i < j then (W i j) ^ 2 else 0) ^ 2 := by
  sorry

end Degree2RademacherChaos
