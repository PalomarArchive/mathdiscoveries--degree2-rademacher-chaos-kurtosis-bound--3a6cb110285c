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
# Core Definitions for Degree-2 Rademacher Chaos

Tactic-free definitions matching `Challenge.lean` identically.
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

end Degree2RademacherChaos
