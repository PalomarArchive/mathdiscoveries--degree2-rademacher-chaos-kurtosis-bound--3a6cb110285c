/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Degree2RademacherChaos.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Degree-1 Khintchine Moments of Linear Rademacher Forms

Establishes `E[h²] = ∑ vᵢ²` and `E[h⁴] = 3 (∑ vᵢ²)² - 2 ∑ vᵢ⁴` for linear
Rademacher forms `h(ε) = ∑ vᵢ εᵢ` by induction on coordinate dimension.
-/

@[expose] public section

namespace Degree2RademacherChaos.Internal

/-- Split a sum over `{±1}^{n+1}` on the first coordinate. -/
theorem cube_sum_cons {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    (∑ ε : Fin (n + 1) → Bool, g ε) =
      (∑ ε : Fin n → Bool, g (Fin.cons true ε)) +
      (∑ ε : Fin n → Bool, g (Fin.cons false ε)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv]

/-- The uniform average of the constant `1` over the cube is `1`. -/
theorem cube_avg_one (n : ℕ) :
    (1 / (2 : ℝ) ^ n) * ∑ _ε : Fin n → Bool, (1 : ℝ) = 1 := by
  simp [Fintype.card_pi, Fintype.card_bool]

/-- Peeling the first coordinate off a linear Rademacher form. -/
theorem linSum_cons {n : ℕ} (v : Fin (n + 1) → ℝ) (b : Bool) (ε : Fin n → Bool) :
    (∑ i : Fin (n + 1), v i * sign ((Fin.cons b ε : Fin (n + 1) → Bool) i)) =
      v 0 * sign b + ∑ i : Fin n, v i.succ * sign (ε i) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- Joint second and fourth moments of `h(ε) = ∑ v_i ε_i` on `{±1}^n`. -/
theorem linSum_moments (n : ℕ) : ∀ v : Fin n → ℝ,
    ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, (∑ i : Fin n, v i * sign (ε i)) ^ 2 =
        ∑ a : Fin n, v a ^ 2) ∧
    ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, (∑ i : Fin n, v i * sign (ε i)) ^ 4 =
        3 * (∑ a : Fin n, v a ^ 2) ^ 2 - 2 * ∑ a : Fin n, v a ^ 4) := by
  induction n with
  | zero => intro v; simp
  | succ m ih =>
    intro v
    obtain ⟨ih2, ih4⟩ := ih (fun i => v i.succ)
    have h1 := cube_avg_one m
    have hst : sign true = 1 := rfl
    have hsf : sign false = -1 := rfl
    have e2 : (∑ ε : Fin (m + 1) → Bool, (∑ i : Fin (m + 1), v i * sign (ε i)) ^ 2) =
        ∑ ε : Fin m → Bool,
          (2 * (v 0 ^ 2 * 1) + 2 * (∑ i : Fin m, v i.succ * sign (ε i)) ^ 2) := by
      rw [cube_sum_cons, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun ε _ => ?_)
      rw [linSum_cons, linSum_cons, hst, hsf]
      ring
    have e4 : (∑ ε : Fin (m + 1) → Bool, (∑ i : Fin (m + 1), v i * sign (ε i)) ^ 4) =
        ∑ ε : Fin m → Bool,
          (2 * (v 0 ^ 4 * 1) + 12 * (v 0 ^ 2 * (∑ i : Fin m, v i.succ * sign (ε i)) ^ 2)
            + 2 * (∑ i : Fin m, v i.succ * sign (ε i)) ^ 4) := by
      rw [cube_sum_cons, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun ε _ => ?_)
      rw [linSum_cons, linSum_cons, hst, hsf]
      ring
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at e2 e4
    have hpow : (1 / (2 : ℝ) ^ (m + 1)) = (1 / 2) * (1 / (2 : ℝ) ^ m) := by
      rw [pow_succ]; ring
    rw [e2, e4, hpow]
    simp only [Fin.sum_univ_succ (f := fun a => v a ^ 2), Fin.sum_univ_succ (f := fun a => v a ^ 4)]
    refine ⟨?_, ?_⟩
    · linear_combination (v 0 ^ 2) * h1 + ih2
    · linear_combination (v 0 ^ 4) * h1 + 6 * (v 0 ^ 2) * ih2 + ih4

/-- Explicit-sum form: degree-1 Khintchine fourth moment
`E[(∑ v_i ε_i)⁴] = 3 (∑ v_i²)² - 2 ∑ v_i⁴`. -/
theorem linSum_moment4 {n : ℕ} (v : Fin n → ℝ) :
    (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, (∑ i : Fin n, v i * sign (ε i)) ^ 4 =
      3 * (∑ a : Fin n, v a ^ 2) ^ 2 - 2 * ∑ a : Fin n, v a ^ 4 :=
  (linSum_moments n v).2

/-- Degree-1 Khintchine second moment `E[(∑ v_i ε_i)²] = ∑ v_i²`. -/
theorem linSum_moment2 {n : ℕ} (v : Fin n → ℝ) :
    (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, (∑ i : Fin n, v i * sign (ε i)) ^ 2 =
      ∑ a : Fin n, v a ^ 2 :=
  (linSum_moments n v).1

end Degree2RademacherChaos.Internal
