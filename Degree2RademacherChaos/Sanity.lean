/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Sanity Tests and Hypothesis-Satisfiability Witnesses

Covers affirmative and negative tests for each of the 6 specification
definitions in `Challenge.lean` (internal helper definitions are not tested
here) and explicit hypothesis-satisfiability witnesses for every
binder-bearing compared theorem (`C01`–`C05`).
-/

@[expose] public section

namespace Degree2RademacherChaos.Sanity

open Degree2RademacherChaos

private lemma sum_fin_bool_succ {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    (∑ ε : Fin (n + 1) → Bool, g ε) =
      (∑ ε : Fin n → Bool, g (Fin.cons true ε)) +
      (∑ ε : Fin n → Bool, g (Fin.cons false ε)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv]

private lemma sum_fin_bool_zero (g : (Fin 0 → Bool) → ℝ) :
    (∑ ε : Fin 0 → Bool, g ε) = g Fin.elim0 := by
  rw [Fintype.sum_unique]
  exact congrArg g (Subsingleton.elim _ _)

private lemma chaos2_completeW2 (ε : Fin 2 → Bool) :
    chaos2 (completeW 2) ε = sign (ε 0) * sign (ε 1) := by
  unfold chaos2 completeW
  simp [Fin.sum_univ_two]

/-! ### Definition Tests -/

theorem sign_pos : sign true = 1 := rfl

theorem sign_neg : sign false ≠ 1 := by
  norm_num [sign]

theorem isHollowSym_pos : IsHollowSym (completeW 2) := by
  refine ⟨?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [completeW]
  · intro i; fin_cases i <;> simp [completeW]

theorem isHollowSym_neg : ¬IsHollowSym (fun (_ _ : Fin 2) => (1 : ℝ)) := by
  intro h
  have := h.2 0
  norm_num at this

theorem completeW_pos : completeW 2 0 1 = 1 := by
  simp [completeW]

theorem completeW_neg : completeW 2 0 0 ≠ 1 := by
  simp [completeW]

theorem chaos2_pos : chaos2 (completeW 2) (fun _ => true) = 1 := by
  rw [chaos2_completeW2]
  norm_num [sign]

theorem chaos2_neg : chaos2 (completeW 2) (fun i => i == 0) ≠ 1 := by
  rw [chaos2_completeW2]
  norm_num [sign]

theorem moment2_pos : moment2 (completeW 2) = 1 := by
  unfold moment2
  simp_rw [chaos2_completeW2]
  have hc1 : ∀ (a : Bool) (g : Fin 1 → Bool), (Fin.cons a g : Fin 2 → Bool) 1 = g 0 := fun _ _ => rfl
  simp only [sum_fin_bool_succ, sum_fin_bool_zero, Fin.cons_zero, hc1, sign]
  norm_num

theorem moment2_neg : moment2 (completeW 2) ≠ 0 := by
  rw [moment2_pos]
  norm_num

theorem moment4_pos : moment4 (completeW 2) = 1 := by
  unfold moment4
  simp_rw [chaos2_completeW2]
  have hc1 : ∀ (a : Bool) (g : Fin 1 → Bool), (Fin.cons a g : Fin 2 → Bool) 1 = g 0 := fun _ _ => rfl
  simp only [sum_fin_bool_succ, sum_fin_bool_zero, Fin.cons_zero, hc1, sign]
  norm_num

theorem moment4_neg : moment4 (completeW 2) ≠ 0 := by
  rw [moment4_pos]
  norm_num

/-! ### Hypothesis-Satisfiability Witnesses -/

theorem degree2_rademacher_chaos_kurtosis_le_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (W : Fin n → Fin n → ℝ) (_ : IsHollowSym W), True :=
  ⟨2, le_rfl, completeW 2, isHollowSym_pos, trivial⟩

theorem complete_graph_sharp_all_n_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

theorem degree2_rademacher_chaos_kurtosis_n2_nonvacuous :
    ∃ (W : Fin 2 → Fin 2 → ℝ) (_ : IsHollowSym W), True :=
  ⟨completeW 2, isHollowSym_pos, trivial⟩

theorem degree2_rademacher_chaos_kurtosis_n3_nonvacuous :
    ∃ (W : Fin 3 → Fin 3 → ℝ) (_ : IsHollowSym W), True := by
  refine ⟨completeW 3, ⟨?_, ?_⟩, trivial⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [completeW]
  · intro i; fin_cases i <;> simp [completeW]

theorem gaussian_chaos_exceeds_all_n_ge_3_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n), True :=
  ⟨3, le_rfl, trivial⟩

end Degree2RademacherChaos.Sanity
