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
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Universal Sharpness, Small-Dimension Base Cases, and Obstructions

Proves exact attainment on `completeW n` for all `n ≥ 2`, direct proofs for
`n = 2` and `n = 3`, the scalar inequality against the informal finite-`n`
Gaussian `K_n` kurtosis formula for all `n ≥ 3`, and existence of a hollow symmetric
`4 × 4` counterexample to decoupled spectral/degree bounding at `n = 4`.
-/

@[expose] public section

namespace Degree2RademacherChaos

/-! ### Helper lemmas for Boolean-cube summation and even moments of `S(ε) = ∑ ε_i` -/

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

/-- Rademacher sum `S(ε) = ∑_{i : Fin n} sign (ε i)`. -/
private def radSum {n : ℕ} (ε : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, sign (ε i)

private lemma radSum_cons {n : ℕ} (b : Bool) (ε : Fin n → Bool) :
    radSum (Fin.cons b ε : Fin (n + 1) → Bool) = sign b + radSum ε := by
  unfold radSum; rw [Fin.sum_univ_succ]; rfl

private lemma radSum_moments (n : ℕ) :
    ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, (radSum ε) ^ 2 = (n : ℝ)) ∧
    ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, (radSum ε) ^ 4 = 3 * (n : ℝ) ^ 2 - 2 * (n : ℝ)) ∧
    ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, (radSum ε) ^ 6 =
      15 * (n : ℝ) ^ 3 - 30 * (n : ℝ) ^ 2 + 16 * (n : ℝ)) ∧
    ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, (radSum ε) ^ 8 =
      105 * (n : ℝ) ^ 4 - 420 * (n : ℝ) ^ 3 + 588 * (n : ℝ) ^ 2 - 272 * (n : ℝ)) := by
  induction n with
  | zero =>
    have h0 : radSum (Fin.elim0 : Fin 0 → Bool) = 0 := rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [sum_fin_bool_zero, h0]; norm_num)
  | succ m ih =>
    rcases ih with ⟨hm2, hm4, hm6, hm8⟩
    have hcard : (1 / (2 : ℝ) ^ m) * ∑ _ε : Fin m → Bool, (1 : ℝ) = 1 := by
      simp [Fintype.card_pi, Fintype.card_bool]
    have hstep2 : (∑ ε : Fin (m + 1) → Bool, (radSum ε) ^ 2) =
        2 * (∑ ε : Fin m → Bool, (radSum ε) ^ 2) + 2 * (∑ _ε : Fin m → Bool, (1 : ℝ)) := by
      rw [sum_fin_bool_succ]
      simp_rw [radSum_cons, show sign true = 1 from rfl, show sign false = -1 from rfl]
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun ε _ => by ring)
    have hstep4 : (∑ ε : Fin (m + 1) → Bool, (radSum ε) ^ 4) =
        2 * (∑ ε : Fin m → Bool, (radSum ε) ^ 4) +
        12 * (∑ ε : Fin m → Bool, (radSum ε) ^ 2) +
        2 * (∑ _ε : Fin m → Bool, (1 : ℝ)) := by
      rw [sum_fin_bool_succ]
      simp_rw [radSum_cons, show sign true = 1 from rfl, show sign false = -1 from rfl]
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun ε _ => by ring)
    have hstep6 : (∑ ε : Fin (m + 1) → Bool, (radSum ε) ^ 6) =
        2 * (∑ ε : Fin m → Bool, (radSum ε) ^ 6) +
        30 * (∑ ε : Fin m → Bool, (radSum ε) ^ 4) +
        30 * (∑ ε : Fin m → Bool, (radSum ε) ^ 2) +
        2 * (∑ _ε : Fin m → Bool, (1 : ℝ)) := by
      rw [sum_fin_bool_succ]
      simp_rw [radSum_cons, show sign true = 1 from rfl, show sign false = -1 from rfl]
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun ε _ => by ring)
    have hstep8 : (∑ ε : Fin (m + 1) → Bool, (radSum ε) ^ 8) =
        2 * (∑ ε : Fin m → Bool, (radSum ε) ^ 8) +
        56 * (∑ ε : Fin m → Bool, (radSum ε) ^ 6) +
        140 * (∑ ε : Fin m → Bool, (radSum ε) ^ 4) +
        56 * (∑ ε : Fin m → Bool, (radSum ε) ^ 2) +
        2 * (∑ _ε : Fin m → Bool, (1 : ℝ)) := by
      rw [sum_fin_bool_succ]
      simp_rw [radSum_cons, show sign true = 1 from rfl, show sign false = -1 from rfl]
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun ε _ => by ring)
    have hpow : (1 / (2 : ℝ) ^ (m + 1)) = (1 / 2) * (1 / (2 : ℝ) ^ m) := by
      rw [pow_succ]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstep2, hpow]
      have : (1 / 2) * (1 / (2 : ℝ) ^ m) * (2 * ∑ ε : Fin m → Bool, radSum ε ^ 2 +
          2 * ∑ _ε : Fin m → Bool, (1 : ℝ)) =
          (1 / (2 : ℝ) ^ m) * ∑ ε : Fin m → Bool, radSum ε ^ 2 +
          (1 / (2 : ℝ) ^ m) * ∑ _ε : Fin m → Bool, (1 : ℝ) := by ring
      rw [this, hm2, hcard]; push_cast; ring
    · rw [hstep4, hpow]
      have : (1 / 2) * (1 / (2 : ℝ) ^ m) * (2 * ∑ ε : Fin m → Bool, radSum ε ^ 4 +
          12 * ∑ ε : Fin m → Bool, radSum ε ^ 2 + 2 * ∑ _ε : Fin m → Bool, (1 : ℝ)) =
          (1 / (2 : ℝ) ^ m) * ∑ ε : Fin m → Bool, radSum ε ^ 4 +
          6 * ((1 / (2 : ℝ) ^ m) * ∑ ε : Fin m → Bool, radSum ε ^ 2) +
          (1 / (2 : ℝ) ^ m) * ∑ _ε : Fin m → Bool, (1 : ℝ) := by ring
      rw [this, hm4, hm2, hcard]; push_cast; ring
    · rw [hstep6, hpow]
      have : (1 / 2) * (1 / (2 : ℝ) ^ m) * (2 * ∑ ε : Fin m → Bool, radSum ε ^ 6 +
          30 * ∑ ε : Fin m → Bool, radSum ε ^ 4 + 30 * ∑ ε : Fin m → Bool, radSum ε ^ 2 +
          2 * ∑ _ε : Fin m → Bool, (1 : ℝ)) =
          (1 / (2 : ℝ) ^ m) * ∑ ε : Fin m → Bool, radSum ε ^ 6 +
          15 * ((1 / (2 : ℝ) ^ m) * ∑ ε : Fin m → Bool, radSum ε ^ 4) +
          15 * ((1 / (2 : ℝ) ^ m) * ∑ ε : Fin m → Bool, radSum ε ^ 2) +
          (1 / (2 : ℝ) ^ m) * ∑ _ε : Fin m → Bool, (1 : ℝ) := by ring
      rw [this, hm6, hm4, hm2, hcard]; push_cast; ring
    · rw [hstep8, hpow]
      have : (1 / 2) * (1 / (2 : ℝ) ^ m) * (2 * ∑ ε : Fin m → Bool, radSum ε ^ 8 +
          56 * ∑ ε : Fin m → Bool, radSum ε ^ 6 + 140 * ∑ ε : Fin m → Bool, radSum ε ^ 4 +
          56 * ∑ ε : Fin m → Bool, radSum ε ^ 2 + 2 * ∑ _ε : Fin m → Bool, (1 : ℝ)) =
          (1 / (2 : ℝ) ^ m) * ∑ ε : Fin m → Bool, radSum ε ^ 8 +
          28 * ((1 / (2 : ℝ) ^ m) * ∑ ε : Fin m → Bool, radSum ε ^ 6) +
          70 * ((1 / (2 : ℝ) ^ m) * ∑ ε : Fin m → Bool, radSum ε ^ 4) +
          28 * ((1 / (2 : ℝ) ^ m) * ∑ ε : Fin m → Bool, radSum ε ^ 2) +
          (1 / (2 : ℝ) ^ m) * ∑ _ε : Fin m → Bool, (1 : ℝ) := by ring
      rw [this, hm8, hm6, hm4, hm2, hcard]; push_cast; ring

/-! ### Universal sharpness (`∀ n ≥ 2`): Complete-graph uniform chaos `W = J_n - I_n` -/

private lemma chaos2_completeW (n : ℕ) (ε : Fin n → Bool) :
    chaos2 (completeW n) ε = ((radSum ε) ^ 2 - (n : ℝ)) / 2 := by
  have hsq : (radSum ε) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, sign (ε i) * sign (ε j) := by
    unfold radSum
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
  have hdiag : (∑ i : Fin n, sign (ε i) * sign (ε i)) = (n : ℝ) := by
    have hpt : ∀ i : Fin n, sign (ε i) * sign (ε i) = 1 := by
      intro i; cases ε i <;> norm_num [sign]
    simp [hpt]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, sign (ε i) * sign (ε j)) =
      (∑ i : Fin n, sign (ε i) * sign (ε i)) +
      2 * chaos2 (completeW n) ε := by
    have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then sign (ε i) * sign (ε j) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then sign (ε i) * sign (ε j) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      split_ifs <;> ring
    have hpt : ∀ i j : Fin n, sign (ε i) * sign (ε j) =
        (if i = j then sign (ε i) * sign (ε j) else 0) +
        (if i < j then sign (ε i) * sign (ε j) else 0) +
        (if j < i then sign (ε i) * sign (ε j) else 0) := by
      intro i j
      rcases lt_trichotomy i j with hlt | heq | hgt
      · have h1 : i ≠ j := ne_of_lt hlt
        have h2 : ¬(j < i) := not_lt.mpr (le_of_lt hlt)
        rw [if_neg h1, if_pos hlt, if_neg h2]; ring
      · have h1 : ¬(i < j) := by subst heq; exact lt_irrefl _
        have h2 : ¬(j < i) := by subst heq; exact lt_irrefl _
        rw [if_pos heq, if_neg h1, if_neg h2]; ring
      · have h1 : i ≠ j := ne_of_gt hgt
        have h2 : ¬(i < j) := not_lt.mpr (le_of_lt hgt)
        rw [if_neg h1, if_neg h2, if_pos hgt]; ring
    have hch : chaos2 (completeW n) ε =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then sign (ε i) * sign (ε j) else 0 := by
      unfold chaos2 completeW
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      by_cases hij : i < j
      · rw [if_pos hij, if_pos hij, if_neg (ne_of_lt hij), one_mul]
      · rw [if_neg hij, if_neg hij]
    have hsum_pt : (∑ i : Fin n, ∑ j : Fin n, sign (ε i) * sign (ε j)) =
        ∑ i : Fin n, ∑ j : Fin n,
          ((if i = j then sign (ε i) * sign (ε j) else 0) +
           (if i < j then sign (ε i) * sign (ε j) else 0) +
           (if j < i then sign (ε i) * sign (ε j) else 0)) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hpt i j))
    rw [hsum_pt]
    simp only [Finset.sum_add_distrib]
    have hdiag' : (∑ i : Fin n, ∑ j : Fin n, if i = j then sign (ε i) * sign (ε j) else 0) =
        ∑ i : Fin n, sign (ε i) * sign (ε i) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp
    rw [hdiag', hswap, hch]
    ring
  linarith

/-- **Universal sharpness for ALL `n ≥ 2`:**
The complete-graph uniform chaos `completeW n` is hollow symmetric and achieves exact equality in
`degree2_rademacher_chaos_kurtosis_le` for every `n ≥ 2`. -/
theorem complete_graph_sharp_all_n (n : ℕ) (hn : 2 ≤ n) :
    IsHollowSym (completeW n) ∧
    ((n : ℝ) * ((n : ℝ) - 1)) * moment4 (completeW n) =
      (15 * (n : ℝ) ^ 2 - 63 * (n : ℝ) + 68) * (moment2 (completeW n)) ^ 2 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j; unfold completeW; by_cases h : i = j <;> simp [h, eq_comm]
  · intro i; simp [completeW]
  · rcases radSum_moments n with ⟨hm2, hm4, hm6, hm8⟩
    have hcard : (1 / (2 : ℝ) ^ n) * ∑ _ε : Fin n → Bool, (1 : ℝ) = 1 := by
      simp [Fintype.card_pi, Fintype.card_bool]
    have h2 : moment2 (completeW n) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      unfold moment2
      simp_rw [chaos2_completeW]
      have hexp : ∀ ε : Fin n → Bool,
          (((radSum ε) ^ 2 - (n : ℝ)) / 2) ^ 2 =
          (1 / 4) * (radSum ε) ^ 4 - ((n : ℝ) / 2) * (radSum ε) ^ 2 + ((n : ℝ) ^ 2 / 4) * 1 := by
        intro ε; ring
      simp_rw [hexp]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hre : (1 / (2 : ℝ) ^ n) * (1 / 4 * (∑ ε : Fin n → Bool, radSum ε ^ 4) -
          (n : ℝ) / 2 * (∑ ε : Fin n → Bool, radSum ε ^ 2) +
          (n : ℝ) ^ 2 / 4 * (∑ _ε : Fin n → Bool, (1 : ℝ))) =
          (1 / 4) * ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, radSum ε ^ 4) -
          ((n : ℝ) / 2) * ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, radSum ε ^ 2) +
          ((n : ℝ) ^ 2 / 4) * ((1 / (2 : ℝ) ^ n) * ∑ _ε : Fin n → Bool, (1 : ℝ)) := by ring
      rw [hre, hm4, hm2, hcard]; ring
    have h4 : moment4 (completeW n) = (n : ℝ) * ((n : ℝ) - 1) * (15 * (n : ℝ) ^ 2 - 63 * (n : ℝ) + 68) / 4 := by
      unfold moment4
      simp_rw [chaos2_completeW]
      have hexp : ∀ ε : Fin n → Bool,
          (((radSum ε) ^ 2 - (n : ℝ)) / 2) ^ 4 =
          (1 / 16) * (radSum ε) ^ 8 - ((n : ℝ) / 4) * (radSum ε) ^ 6 +
          (3 * (n : ℝ) ^ 2 / 8) * (radSum ε) ^ 4 - ((n : ℝ) ^ 3 / 4) * (radSum ε) ^ 2 +
          ((n : ℝ) ^ 4 / 16) * 1 := by
        intro ε; ring
      simp_rw [hexp]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hre : (1 / (2 : ℝ) ^ n) * (1 / 16 * (∑ ε : Fin n → Bool, radSum ε ^ 8) -
          (n : ℝ) / 4 * (∑ ε : Fin n → Bool, radSum ε ^ 6) +
          3 * (n : ℝ) ^ 2 / 8 * (∑ ε : Fin n → Bool, radSum ε ^ 4) -
          (n : ℝ) ^ 3 / 4 * (∑ ε : Fin n → Bool, radSum ε ^ 2) +
          (n : ℝ) ^ 4 / 16 * (∑ _ε : Fin n → Bool, (1 : ℝ))) =
          (1 / 16) * ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, radSum ε ^ 8) -
          ((n : ℝ) / 4) * ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, radSum ε ^ 6) +
          (3 * (n : ℝ) ^ 2 / 8) * ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, radSum ε ^ 4) -
          ((n : ℝ) ^ 3 / 4) * ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, radSum ε ^ 2) +
          ((n : ℝ) ^ 4 / 16) * ((1 / (2 : ℝ) ^ n) * ∑ _ε : Fin n → Bool, (1 : ℝ)) := by ring
      rw [hre, hm8, hm6, hm4, hm2, hcard]; ring
    rw [h2, h4]; ring

/-! ### Complete base cases for `n = 2` and `n = 3` -/

/-- **Complete `n = 2` proof** of the one-sided bound. The proof computes
`2 · moment4 W = 2 · (moment2 W)²` and concludes `≤`; the exported statement is
the inequality only, not a rewrite equality. -/
theorem degree2_rademacher_chaos_kurtosis_n2
    (W : Fin 2 → Fin 2 → ℝ) (hW : IsHollowSym W) :
    ((2 : ℝ) * ((2 : ℝ) - 1)) * moment4 W ≤
      (15 * (2 : ℝ) ^ 2 - 63 * (2 : ℝ) + 68) * (moment2 W) ^ 2 := by
  have hch : ∀ ε : Fin 2 → Bool, chaos2 W ε = W 0 1 * sign (ε 0) * sign (ε 1) := by
    intro ε; unfold chaos2
    simp only [Fin.sum_univ_two, show ((0 : Fin 2) < 1) by decide,
      show ¬((0 : Fin 2) < 0) by decide, show ¬((1 : Fin 2) < 0) by decide,
      show ¬((1 : Fin 2) < 1) by decide, if_true, if_false]
    ring
  have hc1 : ∀ (a : Bool) (g : Fin 1 → Bool), (Fin.cons a g : Fin 2 → Bool) 1 = g 0 := fun _ _ => rfl
  have hm2 : moment2 W = (W 0 1) ^ 2 := by
    unfold moment2; simp_rw [hch]
    simp only [sum_fin_bool_succ, sum_fin_bool_zero, Fin.cons_zero, hc1, sign,
      eq_self, Bool.false_eq_true, if_true, if_false]
    ring
  have hm4 : moment4 W = (W 0 1) ^ 4 := by
    unfold moment4; simp_rw [hch]
    simp only [sum_fin_bool_succ, sum_fin_bool_zero, Fin.cons_zero, hc1, sign,
      eq_self, Bool.false_eq_true, if_true, if_false]
    ring
  rw [hm2, hm4]; norm_num; ring_nf; exact le_rfl

/-- **Complete `n = 3` proof (`6 · moment4 W ≤ 14 · (moment2 W)²`, i.e., `≤ 7 / 3`):**
For `n = 3`, there are no 4-cycles, so `E[f_W⁴] = 3(a² + b² + c²)² - 2(a⁴ + b⁴ + c⁴) ≤ (7/3)(a² + b² + c²)²`. -/
theorem degree2_rademacher_chaos_kurtosis_n3
    (W : Fin 3 → Fin 3 → ℝ) (hW : IsHollowSym W) :
    ((3 : ℝ) * ((3 : ℝ) - 1)) * moment4 W ≤
      (15 * (3 : ℝ) ^ 2 - 63 * (3 : ℝ) + 68) * (moment2 W) ^ 2 := by
  set a := W 0 1; set b := W 0 2; set c := W 1 2
  have hch : ∀ ε : Fin 3 → Bool,
      chaos2 W ε = a * sign (ε 0) * sign (ε 1) + b * sign (ε 0) * sign (ε 2) +
                   c * sign (ε 1) * sign (ε 2) := by
    intro ε; unfold chaos2
    simp only [Fin.sum_univ_three,
      show ((0 : Fin 3) < 1) by decide, show ((0 : Fin 3) < 2) by decide,
      show ((1 : Fin 3) < 2) by decide,
      show ¬((0 : Fin 3) < 0) by decide, show ¬((1 : Fin 3) < 0) by decide,
      show ¬((1 : Fin 3) < 1) by decide, show ¬((2 : Fin 3) < 0) by decide,
      show ¬((2 : Fin 3) < 1) by decide, show ¬((2 : Fin 3) < 2) by decide,
      if_true, if_false]
    simp only [a, b, c]; ring
  have hc1_3 : ∀ (x : Bool) (g : Fin 2 → Bool), (Fin.cons x g : Fin 3 → Bool) 1 = g 0 := fun _ _ => rfl
  have hc2_3 : ∀ (x : Bool) (g : Fin 2 → Bool), (Fin.cons x g : Fin 3 → Bool) 2 = g 1 := fun _ _ => rfl
  have hc1_2 : ∀ (x : Bool) (g : Fin 1 → Bool), (Fin.cons x g : Fin 2 → Bool) 1 = g 0 := fun _ _ => rfl
  have hm2 : moment2 W = a ^ 2 + b ^ 2 + c ^ 2 := by
    unfold moment2; simp_rw [hch]
    simp only [sum_fin_bool_succ, sum_fin_bool_zero, Fin.cons_zero, hc1_3, hc2_3, hc1_2, sign,
      eq_self, Bool.false_eq_true, if_true, if_false]
    ring
  have hm4 : moment4 W = a ^ 4 + b ^ 4 + c ^ 4 + 6 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) := by
    unfold moment4; simp_rw [hch]
    simp only [sum_fin_bool_succ, sum_fin_bool_zero, Fin.cons_zero, hc1_3, hc2_3, hc1_2, sign,
      eq_self, Bool.false_eq_true, if_true, if_false]
    ring
  rw [hm2, hm4]
  have hsos :
      (15 * (3 : ℝ) ^ 2 - 63 * (3 : ℝ) + 68) * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 -
      ((3 : ℝ) * ((3 : ℝ) - 1)) * (a ^ 4 + b ^ 4 + c ^ 4 + 6 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2)) =
      4 * ((a ^ 2 - b ^ 2) ^ 2 + (b ^ 2 - c ^ 2) ^ 2 + (c ^ 2 - a ^ 2) ^ 2) := by
    ring
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (c ^ 2 - a ^ 2)]

/-! ### anti-triviality obstructions: Gaussian-formula comparison & decoupled degree-penalty failure -/

/-- **Scalar inequality (`∀ n ≥ 3`):**
`(15 n² - 63 n + 68) / (n (n - 1)) < (15 n² - 39 n + 36) / (n (n - 1))`, with gap
`(24 n - 32) / (n (n - 1))`. Informally the right side is the kurtosis of the
Gaussian quadratic form `(1/2) gᵀ (J_n - I_n) g`; that identification is a
classical computation outside this Lean statement, which compares the two real
formulas only. -/
theorem gaussian_chaos_exceeds_all_n_ge_3 (n : ℕ) (hn : 3 ≤ n) :
    (15 * (n : ℝ) ^ 2 - 63 * (n : ℝ) + 68) / ((n : ℝ) * ((n : ℝ) - 1)) <
      (15 * (n : ℝ) ^ 2 - 39 * (n : ℝ) + 36) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  exact div_lt_div_of_pos_right (by linarith) hden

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
  let W : Fin 4 → Fin 4 → ℝ := fun i j =>
    if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
       (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) then 1 else 0
  refine ⟨W, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [W]
  · intro i; fin_cases i <;> simp [W]
  · dsimp only [W]
    simp only [Fin.sum_univ_four]
    norm_num
  · dsimp only [W]
    simp only [Fin.sum_univ_four]
    norm_num

end Degree2RademacherChaos
