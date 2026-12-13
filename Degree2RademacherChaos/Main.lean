/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Degree2RademacherChaos.Defs
public import Degree2RademacherChaos.CubeOrthogonality
public import Degree2RademacherChaos.MatrixBounds
public import Degree2RademacherChaos.LinearMoments
public import Degree2RademacherChaos.Sharpness
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination

/-!
# Proof of the Finite-Dimensional Degree-2 Rademacher Chaos Kurtosis Bound

Proves `degree2_rademacher_chaos_kurtosis_le` for all `n ≥ 2` and hollow
symmetric real weight matrices `W` by combining exact vertex-peeling fourth
moment evaluation with three coupled matrix inequalities.
-/

@[expose] public section

namespace Degree2RademacherChaos.Internal

/-- Symmetrization: for hollow symmetric `W`, the full square sum is twice the upper-triangle sum. -/
lemma hollow_sum_sq_eq_two_upper (n : ℕ) (W : Fin n → Fin n → ℝ) (hW : IsHollowSym W) :
    ∑ i : Fin n, ∑ j : Fin n, W i j ^ 2 =
      2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then W i j ^ 2 else 0 := by
  have hpt : ∀ i j : Fin n, W i j ^ 2 =
      (if i < j then W i j ^ 2 else 0) + (if j < i then W j i ^ 2 else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos h, if_neg (not_lt.mpr h.le)]; ring
    · subst h; simp [hW.2]
    · rw [if_neg (not_lt.mpr h.le), if_pos h, hW.1 i j]; ring
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then W j i ^ 2 else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then W i j ^ 2 else 0 := Finset.sum_comm
  calc ∑ i : Fin n, ∑ j : Fin n, W i j ^ 2
      = ∑ i : Fin n, ∑ j : Fin n,
          ((if i < j then W i j ^ 2 else 0) + (if j < i then W j i ^ 2 else 0)) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hpt i j))
    _ = (∑ i : Fin n, ∑ j : Fin n, if i < j then W i j ^ 2 else 0) +
          ∑ i : Fin n, ∑ j : Fin n, (if j < i then W j i ^ 2 else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = 2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then W i j ^ 2 else 0 := by
        rw [hswap]; ring

/-- `E[f²] = t / 2`: derived from `Internal.moment2_eq`
(`moment2 W = ∑_{i<j} W_ij²`, proved via `chaos2_sq_expand` + `sum_sign_four`). -/
lemma hollow_moment2_eq (n : ℕ) (W : Fin n → Fin n → ℝ) (hW : IsHollowSym W) :
    moment2 W = (1 / 2) * ∑ i : Fin n, ∑ j : Fin n, W i j ^ 2 := by
  rw [Internal.moment2_eq W,
    hollow_sum_sq_eq_two_upper n W hW]
  ring

-- ### Fourth moment by vertex peeling: `f_{n+1}(s, ε) = g(ε) + s · h(ε)` with vertex `0` split off

/-- Target formula `(3/4) t² + 2Q + 3(O - D)` for `E[f⁴]`. -/
noncomputable def m4form {n : ℕ} (W : Fin n → Fin n → ℝ) : ℝ :=
  (3 / 4) * (∑ i : Fin n, ∑ j : Fin n, W i j ^ 2) ^ 2
    + 2 * (∑ i : Fin n, ∑ j : Fin n, W i j ^ 4)
    + 3 * ((∑ i : Fin n, ∑ k : Fin n,
              if i = k then 0 else (∑ j : Fin n, W i j * W j k) ^ 2)
          - ∑ i : Fin n, (∑ j : Fin n, W i j ^ 2) ^ 2)

/-- Weights on vertices `1..n` after deleting vertex `0`. -/
def peelW {n : ℕ} (W : Fin (n + 1) → Fin (n + 1) → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => W i.succ j.succ

/-- Edge weights from the deleted vertex `0` to vertex `i + 1`. -/
def peelV {n : ℕ} (W : Fin (n + 1) → Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i => W 0 i.succ

/-- Linear Rademacher form `h(ε) = ∑_i v_i ε_i`. -/
def linForm {n : ℕ} (v : Fin n → ℝ) (ε : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, v i * sign (ε i)

/-- Split a cube sum over the first coordinate. -/
lemma cube_sum_succ {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    (∑ ε : Fin (n + 1) → Bool, g ε) =
      (∑ ε : Fin n → Bool, g (Fin.cons true ε)) +
      (∑ ε : Fin n → Bool, g (Fin.cons false ε)) := by
  exact Internal.cube_sum_cons g

/-- Normalisation step `2^{-(n+1)} = 2^{-1} · 2^{-n}`. -/
lemma cube_norm_succ (n : ℕ) : (1 / (2 : ℝ) ^ (n + 1)) = (1 / 2) * (1 / (2 : ℝ) ^ n) := by
  rw [pow_succ]; ring

/-- Peeling vertex `0`: `f_W(b, ε) = f_{W'}(ε) + sign b · h_v(ε)`. -/
lemma chaos2_cons {n : ℕ} (W : Fin (n + 1) → Fin (n + 1) → ℝ) (b : Bool) (ε : Fin n → Bool) :
    chaos2 W (Fin.cons b ε) = chaos2 (peelW W) ε + sign b * linForm (peelV W) ε := by
  unfold chaos2 peelW peelV linForm
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, if_false,
    Fin.succ_pos, if_true, Fin.succ_lt_succ_iff, Fin.not_lt_zero, zero_add, Finset.mul_sum]
  simp only [show ∀ j : Fin n, W 0 j.succ * sign b * sign (ε j) =
    sign b * (W 0 j.succ * sign (ε j)) from fun j => by ring]
  ring

/-- One-step recursion for the fourth moment (no symmetry needed). -/
lemma peel_moment4 {n : ℕ} (W : Fin (n + 1) → Fin (n + 1) → ℝ) :
    moment4 W = moment4 (peelW W)
      + 6 * ((1 / (2 : ℝ) ^ n) *
          ∑ ε : Fin n → Bool, chaos2 (peelW W) ε ^ 2 * linForm (peelV W) ε ^ 2)
      + (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, linForm (peelV W) ε ^ 4 := by
  unfold moment4
  rw [cube_sum_succ, cube_norm_succ]
  simp only [chaos2_cons, show sign true = (1 : ℝ) from rfl, show sign false = (-1 : ℝ) from rfl]
  rw [← Finset.sum_add_distrib]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ε _ => by ring

lemma linForm_cons {n : ℕ} (v : Fin (n + 1) → ℝ) (b : Bool) (ε : Fin n → Bool) :
    linForm v (Fin.cons b ε) = v 0 * sign b + linForm (fun i => v i.succ) ε := by
  unfold linForm
  exact Internal.linSum_cons v b ε

/-- Degree-1 Khintchine identities `E h² = ∑ v²`, `E h⁴ = 3 (∑ v²)² - 2 ∑ v⁴`. -/
lemma linForm_moments (n : ℕ) : ∀ v : Fin n → ℝ,
    (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, linForm v ε ^ 2 = ∑ a : Fin n, v a ^ 2 ∧
    (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, linForm v ε ^ 4 =
      3 * (∑ a : Fin n, v a ^ 2) ^ 2 - 2 * ∑ a : Fin n, v a ^ 4 := by
  intro v
  unfold linForm
  exact Internal.linSum_moments n v

lemma linForm_moment4 {n : ℕ} (v : Fin n → ℝ) :
    (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, linForm v ε ^ 4 =
      3 * (∑ a : Fin n, v a ^ 2) ^ 2 - 2 * ∑ a : Fin n, v a ^ 4 :=
  (linForm_moments n v).2

-- #### Mixed moment `E[f² s_a s_b]` via a vertex split `f = f_{-a} + s_a L_a`

/-- `W` with row and column `a` deleted (set to zero). -/
def dropW {n : ℕ} (a : Fin n) (W : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => if i = a ∨ j = a then 0 else W i j

lemma dropW_hollowSym {n : ℕ} {W : Fin n → Fin n → ℝ} (hW : IsHollowSym W) (a : Fin n) :
    IsHollowSym (dropW a W) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · simp only [dropW]
    by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hi, hj, hW.1 i j]
  · simp [dropW, hW.2]

/-- A linear form with `v a = 0` is invariant under flipping coordinate `a`. -/
lemma linForm_flip_of_zero {n : ℕ} (v : Fin n → ℝ) (a : Fin n) (hv : v a = 0)
    (ε : Fin n → Bool) :
    linForm v (Internal.flipAt a ε) =
      linForm v ε := by
  unfold linForm
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Internal.sign_flipAt]
  by_cases hc : c = a
  · subst hc; simp [hv]
  · rw [if_neg hc]

/-- The chaos of `dropW a W` does not see coordinate `a`. -/
lemma chaos2_dropW_flip {n : ℕ} (W : Fin n → Fin n → ℝ) (a : Fin n) (ε : Fin n → Bool) :
    chaos2 (dropW a W)
        (Internal.flipAt a ε) =
      chaos2 (dropW a W) ε := by
  unfold chaos2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [dropW, Internal.sign_flipAt]
  by_cases hi : i = a
  · simp [hi]
  · by_cases hj : j = a
    · simp [hj]
    · simp [hi, hj]

-- Proof idea: termwise for `i < j`, `W_ij s_i s_j` = (dropped term) + [i = a] + [j = a] parts;
--   summing the `[i = a]` / `[j = a]` parts gives `∑_{c > a} W_ac s_a s_c + ∑_{c < a} W_ca s_c s_a
--   = s_a ∑_c W_ac s_c` (symmetry, `W_aa = 0`).
-- Strictly easier than target because: a pointwise algebraic identity, no averaging.
/-- Vertex split: `f_W(ε) = f_{dropW a W}(ε) + s_a · ∑_c W_ac s_c`. -/
lemma chaos2_split_vertex {n : ℕ} (W : Fin n → Fin n → ℝ) (hW : IsHollowSym W) (a : Fin n)
    (ε : Fin n → Bool) :
    chaos2 W ε = chaos2 (dropW a W) ε + sign (ε a) * linForm (W a) ε := by
  have hpt : ∀ i j : Fin n, (if i < j then W i j * sign (ε i) * sign (ε j) else 0) =
      (if i < j then dropW a W i j * sign (ε i) * sign (ε j) else 0)
        + (if i = a then (if i < j then W i j * sign (ε i) * sign (ε j) else 0) else 0)
        + (if j = a then (if i < j then W i j * sign (ε i) * sign (ε j) else 0) else 0) := by
    intro i j
    by_cases hij : i < j
    · have hne : i ≠ j := ne_of_lt hij
      by_cases hi : i = a
      · subst a
        have hj : ¬ j = i := fun h => hne h.symm
        simp [dropW, hij, hj]
      · by_cases hj : j = a
        · subst a
          simp [dropW, hij, hi]
        · simp [dropW, hij, hi, hj]
    · simp [hij]
  have hB : (∑ i : Fin n, ∑ j : Fin n,
      if i = a then (if i < j then W i j * sign (ε i) * sign (ε j) else 0) else 0) =
      ∑ c : Fin n, if a < c then W a c * sign (ε a) * sign (ε c) else 0 := by
    rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hC : (∑ i : Fin n, ∑ j : Fin n,
      if j = a then (if i < j then W i j * sign (ε i) * sign (ε j) else 0) else 0) =
      ∑ c : Fin n, if c < a then W c a * sign (ε c) * sign (ε a) else 0 := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hD : ∀ c : Fin n, (if a < c then W a c * sign (ε a) * sign (ε c) else 0)
      + (if c < a then W c a * sign (ε c) * sign (ε a) else 0) =
      sign (ε a) * (W a c * sign (ε c)) := by
    intro c
    rcases lt_trichotomy a c with h | h | h
    · rw [if_pos h, if_neg (not_lt.mpr h.le)]; ring
    · subst h; simp [hW.2]
    · rw [if_neg (not_lt.mpr h.le), if_pos h, hW.1 c a]; ring
  unfold chaos2 linForm
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j]
  simp only [Finset.sum_add_distrib]
  rw [hB, hC, Finset.mul_sum, ← Finset.sum_congr rfl fun c _ => hD c, Finset.sum_add_distrib]
  ring

-- Proof idea: expand `chaos2 V` and swap the cube sum inside; for `c < b` ledger
--   `M001.sum_sign_four i j c b` leaves only `(i, j) = (c, b)`; `b < c` by symmetry of `V`;
--   `c = b` gives `∑_ε s_i s_j s_c² = 0` by flipping coordinate `i` (`sum_eq_zero_of_flip_neg`).
-- Strictly easier than target because: orthogonality of degree-2 characters, an identity.
/-- `E[f_V s_c s_b] = [c ≠ b] V_cb`. -/
lemma chaos2_sign_pair_avg (n : ℕ) (V : Fin n → Fin n → ℝ) (hV : IsHollowSym V) (c b : Fin n) :
    (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, chaos2 V ε * (sign (ε c) * sign (ε b)) =
      if c = b then 0 else V c b := by
  have hexp : ∀ c b : Fin n, ∑ ε : Fin n → Bool, chaos2 V ε * (sign (ε c) * sign (ε b)) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then V i j *
        ∑ ε : Fin n → Bool, sign (ε i) * sign (ε j) * sign (ε c) * sign (ε b) else 0 := by
    intro c b
    unfold chaos2
    simp only [Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [if_pos hij, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ε _ => by ring
    · simp only [if_neg hij, zero_mul, Finset.sum_const_zero]
  have hlt : ∀ c b : Fin n, c < b →
      ∑ ε : Fin n → Bool, chaos2 V ε * (sign (ε c) * sign (ε b)) = V c b * (2 : ℝ) ^ n := by
    intro c b hcb
    rw [hexp c b]
    have h4 : ∀ i j : Fin n, (if i < j then V i j *
        ∑ ε : Fin n → Bool, sign (ε i) * sign (ε j) * sign (ε c) * sign (ε b) else 0) =
        if j = b then (if i = c then V c b * (2 : ℝ) ^ n else 0) else 0 := by
      intro i j
      by_cases hij : i < j
      · rw [if_pos hij,
          Internal.sum_sign_four
            i j c b hij hcb]
        by_cases hi : i = c
        · by_cases hj : j = b
          · subst hi; subst hj; simp
          · simp [hj]
        · simp [hi]
      · rw [if_neg hij]
        by_cases hi : i = c
        · by_cases hj : j = b
          · subst hi; subst hj; exact absurd hcb hij
          · simp [hj]
        · simp [hi]
    simp only [h4, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hcb : c = b
  · subst b
    rw [if_pos rfl, hexp c c]
    have h0 : ∀ i j : Fin n, (if i < j then V i j *
        ∑ ε : Fin n → Bool, sign (ε i) * sign (ε j) * sign (ε c) * sign (ε c) else 0) = 0 := by
      intro i j
      by_cases hij : i < j
      · rw [if_pos hij]
        have hz : ∑ ε : Fin n → Bool, sign (ε i) * sign (ε j) * sign (ε c) * sign (ε c) = 0 := by
          apply Internal.sum_eq_zero_of_flip_neg i
          intro ε
          have hji : j ≠ i := ne_of_gt hij
          simp only [Internal.sign_flipAt,
            if_neg hji, ↓reduceIte]
          (try split_ifs) <;> ring
        rw [hz, mul_zero]
      · rw [if_neg hij]
    simp only [h0, Finset.sum_const_zero, mul_zero]
  · rw [if_neg hcb]
    rcases lt_or_gt_of_ne hcb with h | h
    · rw [hlt c b h]; field_simp
    · have hsw : ∑ ε : Fin n → Bool, chaos2 V ε * (sign (ε c) * sign (ε b)) =
          ∑ ε : Fin n → Bool, chaos2 V ε * (sign (ε b) * sign (ε c)) :=
        Finset.sum_congr rfl fun ε _ => by ring
      rw [hsw, hlt b c h, hV.1 b c]; field_simp

/-- `E[f² s_a s_b] = 2 (W²)_ab` for `a ≠ b`: split off vertex `a`; the `s_a`-odd part vanishes
by flipping `a`, leaving `2 E[f_{-a} L_a s_b] = 2 ∑_c W_ac E[f_{-a} s_c s_b]`. -/
lemma chaos2_sq_sign_offdiag (n : ℕ) (W : Fin n → Fin n → ℝ) (hW : IsHollowSym W)
    (a b : Fin n) (hab : a ≠ b) :
    (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, chaos2 W ε ^ 2 * (sign (ε a) * sign (ε b)) =
      2 * ∑ c : Fin n, W a c * W c b := by
  have hpt : ∀ ε : Fin n → Bool, chaos2 W ε ^ 2 * (sign (ε a) * sign (ε b)) =
      (chaos2 (dropW a W) ε ^ 2 + linForm (W a) ε ^ 2) * (sign (ε a) * sign (ε b))
        + 2 * ∑ c : Fin n, W a c * (chaos2 (dropW a W) ε * (sign (ε c) * sign (ε b))) := by
    intro ε
    have hs : sign (ε a) ^ 2 = 1 := by cases ε a <;> norm_num [sign]
    have hsum : ∑ c : Fin n, W a c * (chaos2 (dropW a W) ε * (sign (ε c) * sign (ε b))) =
        chaos2 (dropW a W) ε * linForm (W a) ε * sign (ε b) := by
      unfold linForm; rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [chaos2_split_vertex W hW a ε, hsum]
    linear_combination (2 * chaos2 (dropW a W) ε * linForm (W a) ε * sign (ε b)
      + linForm (W a) ε ^ 2 * sign (ε a) * sign (ε b)) * hs
  have hodd : ∑ ε : Fin n → Bool,
      (chaos2 (dropW a W) ε ^ 2 + linForm (W a) ε ^ 2) * (sign (ε a) * sign (ε b)) = 0 := by
    apply Internal.sum_eq_zero_of_flip_neg a
    intro ε
    rw [chaos2_dropW_flip, linForm_flip_of_zero (W a) a (hW.2 a),
      Internal.sign_flipAt,
      Internal.sign_flipAt,
      if_pos rfl, if_neg (Ne.symm hab)]
    ring
  have hswap : ∑ ε : Fin n → Bool,
      2 * ∑ c : Fin n, W a c * (chaos2 (dropW a W) ε * (sign (ε c) * sign (ε b))) =
      2 * ∑ c : Fin n, W a c *
        ∑ ε : Fin n → Bool, chaos2 (dropW a W) ε * (sign (ε c) * sign (ε b)) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hfin : ∀ c : Fin n, W a c * ((1 / (2 : ℝ) ^ n) *
      ∑ ε : Fin n → Bool, chaos2 (dropW a W) ε * (sign (ε c) * sign (ε b))) =
      W a c * W c b := by
    intro c
    rw [chaos2_sign_pair_avg n (dropW a W) (dropW_hollowSym hW a) c b]
    by_cases hcb : c = b
    · subst hcb; rw [if_pos rfl, hW.2]
    · rw [if_neg hcb]
      simp only [dropW]
      by_cases hca : c = a
      · subst hca; rw [hW.2]; ring
      · rw [if_neg (fun h => h.elim hca fun h' => hab h'.symm)]
  have hpull : (1 / (2 : ℝ) ^ n) * (2 * ∑ c : Fin n, W a c *
      ∑ ε : Fin n → Bool, chaos2 (dropW a W) ε * (sign (ε c) * sign (ε b))) =
      2 * ∑ c : Fin n, W a c * ((1 / (2 : ℝ) ^ n) *
        ∑ ε : Fin n → Bool, chaos2 (dropW a W) ε * (sign (ε c) * sign (ε b))) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun ε _ => by ring
  rw [Finset.sum_congr rfl fun ε _ => hpt ε, Finset.sum_add_distrib, hodd, zero_add, hswap,
    hpull, Finset.sum_congr rfl fun c _ => hfin c]

/-- `E[f² s_a s_b] = δ_ab · t/2 + (1 - δ_ab) · 2 (W²)_ab`. -/
lemma chaos2_sq_sign_pair (n : ℕ) (W : Fin n → Fin n → ℝ) (hW : IsHollowSym W) (a b : Fin n) :
    (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, chaos2 W ε ^ 2 * (sign (ε a) * sign (ε b)) =
      if a = b then (1 / 2) * ∑ i : Fin n, ∑ j : Fin n, W i j ^ 2
      else 2 * ∑ c : Fin n, W a c * W c b := by
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, ← hollow_moment2_eq n W hW]
    unfold moment2
    congr 1
    refine Finset.sum_congr rfl fun ε _ => ?_
    have hs : sign (ε a) * sign (ε a) = 1 := by cases ε a <;> norm_num [sign]
    rw [hs, mul_one]
  · rw [if_neg hab]
    exact chaos2_sq_sign_offdiag n W hW a b hab

/-- Mixed moment `E[f² h²]`, by expanding `h² = ∑_{a,b} v_a v_b s_a s_b`. -/
lemma peel_mixed_moment (n : ℕ) (W : Fin n → Fin n → ℝ) (hW : IsHollowSym W) (v : Fin n → ℝ) :
    (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, chaos2 W ε ^ 2 * linForm v ε ^ 2 =
      (1 / 2) * (∑ i : Fin n, ∑ j : Fin n, W i j ^ 2) * (∑ a : Fin n, v a ^ 2)
        + 2 * ∑ a : Fin n, ∑ b : Fin n,
            if a = b then 0 else v a * v b * ∑ c : Fin n, W a c * W c b := by
  have hsq : ∀ ε : Fin n → Bool, linForm v ε ^ 2 =
      ∑ a : Fin n, ∑ b : Fin n, v a * v b * (sign (ε a) * sign (ε b)) := by
    intro ε; unfold linForm; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hswap : (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, chaos2 W ε ^ 2 * linForm v ε ^ 2 =
      ∑ a : Fin n, ∑ b : Fin n, v a * v b *
        ((1 / (2 : ℝ) ^ n) *
          ∑ ε : Fin n → Bool, chaos2 W ε ^ 2 * (sign (ε a) * sign (ε b))) := by
    simp_rw [hsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun ε _ => by ring
  have hpt : ∀ a b : Fin n, v a * v b *
      ((1 / (2 : ℝ) ^ n) *
        ∑ ε : Fin n → Bool, chaos2 W ε ^ 2 * (sign (ε a) * sign (ε b))) =
      (if a = b then (1 / 2) * (∑ i : Fin n, ∑ j : Fin n, W i j ^ 2) * v a ^ 2 else 0)
        + 2 * (if a = b then 0 else v a * v b * ∑ c : Fin n, W a c * W c b) := by
    intro a b
    rw [chaos2_sq_sign_pair n W hW a b]
    by_cases hab : a = b
    · subst hab; simp only [if_true]; ring
    · simp only [if_neg hab]; ring
  rw [hswap]
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ← Finset.mul_sum]

-- #### Peeling the four matrix invariants `t, Q, D, O`

/-- `t = t' + 2 ∑ v²`. -/
lemma peel_t {n : ℕ} (W : Fin (n + 1) → Fin (n + 1) → ℝ) (hW : IsHollowSym W) :
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), W i j ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, peelW W i j ^ 2 + 2 * ∑ a : Fin n, peelV W a ^ 2 := by
  have hcol : ∀ i : Fin n, W i.succ 0 = W 0 i.succ := fun i => hW.1 _ _
  simp only [Fin.sum_univ_succ, hW.2, hcol, Finset.sum_add_distrib, peelW, peelV]
  ring

/-- `Q = Q' + 2 ∑ v⁴`. -/
lemma peel_Q {n : ℕ} (W : Fin (n + 1) → Fin (n + 1) → ℝ) (hW : IsHollowSym W) :
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), W i j ^ 4 =
      ∑ i : Fin n, ∑ j : Fin n, peelW W i j ^ 4 + 2 * ∑ a : Fin n, peelV W a ^ 4 := by
  have hcol : ∀ i : Fin n, W i.succ 0 = W 0 i.succ := fun i => hW.1 _ _
  simp only [Fin.sum_univ_succ, hW.2, hcol, Finset.sum_add_distrib, peelW, peelV]
  ring

-- Proof idea: `Fin.sum_univ_succ` on the outer and inner sums; row `0` has square-sum
--   `r_0 = ∑ v² = d`, row `i+1` has `r_{i+1} = v_i² + r'_i` (`W (i+1) 0 = v_i` by symmetry,
--   `W 0 0 = 0`). Then `∑_i (v_i² + r'_i)² = D' + 2 ∑ v_i² r'_i + ∑ v⁴`; `ring`.
-- Strictly easier than target because: a finite-sum identity for one invariant, no averaging.
lemma peel_D {n : ℕ} (W : Fin (n + 1) → Fin (n + 1) → ℝ) (hW : IsHollowSym W) :
    ∑ i : Fin (n + 1), (∑ j : Fin (n + 1), W i j ^ 2) ^ 2 =
      ∑ i : Fin n, (∑ j : Fin n, peelW W i j ^ 2) ^ 2
        + 2 * ∑ a : Fin n, peelV W a ^ 2 * ∑ j : Fin n, peelW W a j ^ 2
        + (∑ a : Fin n, peelV W a ^ 2) ^ 2 + ∑ a : Fin n, peelV W a ^ 4 := by
  have hcol : ∀ i : Fin n, W i.succ 0 = W 0 i.succ := fun i => hW.1 _ _
  simp only [Fin.sum_univ_succ, hW.2, hcol, peelW, peelV]
  have hexp : ∀ i : Fin n, (W 0 i.succ ^ 2 + ∑ j : Fin n, W i.succ j.succ ^ 2) ^ 2 =
      (∑ j : Fin n, W i.succ j.succ ^ 2) ^ 2
        + 2 * (W 0 i.succ ^ 2 * ∑ j : Fin n, W i.succ j.succ ^ 2) + W 0 i.succ ^ 4 :=
    fun i => by ring
  simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

-- Proof idea: `Fin.sum_univ_succ` on both index sums; the `(0,0)` term is killed by `i = k`,
--   `0 ≠ k.succ`, and `i.succ = k.succ ↔ i = k`.
-- Strictly easier than target because: pure reindexing of an off-diagonal double sum.
/-- Split an off-diagonal double sum over `Fin (n+1)` at index `0`. -/
lemma offdiag_sum_succ {n : ℕ} (M : Fin (n + 1) → Fin (n + 1) → ℝ) :
    (∑ i : Fin (n + 1), ∑ k : Fin (n + 1), if i = k then 0 else M i k ^ 2) =
      ∑ k : Fin n, M 0 k.succ ^ 2 + ∑ i : Fin n, M i.succ 0 ^ 2
        + ∑ i : Fin n, ∑ k : Fin n, if i = k then 0 else M i.succ k.succ ^ 2 := by
  have h0 : ∀ k : Fin n, (0 : Fin (n + 1)) ≠ k.succ := fun k => (Fin.succ_ne_zero k).symm
  simp only [Fin.sum_univ_succ, if_true, Fin.succ_ne_zero, h0, Fin.succ_inj,
    if_false, Finset.sum_add_distrib]
  ring

-- Proof idea: pointwise `(v_i v_k + M_ik)² = M_ik² + 2 v_i v_k M_ik + v_i² v_k²` off the diagonal,
--   and `∑_{i,k} v_i² v_k² - ∑_i v_i⁴ = (∑ v²)² - ∑ v⁴`.
-- Strictly easier than target because: a polynomial identity in free `v`, `M`.
/-- Square expansion of a rank-one-shifted off-diagonal sum. -/
lemma offdiag_shift_sq {n : ℕ} (v : Fin n → ℝ) (M : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ k : Fin n, if i = k then 0 else (v i * v k + M i k) ^ 2) =
      (∑ i : Fin n, ∑ k : Fin n, if i = k then 0 else M i k ^ 2)
        + 2 * (∑ i : Fin n, ∑ k : Fin n, if i = k then 0 else v i * v k * M i k)
        + (∑ a : Fin n, v a ^ 2) ^ 2 - ∑ a : Fin n, v a ^ 4 := by
  have hpt : ∀ i k : Fin n, (if i = k then 0 else (v i * v k + M i k) ^ 2) =
      (if i = k then 0 else M i k ^ 2) + 2 * (if i = k then 0 else v i * v k * M i k)
        + v i ^ 2 * v k ^ 2 - (if i = k then v i ^ 4 else 0) := by
    intro i k
    by_cases h : i = k
    · subst h; simp only [if_true]; ring
    · simp only [if_neg h]; ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- `O = O' + 2‖W'v‖² + 2 ∑_{a≠b} v_a v_b (W'²)_ab + (∑ v²)² - ∑ v⁴`, from the entry peels
`(W²)_{0,k+1} = (W'v)_k`, `(W²)_{i+1,0} = (W'v)_i`, `(W²)_{i+1,k+1} = v_i v_k + (W'²)_ik`. -/
lemma peel_O {n : ℕ} (W : Fin (n + 1) → Fin (n + 1) → ℝ) (hW : IsHollowSym W) :
    (∑ i : Fin (n + 1), ∑ k : Fin (n + 1),
        if i = k then 0 else (∑ j : Fin (n + 1), W i j * W j k) ^ 2) =
      (∑ i : Fin n, ∑ k : Fin n,
          if i = k then 0 else (∑ j : Fin n, peelW W i j * peelW W j k) ^ 2)
        + 2 * ∑ i : Fin n, (∑ j : Fin n, peelW W i j * peelV W j) ^ 2
        + 2 * (∑ a : Fin n, ∑ b : Fin n,
            if a = b then 0 else peelV W a * peelV W b * ∑ c : Fin n, peelW W a c * peelW W c b)
        + (∑ a : Fin n, peelV W a ^ 2) ^ 2 - ∑ a : Fin n, peelV W a ^ 4 := by
  have h0k : ∀ k : Fin n, (∑ j : Fin (n + 1), W 0 j * W j k.succ) =
      ∑ j : Fin n, peelW W k j * peelV W j := by
    intro k
    rw [Fin.sum_univ_succ, hW.2, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [peelW, peelV]
    rw [hW.1 j.succ k.succ]
    ring
  have hi0 : ∀ i : Fin n, (∑ j : Fin (n + 1), W i.succ j * W j 0) =
      ∑ j : Fin n, peelW W i j * peelV W j := by
    intro i
    rw [Fin.sum_univ_succ, hW.2, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [peelW, peelV]
    rw [hW.1 j.succ 0]
  have hik : ∀ i k : Fin n, (∑ j : Fin (n + 1), W i.succ j * W j k.succ) =
      peelV W i * peelV W k + ∑ j : Fin n, peelW W i j * peelW W j k := by
    intro i k
    rw [Fin.sum_univ_succ, hW.1 i.succ 0]
    simp only [peelW, peelV]
  have hs := offdiag_sum_succ (fun i k => ∑ j : Fin (n + 1), W i j * W j k)
  rw [hs]
  simp only [h0k, hi0, hik]
  rw [offdiag_shift_sq (peelV W) (fun i k => ∑ j : Fin n, peelW W i j * peelW W j k)]
  ring

-- Proof idea: `(∑_j W_ij v_j)² = ∑_a ∑_b W_ia W_ib v_a v_b` (`Finset.sum_mul_sum`); swap to put
--   `i` innermost, use `W_ia = W_ai` to get `∑_{a,b} v_a v_b (W²)_ab`; split `a = b` off
--   (`(W²)_aa = ∑_j W_aj²`).
-- Strictly easier than target because: a quadratic-form identity `‖Wv‖² = vᵀ W² v`.
lemma sym_mulVec_sq_sum {n : ℕ} (W : Fin n → Fin n → ℝ) (hW : IsHollowSym W) (v : Fin n → ℝ) :
    ∑ i : Fin n, (∑ j : Fin n, W i j * v j) ^ 2 =
      ∑ a : Fin n, v a ^ 2 * ∑ j : Fin n, W a j ^ 2
        + ∑ a : Fin n, ∑ b : Fin n,
            if a = b then 0 else v a * v b * ∑ c : Fin n, W a c * W c b := by
  have h1 : ∀ i : Fin n, (∑ j : Fin n, W i j * v j) ^ 2 =
      ∑ a : Fin n, ∑ b : Fin n, v a * v b * (W a i * W i b) := by
    intro i; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [hW.1 a i]; ring
  have h2 : ∑ i : Fin n, (∑ j : Fin n, W i j * v j) ^ 2 =
      ∑ a : Fin n, ∑ b : Fin n, v a * v b * ∑ c : Fin n, W a c * W c b := by
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
  have hpt : ∀ a b : Fin n, v a * v b * ∑ c : Fin n, W a c * W c b =
      (if a = b then v a ^ 2 * ∑ j : Fin n, W a j ^ 2 else 0) +
      (if a = b then 0 else v a * v b * ∑ c : Fin n, W a c * W c b) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have hdiag : ∑ c : Fin n, W a c * W c a = ∑ j : Fin n, W a j ^ 2 :=
        Finset.sum_congr rfl fun c _ => by rw [hW.1 c a]; ring
      rw [if_pos rfl, if_pos rfl, hdiag]; ring
    · rw [if_neg hab, if_neg hab]; ring
  rw [h2, Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hpt a b]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Recombination of the peeled invariants (pure `ring` after the four peel identities). -/
lemma peel_recombine {n : ℕ} (W : Fin (n + 1) → Fin (n + 1) → ℝ) (hW : IsHollowSym W) :
    m4form W = m4form (peelW W)
      + 6 * ((1 / 2) * (∑ i : Fin n, ∑ j : Fin n, peelW W i j ^ 2) * (∑ a : Fin n, peelV W a ^ 2)
        + 2 * ∑ a : Fin n, ∑ b : Fin n,
            if a = b then 0 else peelV W a * peelV W b * ∑ c : Fin n, peelW W a c * peelW W c b)
      + (3 * (∑ a : Fin n, peelV W a ^ 2) ^ 2 - 2 * ∑ a : Fin n, peelV W a ^ 4) := by
  have hW' : IsHollowSym (peelW W) := ⟨fun i j => hW.1 _ _, fun i => hW.2 _⟩
  unfold m4form
  rw [peel_t W hW, peel_Q W hW, peel_D W hW, peel_O W hW,
    sym_mulVec_sq_sum (peelW W) hW' (peelV W)]
  ring

/-- `E[f⁴] = m4form W`, by induction on `n`, peeling vertex `0`. -/
lemma moment4_eq_m4form (n : ℕ) (W : Fin n → Fin n → ℝ) (hW : IsHollowSym W) :
    moment4 W = m4form W := by
  induction n with
  | zero => simp [moment4, chaos2, m4form]
  | succ m ih =>
    have hW' : IsHollowSym (peelW W) := ⟨fun i j => hW.1 _ _, fun i => hW.2 _⟩
    rw [peel_moment4 W, linForm_moment4, peel_mixed_moment m (peelW W) hW' (peelV W),
      ih (peelW W) hW', peel_recombine W hW]

/-- `E[f⁴] = (3/4) t² + 2Q + 3(O - D)`. -/
lemma hollow_moment4_eq (n : ℕ) (W : Fin n → Fin n → ℝ) (hW : IsHollowSym W) :
    moment4 W =
      (3 / 4) * (∑ i : Fin n, ∑ j : Fin n, W i j ^ 2) ^ 2
        + 2 * (∑ i : Fin n, ∑ j : Fin n, W i j ^ 4)
        + 3 * ((∑ i : Fin n, ∑ k : Fin n,
                  if i = k then 0 else (∑ j : Fin n, W i j * W j k) ^ 2)
              - ∑ i : Fin n, (∑ j : Fin n, W i j ^ 2) ^ 2) :=
  moment4_eq_m4form n W hW

/-- Pointwise Cauchy–Schwarz over the `n - 2` middle indices `j ∉ {i, k}` (hollowness kills
the terms `j = i` and `j = k`). -/
lemma offdiag_pair_cs (n : ℕ) (W : Fin n → Fin n → ℝ) (hW : IsHollowSym W)
    (i k : Fin n) (hik : i ≠ k) :
    (∑ j : Fin n, W i j * W j k) ^ 2 ≤ ((n : ℝ) - 2) * ∑ j : Fin n, W i j ^ 2 * W j k ^ 2 := by
  set c : Fin n → ℝ := fun j => 1 - (if j = i then 1 else 0) - (if j = k then 1 else 0) with hc
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) c
    (fun j => W i j * W j k)
  have h1 : (∑ j : Fin n, c j * (W i j * W j k)) = ∑ j : Fin n, W i j * W j k := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hc]
    by_cases hji : j = i
    · subst hji; simp [hW.2]
    · by_cases hjk : j = k
      · subst hjk; simp [hW.2, hji]
      · simp [hji, hjk]
  have h2 : (∑ j : Fin n, c j ^ 2) = (n : ℝ) - 2 := by
    have hpt : ∀ j : Fin n, c j ^ 2 = 1 - (if j = i then 1 else 0) - (if j = k then 1 else 0) := by
      intro j; simp only [hc]
      by_cases hji : j = i
      · subst hji; simp [hik]
      · by_cases hjk : j = k
        · subst hjk; simp [hji]
        · simp [hji, hjk]
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp; ring
  have h3 : (∑ j : Fin n, (W i j * W j k) ^ 2) = ∑ j : Fin n, W i j ^ 2 * W j k ^ 2 := by
    refine Finset.sum_congr rfl (fun j _ => ?_); ring
  rw [h1, h2, h3] at hcs
  exact hcs

/-- `∑_{i ≠ k} ∑_j W_ij² W_jk² = D - Q` (symmetry turns column sums into row sums; ledger `M002`). -/
lemma offdiag_sq_sum (n : ℕ) (W : Fin n → Fin n → ℝ) (hW : IsHollowSym W) :
    (∑ i : Fin n, ∑ k : Fin n, if i = k then 0 else ∑ j : Fin n, W i j ^ 2 * W j k ^ 2) =
      (∑ i : Fin n, (∑ j : Fin n, W i j ^ 2) ^ 2) - ∑ i : Fin n, ∑ j : Fin n, W i j ^ 4 := by
  have hpt : ∀ i k : Fin n, (if i = k then 0 else ∑ j : Fin n, W i j ^ 2 * W j k ^ 2) =
      (∑ j : Fin n, W i j ^ 2 * W j k ^ 2) -
        (if i = k then ∑ j : Fin n, W i j ^ 2 * W j k ^ 2 else 0) := by
    intro i k; by_cases h : i = k <;> simp [h]
  simp only [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hA : (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, W i j ^ 2 * W j k ^ 2) =
      ∑ i : Fin n, (∑ j : Fin n, W i j ^ 2) ^ 2 := by
    rw [← Internal.hollow_sum_sq_mul_col
      n W hW]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
  have hB : (∑ i : Fin n, ∑ j : Fin n, W i j ^ 2 * W j i ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, W i j ^ 4 := by
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hW.1 j i]; ring
  rw [hA, hB]

/-- `Φ₂ ≥ 0`: `O ≤ (n - 2)(D - Q)`, summing `offdiag_pair_cs` over `i ≠ k`. -/
lemma hollow_offdiag_cauchy_schwarz (n : ℕ) (hn : 2 ≤ n) (W : Fin n → Fin n → ℝ)
    (hW : IsHollowSym W) :
    (∑ i : Fin n, ∑ k : Fin n, if i = k then 0 else (∑ j : Fin n, W i j * W j k) ^ 2) ≤
      ((n : ℝ) - 2) * ((∑ i : Fin n, (∑ j : Fin n, W i j ^ 2) ^ 2)
                        - ∑ i : Fin n, ∑ j : Fin n, W i j ^ 4) := by
  rw [← offdiag_sq_sum n W hW, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ => ?_)
  by_cases h : i = k
  · simp [h]
  · rw [if_neg h, if_neg h]
    exact offdiag_pair_cs n W hW i k h

/-- `Φ₁ ≥ 0`: `t² ≤ n(n-1) Q`, Cauchy–Schwarz over `Fin n × Fin n` against the off-diagonal
indicator (hollowness), whose squared norm is `n(n-1)`. -/
lemma hollow_quartic_cauchy_schwarz (n : ℕ) (W : Fin n → Fin n → ℝ) (hW : IsHollowSym W) :
    (∑ i : Fin n, ∑ j : Fin n, W i j ^ 2) ^ 2 ≤
      ((n : ℝ) * ((n : ℝ) - 1)) * ∑ i : Fin n, ∑ j : Fin n, W i j ^ 4 := by
  set c : Fin n × Fin n → ℝ := fun p => if p.1 = p.2 then 0 else 1 with hc
  set g : Fin n × Fin n → ℝ := fun p => W p.1 p.2 ^ 2 with hg
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n)) c g
  have h1 : (∑ p : Fin n × Fin n, c p * g p) = ∑ i : Fin n, ∑ j : Fin n, W i j ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp only [hc, hg]
    by_cases h : i = j
    · subst h; simp [hW.2]
    · simp [h]
  have h2 : (∑ p : Fin n × Fin n, c p ^ 2) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ i : Fin n, (∑ j : Fin n, c (i, j) ^ 2) = (n : ℝ) - 1 := by
      intro i
      have hpt : ∀ j : Fin n, c (i, j) ^ 2 = 1 - (if i = j then 1 else 0) := by
        intro j; simp only [hc]; by_cases h : i = j <;> simp [h]
      simp only [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      simp
    simp only [hrow]
    simp; ring
  have h3 : (∑ p : Fin n × Fin n, g p ^ 2) = ∑ i : Fin n, ∑ j : Fin n, W i j ^ 4 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp only [hg]; ring
  rw [h1, h2, h3] at hcs
  exact hcs

end Degree2RademacherChaos.Internal

namespace Degree2RademacherChaos
open Internal

/--
Main theorem: sharp `(15 n² - 63 n + 68) / (n (n - 1))` finite-dimensional degree-2 Rademacher chaos kurtosis bound.
For every `n ≥ 2` and every hollow symmetric real weight matrix `W : Fin n → Fin n → ℝ`,
the degree-2 homogeneous Rademacher chaos `f_W(ε) = ∑_{i < j} W_{ij} ε_i ε_j` satisfies
`n (n - 1) · E_ε[f_W(ε)⁴] ≤ (15 n² - 63 n + 68) · (E_ε[f_W(ε)²])²`,
and hence, whenever `E[f_W²] > 0` (so `W ≠ 0` and the kurtosis is defined),
`E[f_W⁴] / (E[f_W²])² ≤ (15 n² - 63 n + 68) / (n (n - 1)) = 15 - (48 n - 68) / (n (n - 1))`.
At `W = 0` both moments vanish and the quotient is undefined; the cross-multiplied
form above holds trivially.

Equality holds universally for every `n ≥ 2` on the complete-graph uniform chaos `W = J_n - I_n`
(`n = 2: 1`, `n = 3: 7/3`, `n = 4: 14/3`, `n = 5: 32/5`, ..., `→ 15`, proved below in
`complete_graph_sharp_all_n`). Complete proofs are given below for `n = 2`
(`degree2_rademacher_chaos_kurtosis_n2`) and `n = 3` (`degree2_rademacher_chaos_kurtosis_n3`).
Informal context: this ceiling is below the Bonami–Beckner constant (`81`), the asymptotic
Gaussian chaos value (`15`), and the finite-`n` value `(15 n² - 39 n + 36) / (n (n - 1))`, which
is informally the kurtosis of Gaussian chaos on `K_n`. Only the scalar inequality between the two
explicit formulas is proved, in `gaussian_chaos_exceeds_all_n_ge_3`; the Gaussian identification
is not formalized. Moreover, in the exact algebraic identity
`E[f_W⁴] = 3 A² + 3 Tr(W⁴) - 6 ∑_j d_j² + 4 ∑_{i < j} W_{ij}⁴`, decoupling the spectral term
`3 Tr(W⁴)` from the vertex-degree/edge penalty `-6 ∑_j d_j² + 4 ∑ W_{ij}⁴` fails at `n = 4`:
`decoupled_degree_penalty_fails_n4` proves existence of a hollow symmetric `4 × 4` matrix with
`A = 2` where `6 ∑ d_j² - 4 ∑ W_{ij}⁴ < ((24 · 4 - 32) / (4 · 3)) A²` (`64 / 3`); the perfect
matching `M₂` calculation (giving `16 < 64 / 3`, i.e., `4 < 16 / 3` per unit `A²`) supplies the
internal proof witness rather than a named-matrix conclusion of the compared theorem.
-/
theorem degree2_rademacher_chaos_kurtosis_le
    (n : ℕ) (hn : 2 ≤ n)
    (W : Fin n → Fin n → ℝ) (hW : IsHollowSym W) :
    ((n : ℝ) * ((n : ℝ) - 1)) * moment4 W ≤
      (15 * (n : ℝ) ^ 2 - 63 * (n : ℝ) + 68) * (moment2 W) ^ 2 := by
  rcases Nat.lt_or_ge n 3 with hlt | h3
  · -- `n = 2`: closed by the verified base case.
    obtain rfl : n = 2 := by omega
    have h := degree2_rademacher_chaos_kurtosis_n2 W hW
    norm_num at h ⊢
    linarith
  · have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3
    have h2 := hollow_moment2_eq n W hW
    have h4 := hollow_moment4_eq n W hW
    have hO := hollow_offdiag_cauchy_schwarz n hn W hW
    have hF := hollow_four_index_sos_bound n W hW
    have hQ := hollow_quartic_cauchy_schwarz n W hW
    set t : ℝ := ∑ i : Fin n, ∑ j : Fin n, W i j ^ 2 with ht
    set Q : ℝ := ∑ i : Fin n, ∑ j : Fin n, W i j ^ 4 with hQdef
    set D : ℝ := ∑ i : Fin n, (∑ j : Fin n, W i j ^ 2) ^ 2 with hD
    set O : ℝ := ∑ i : Fin n, ∑ k : Fin n,
      if i = k then 0 else (∑ j : Fin n, W i j * W j k) ^ 2 with hOdef
    set x : ℝ := (n : ℝ) with hx
    rw [h4, h2]
    have s5 : 0 ≤ t ^ 2 + Q - 3 * D - O := by linarith
    have s4 : 0 ≤ (x - 2) * (D - Q) - O := by linarith
    have s6 : 0 ≤ (x * (x - 1)) * Q - t ^ 2 := by linarith
    have hm : 0 ≤ x * (x - 1) := by nlinarith
    have key :
        2 * (x + 1) * ((15 * x ^ 2 - 63 * x + 68) * ((1 / 2) * t) ^ 2
          - (x * (x - 1)) * ((3 / 4) * t ^ 2 + 2 * Q + 3 * (O - D))) =
        2 * (7 * x - 17) * ((x * (x - 1)) * Q - t ^ 2)
          + 24 * (x * (x - 1)) * ((x - 2) * (D - Q) - O)
          + 6 * (x * (x - 1)) * (x - 3) * (t ^ 2 + Q - 3 * D - O) := by
      ring
    have hrhs : 0 ≤ 2 * (x + 1) * ((15 * x ^ 2 - 63 * x + 68) * ((1 / 2) * t) ^ 2
          - (x * (x - 1)) * ((3 / 4) * t ^ 2 + 2 * Q + 3 * (O - D))) := by
      rw [key]
      have a1 : 0 ≤ 2 * (7 * x - 17) := by linarith
      have a3 : 0 ≤ 6 * (x * (x - 1)) * (x - 3) :=
        mul_nonneg (mul_nonneg (by norm_num) hm) (by linarith)
      have := mul_nonneg a1 s6
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) hm) s4
      have := mul_nonneg a3 s5
      linarith
    have hpos : 0 < 2 * (x + 1) := by linarith
    have := (mul_nonneg_iff_of_pos_left hpos).1 hrhs
    linarith


end Degree2RademacherChaos
