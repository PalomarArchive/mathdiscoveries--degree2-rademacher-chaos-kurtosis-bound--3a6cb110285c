/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Degree2RademacherChaos

/-!
# Verification Entrypoint

Runs 61 explicit `#check` / `#print axioms` queries: the 6 specification
definitions shared with `Challenge.lean` (`sign`, `IsHollowSym`, `chaos2`,
`moment2`, `moment4`, `completeW`), the 6 compared theorems (together the 12
core API declarations), and 49 supporting lemmas. Public helper definitions in
`Degree2RademacherChaos.Internal` (for example `Internal.flipEquiv` and
`Internal.m4form`) receive no standalone query; they are covered only through
the axiom closures of the theorems that use them.
-/

#check @Degree2RademacherChaos.sign
#print axioms Degree2RademacherChaos.sign

#check @Degree2RademacherChaos.IsHollowSym
#print axioms Degree2RademacherChaos.IsHollowSym

#check @Degree2RademacherChaos.chaos2
#print axioms Degree2RademacherChaos.chaos2

#check @Degree2RademacherChaos.moment2
#print axioms Degree2RademacherChaos.moment2

#check @Degree2RademacherChaos.moment4
#print axioms Degree2RademacherChaos.moment4

#check @Degree2RademacherChaos.completeW
#print axioms Degree2RademacherChaos.completeW

#check @Degree2RademacherChaos.degree2_rademacher_chaos_kurtosis_le
#print axioms Degree2RademacherChaos.degree2_rademacher_chaos_kurtosis_le

#check @Degree2RademacherChaos.complete_graph_sharp_all_n
#print axioms Degree2RademacherChaos.complete_graph_sharp_all_n

#check @Degree2RademacherChaos.degree2_rademacher_chaos_kurtosis_n2
#print axioms Degree2RademacherChaos.degree2_rademacher_chaos_kurtosis_n2

#check @Degree2RademacherChaos.degree2_rademacher_chaos_kurtosis_n3
#print axioms Degree2RademacherChaos.degree2_rademacher_chaos_kurtosis_n3

#check @Degree2RademacherChaos.gaussian_chaos_exceeds_all_n_ge_3
#print axioms Degree2RademacherChaos.gaussian_chaos_exceeds_all_n_ge_3

#check @Degree2RademacherChaos.decoupled_degree_penalty_fails_n4
#print axioms Degree2RademacherChaos.decoupled_degree_penalty_fails_n4

#check @Degree2RademacherChaos.Internal.chaos2_cons
#print axioms Degree2RademacherChaos.Internal.chaos2_cons

#check @Degree2RademacherChaos.Internal.chaos2_dropW_flip
#print axioms Degree2RademacherChaos.Internal.chaos2_dropW_flip

#check @Degree2RademacherChaos.Internal.chaos2_sign_pair_avg
#print axioms Degree2RademacherChaos.Internal.chaos2_sign_pair_avg

#check @Degree2RademacherChaos.Internal.chaos2_split_vertex
#print axioms Degree2RademacherChaos.Internal.chaos2_split_vertex

#check @Degree2RademacherChaos.Internal.chaos2_sq_expand
#print axioms Degree2RademacherChaos.Internal.chaos2_sq_expand

#check @Degree2RademacherChaos.Internal.chaos2_sq_sign_offdiag
#print axioms Degree2RademacherChaos.Internal.chaos2_sq_sign_offdiag

#check @Degree2RademacherChaos.Internal.chaos2_sq_sign_pair
#print axioms Degree2RademacherChaos.Internal.chaos2_sq_sign_pair

#check @Degree2RademacherChaos.Internal.chaos2_term_mul
#print axioms Degree2RademacherChaos.Internal.chaos2_term_mul

#check @Degree2RademacherChaos.Internal.cube_avg_one
#print axioms Degree2RademacherChaos.Internal.cube_avg_one

#check @Degree2RademacherChaos.Internal.cube_norm_succ
#print axioms Degree2RademacherChaos.Internal.cube_norm_succ

#check @Degree2RademacherChaos.Internal.cube_sum_cons
#print axioms Degree2RademacherChaos.Internal.cube_sum_cons

#check @Degree2RademacherChaos.Internal.cube_sum_succ
#print axioms Degree2RademacherChaos.Internal.cube_sum_succ

#check @Degree2RademacherChaos.Internal.dropW_hollowSym
#print axioms Degree2RademacherChaos.Internal.dropW_hollowSym

#check @Degree2RademacherChaos.Internal.flipAt_flipAt
#print axioms Degree2RademacherChaos.Internal.flipAt_flipAt

#check @Degree2RademacherChaos.Internal.hollow_four_index_sos_bound
#print axioms Degree2RademacherChaos.Internal.hollow_four_index_sos_bound

#check @Degree2RademacherChaos.Internal.hollow_moment2_eq
#print axioms Degree2RademacherChaos.Internal.hollow_moment2_eq

#check @Degree2RademacherChaos.Internal.hollow_moment4_eq
#print axioms Degree2RademacherChaos.Internal.hollow_moment4_eq

#check @Degree2RademacherChaos.Internal.hollow_offdiag_cauchy_schwarz
#print axioms Degree2RademacherChaos.Internal.hollow_offdiag_cauchy_schwarz

#check @Degree2RademacherChaos.Internal.hollow_pair_cauchy_schwarz
#print axioms Degree2RademacherChaos.Internal.hollow_pair_cauchy_schwarz

#check @Degree2RademacherChaos.Internal.hollow_quartic_cauchy_schwarz
#print axioms Degree2RademacherChaos.Internal.hollow_quartic_cauchy_schwarz

#check @Degree2RademacherChaos.Internal.hollow_sum_sq_eq_two_upper
#print axioms Degree2RademacherChaos.Internal.hollow_sum_sq_eq_two_upper

#check @Degree2RademacherChaos.Internal.hollow_sum_sq_mul_col
#print axioms Degree2RademacherChaos.Internal.hollow_sum_sq_mul_col

#check @Degree2RademacherChaos.Internal.hollow_sum_sq_mul_row
#print axioms Degree2RademacherChaos.Internal.hollow_sum_sq_mul_row

#check @Degree2RademacherChaos.Internal.linForm_cons
#print axioms Degree2RademacherChaos.Internal.linForm_cons

#check @Degree2RademacherChaos.Internal.linForm_flip_of_zero
#print axioms Degree2RademacherChaos.Internal.linForm_flip_of_zero

#check @Degree2RademacherChaos.Internal.linForm_moment4
#print axioms Degree2RademacherChaos.Internal.linForm_moment4

#check @Degree2RademacherChaos.Internal.linForm_moments
#print axioms Degree2RademacherChaos.Internal.linForm_moments

#check @Degree2RademacherChaos.Internal.linSum_cons
#print axioms Degree2RademacherChaos.Internal.linSum_cons

#check @Degree2RademacherChaos.Internal.linSum_moment2
#print axioms Degree2RademacherChaos.Internal.linSum_moment2

#check @Degree2RademacherChaos.Internal.linSum_moment4
#print axioms Degree2RademacherChaos.Internal.linSum_moment4

#check @Degree2RademacherChaos.Internal.linSum_moments
#print axioms Degree2RademacherChaos.Internal.linSum_moments

#check @Degree2RademacherChaos.Internal.moment2_eq
#print axioms Degree2RademacherChaos.Internal.moment2_eq

#check @Degree2RademacherChaos.Internal.moment4_eq_m4form
#print axioms Degree2RademacherChaos.Internal.moment4_eq_m4form

#check @Degree2RademacherChaos.Internal.offdiag_pair_cs
#print axioms Degree2RademacherChaos.Internal.offdiag_pair_cs

#check @Degree2RademacherChaos.Internal.offdiag_shift_sq
#print axioms Degree2RademacherChaos.Internal.offdiag_shift_sq

#check @Degree2RademacherChaos.Internal.offdiag_sq_sum
#print axioms Degree2RademacherChaos.Internal.offdiag_sq_sum

#check @Degree2RademacherChaos.Internal.offdiag_sum_succ
#print axioms Degree2RademacherChaos.Internal.offdiag_sum_succ

#check @Degree2RademacherChaos.Internal.peel_D
#print axioms Degree2RademacherChaos.Internal.peel_D

#check @Degree2RademacherChaos.Internal.peel_O
#print axioms Degree2RademacherChaos.Internal.peel_O

#check @Degree2RademacherChaos.Internal.peel_Q
#print axioms Degree2RademacherChaos.Internal.peel_Q

#check @Degree2RademacherChaos.Internal.peel_mixed_moment
#print axioms Degree2RademacherChaos.Internal.peel_mixed_moment

#check @Degree2RademacherChaos.Internal.peel_moment4
#print axioms Degree2RademacherChaos.Internal.peel_moment4

#check @Degree2RademacherChaos.Internal.peel_recombine
#print axioms Degree2RademacherChaos.Internal.peel_recombine

#check @Degree2RademacherChaos.Internal.peel_t
#print axioms Degree2RademacherChaos.Internal.peel_t

#check @Degree2RademacherChaos.Internal.sign_flipAt
#print axioms Degree2RademacherChaos.Internal.sign_flipAt

#check @Degree2RademacherChaos.Internal.sum_eq_zero_of_flip_neg
#print axioms Degree2RademacherChaos.Internal.sum_eq_zero_of_flip_neg

#check @Degree2RademacherChaos.Internal.sum_sign_four
#print axioms Degree2RademacherChaos.Internal.sum_sign_four

#check @Degree2RademacherChaos.Internal.sum_sq_erase_eq
#print axioms Degree2RademacherChaos.Internal.sum_sq_erase_eq

#check @Degree2RademacherChaos.Internal.sym_mulVec_sq_sum
#print axioms Degree2RademacherChaos.Internal.sym_mulVec_sq_sum
