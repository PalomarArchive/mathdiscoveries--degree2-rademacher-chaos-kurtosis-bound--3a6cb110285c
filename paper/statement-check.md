# Statement check of the companion paper

Section 5 of the companion paper tracks 13 claims: the 6 compared theorems (C01 to C06) and 7 supporting lemmas (S01 to S07). For each one, an AI system read the statement printed in the paper beside its Lean statement and asked whether they say the same thing. All 13 were graded `exact`. The table says what was compared.

The check was made on the first draft of the paper. The 13 statements have not changed since. [`fidelity-audit.json`](fidelity-audit.json) records the SHA-256 digest of each paper statement and each Lean statement, and the list of claims made in the abstract.

This is a check of wording, not of the proofs. The Lean kernel checks the proofs. No human mathematician has yet refereed the proof or this table.

All Lean names below begin with `Degree2RademacherChaos.`

| Claim | In the paper | Lean declaration | Grade | What was compared |
|---|---|---|---|---|
| C01 | Theorem 1.1, main bound | `degree2_rademacher_chaos_kurtosis_le` | exact | Same bound for every n ≥ 2 and every hollow symmetric W, with W = 0 included. The Lean statement is the product form; the ratio form for W ≠ 0 is prose. |
| C02 | sharpness | `complete_graph_sharp_all_n` | exact | Equality for every n ≥ 2 at W = J_n − I_n, including the clause that this matrix is hollow and symmetric. |
| C03 | case n = 2 | `degree2_rademacher_chaos_kurtosis_n2` | exact | Same inequality, with ceiling 1. That equality holds is part of the proof, not of the Lean statement. |
| C04 | case n = 3 | `degree2_rademacher_chaos_kurtosis_n3` | exact | Same inequality, with ceiling 7/3. |
| C05 | Gaussian comparison | `gaussian_chaos_exceeds_all_n_ge_3` | exact | Same strict inequality between the two rational functions for every n ≥ 3. That the right side is the Gaussian value is prose, and the paper says so. |
| C06 | decoupled bound at n = 4 | `decoupled_degree_penalty_fails_n4` | exact | The Lean statement asserts that some hollow symmetric 4 × 4 matrix violates the bound. The witness, the matching M_2 with 16 < 64/3, is in the proof term, not in the statement. |
| S01 | second moment | `Internal.hollow_moment2_eq` | exact | Same identity, for every n. |
| S02 | mixed sign pairs | `Internal.chaos2_sq_sign_pair` | exact | Same two cases, a = b and a ≠ b, for every n. |
| S03 | fourth moment of a linear form | `Internal.linForm_moment4` | exact | Same identity, for every n and every vector v. |
| S04 | fourth moment of the chaos | `Internal.hollow_moment4_eq` | exact | Same identity in the invariants t, Q, O and D. The trace form in the paper is prose algebra. |
| S05 | first square-sum bound (s₆ ≥ 0) | `Internal.hollow_quartic_cauchy_schwarz` | exact | Same inequality, for every n. |
| S06 | second square-sum bound (s₄ ≥ 0) | `Internal.hollow_offdiag_cauchy_schwarz` | exact | Same inequality with the same hypothesis n ≥ 2, which the proof does not use. |
| S07 | third square-sum bound (s₅ ≥ 0) | `Internal.hollow_four_index_sos_bound` | exact | Same inequality, for every n. |
