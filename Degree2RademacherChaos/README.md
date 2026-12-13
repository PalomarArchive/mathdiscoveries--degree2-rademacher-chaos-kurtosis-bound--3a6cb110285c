# `Degree2RademacherChaos` Module Layout

- `Defs.lean`: 6 tactic-free specification definitions (`sign`, `IsHollowSym`, `chaos2`, `moment2`, `moment4`, `completeW`).
- `CubeOrthogonality.lean`: coordinate-flip sign cancellation and exact second moment `moment2_eq`.
- `MatrixBounds.lean`: row-erased pairwise Cauchy–Schwarz bound and four-index inequality `O + 3D ≤ t² + Q`.
- `LinearMoments.lean`: degree-1 Khintchine second and fourth moment identities.
- `Sharpness.lean`: universal `K_n` sharpness, `n = 2` and `n = 3` proofs, scalar comparison with the informal Gaussian `K_n` kurtosis formula, and `n = 4` decoupling obstruction.
- `Main.lean`: vertex-peeling fourth-moment identity and coupled three-term SOS proof of `degree2_rademacher_chaos_kurtosis_le`.
- `Sanity.lean`: 17 public theorems: tests of the 6 specification definitions and hypothesis-satisfiability witnesses.
- `Verify.lean`: 61 explicit `#check` / `#print axioms` queries: the 12 core declarations (6 specification definitions and 6 compared theorems) plus 49 supporting lemmas. Public helper definitions under `Degree2RademacherChaos.Internal` (for example `Internal.flipEquiv`, `Internal.m4form`) are outside the standalone query list and are covered only through the axiom closures of the theorems that use them.
