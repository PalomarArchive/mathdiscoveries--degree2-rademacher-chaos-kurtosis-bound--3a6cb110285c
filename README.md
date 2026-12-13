# Sharp `(15 n² - 63 n + 68) / (n (n - 1))` Finite-Dimensional Kurtosis Bound for Degree-2 Rademacher Chaos

Standalone pure-kernel Lean 4 + Mathlib formalization (`Degree2RademacherChaos`) proving all `6` of `6` compared theorems unconditionally with zero `sorry` outside `Challenge.lean`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

- **Companion page:** https://mathdiscoveries.org/results/degree2-rademacher-chaos-kurtosis-bound
- **Author:** Tyler B. Hughes (generated and checked by AI systems)
- **Referee status:** No human mathematician has yet refereed the proof.

## Compared Theorems (`Challenge.lean` / `Solution.lean` / `comparator.json`)

1. `Degree2RademacherChaos.degree2_rademacher_chaos_kurtosis_le`: for all `n ≥ 2` and hollow symmetric `W : Fin n → Fin n → ℝ`, `n(n - 1) · moment4 W ≤ (15 n² - 63 n + 68) · (moment2 W)²`.
2. `Degree2RademacherChaos.complete_graph_sharp_all_n`: for all `n ≥ 2`, `completeW n` is hollow symmetric and attains exact equality.
3. `Degree2RademacherChaos.degree2_rademacher_chaos_kurtosis_n2`: direct `n = 2` proof.
4. `Degree2RademacherChaos.degree2_rademacher_chaos_kurtosis_n3`: direct `n = 3` proof (`6 · moment4 W ≤ 14 · (moment2 W)²`).
5. `Degree2RademacherChaos.gaussian_chaos_exceeds_all_n_ge_3`: the scalar inequality `(15 n² - 63 n + 68) / (n(n - 1)) < (15 n² - 39 n + 36) / (n(n - 1))` for all `n ≥ 3`. Informally, the right side is the kurtosis of the Gaussian quadratic form `(1/2) gᵀ (J_n - I_n) g`; that identification is not formalized.
6. `Degree2RademacherChaos.decoupled_degree_penalty_fails_n4`: existence of a hollow symmetric `4 × 4` matrix with `A = 2` where the decoupled spectral/degree penalty falls strictly below `((24 · 4 - 32) / (4 · 3)) A²`.

## Local Verification

```bash
lake build Degree2RademacherChaos Challenge Solution Degree2RademacherChaos.Sanity Degree2RademacherChaos.Verify
lake env lean Degree2RademacherChaos/Verify.lean
```

`Degree2RademacherChaos/Verify.lean` runs `61` explicit axiom queries: `6` specification definitions and `6` compared theorems (the `12` core API declarations) plus `49` supporting lemmas. Public helper definitions under `Degree2RademacherChaos.Internal` (for example `Internal.flipEquiv`, `Internal.m4form`) have no standalone query and are covered only through the axiom closures of the theorems that use them.

`Degree2RademacherChaos/Sanity.lean` provides `17` public theorems covering affirmative and negative tests for each of the `6` specification definitions in `Challenge.lean` and explicit hypothesis-satisfiability witnesses for all `5` binder-bearing compared theorems.

## Prior Work

- Christian Döbler and Kai Krokowski, *On the fourth moment condition for Rademacher chaos*, Ann. Inst. Henri Poincaré Probab. Stat. 55 (2019), 61–97 (`arXiv:1706.00751`, `doi:10.1214/17-AIHP876`, `Zbl 1415.60027`): computes the `K_n` fourth-moment value for an intermediate-value counterexample without claiming maximality.
- Simai He, Zhi-Quan Luo, Jiawang Nie, and Shuzhong Zhang, *Semidefinite relaxation bounds for indefinite homogeneous quadratic optimization*, SIAM J. Optim. 19 (2008), 503–523 (`doi:10.1137/070679041`, `Zbl 1180.90218`).
- Simai He, Jiawei Zhang, and Shuzhong Zhang, *Bounding probability of small deviation: a fourth moment approach*, Math. Oper. Res. 35 (2010) (`doi:10.1287/moor.1090.0438`, `Zbl 1217.60015`).
- Guangqu Zheng, *A Peccati–Tudor type theorem for Rademacher chaoses* (2019, `arXiv:1708.05283`, `doi:10.1051/ps/2019013`, `Zbl 1506.60036`).
- Peigan Gao and Jian Qian, *Fourth-Moment Geometry of Rademacher Sums* (`arXiv:2608.17802`, 2026).
- Lluís Eriksson, *Vector Tomaszewski Inequalities, Exact Small-n Extremals, and Moment Geometry of Rademacher Quadratic Chaos* (`https://github.com/lluiseriksson/vector-tomaszewski-rademacher-chaos`, Dec 2026, dimension-free/spectral kurtosis ceiling `< 15`).
- Aline Bonami, *Étude des coefficients de Fourier des fonctions de L^p(G)*, Ann. Inst. Fourier (Grenoble) 20 (1970), no. 2, 335–402 (`doi:10.5802/aif.357`, `Zbl 0211.43401`).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
