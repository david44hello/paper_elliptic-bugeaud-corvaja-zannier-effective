# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements relate to the frozen `v2.04`
manuscript (*The elliptic Bugeaud–Corvaja–Zannier bound holds effectively*, Dave Goel, December
10, 2026, 19 pp.), and how the release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

Both declarations in `comparator.json` are **100% unconditional** and depend strictly on Mathlib
and Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`EllipticGCD.exceptional_height_comparison`** (**Lemma 3.1 complete**, `lem:weil`, lines
   `410–437`, proved in `EllipticGCD/Paper/Statements.lean` via `Local.lean` and `Global.lean`):
   - For any two affine Weierstrass points `P, Q : AffinePairPoint K` over any number field `K`
     with integral models (`w P.a ≤ 1 ∧ w P.b ≤ 1` at all finite places `w`), proves:
     - the exact finite-place identity `2 * exceptionalLocal w.val P Q = min (log⁺ (w P.x)) (log⁺ (w Q.x))`;
     - the archimedean local bounds `0 ≤ exceptionalLocal w.val P Q` and
       `2 * exceptionalLocal w.val P Q ≤ min (log⁺ (w P.x) + log (localCoeff w.val P)) (log⁺ (w Q.x) + log (localCoeff w.val Q))`;
     - and the global height inequalities
       `gcdHeight P Q ≤ 2 * exceptionalHeight P Q ≤ min (h(P.x) + coeffHeight P, h(Q.x) + coeffHeight Q)`.
   - **Stronger-in-Lean archimedean error:** `EllipticGCD/Proofs/Archimedean.lean` proves both
     exact base-field descent (`coefficient_correction_descends`) and that Lean's sharper
     `log (1 + v P.a + v P.b)` bound strictly implies the printed `2 * log (16 * (C_1 * C_2)^(3/2))`
     bound (`arch_local_printed`).

2. **`EllipticGCD.rational_height_comparison`** (**Section 5, eq. (5.1) behind Theorem 1.2**,
   lines `527–543`, proved in `EllipticGCD/Proofs/RationalGlobal.lean` via `Rational.lean`):
   - For any pair of rational functions `p i / q i` over a number field `k` with `q i ≠ 0`,
     `(p i).natDegree = (q i).natDegree + 1`, and `IsCoprime (q false) (q true)`, produces a single
     constant `C : ℝ` uniform over every number field extension `F / k` and every `x : F` away from
     the poles of `q false, q true` such that
     `|h_gcd(z false, z true) - h_fin(x)| ≤ C`.

## 2. Companion Library Modules (`EllipticGCD/`)

All `10` modules under `EllipticGCD/` (`9` unconditional + `1` isolated conditional companion),
root `EllipticGCD.lean`, and `RegistrySolution.lean` (`12` zero-sorry proof modules total) compile
with zero `sorry` on `[propext, Classical.choice, Quot.sound]`:

- **Unconditional supporting modules (`EllipticGCD/Proofs/*`):**
  - `Archimedean.lean`: `coefficient_correction_descends` and `arch_local_printed` (connecting
    Lean's sharper Lemma 3.1 archimedean bound to the printed constant).
  - `Rational.lean`: `rational_local_error` (explicit `(4d + 2) log D` non-archimedean local error).
  - `Charts.lean`: `weierstrass_chart_cover` and `chart_modulus_bezout` (Proposition 3.3 /
    Appendix B two-open chart cover on homogeneous short Weierstrass cubics and explicit Bézout
    modulus identity).
  - `Twist.lean`: `twist_over_sqrt_five` and `twist_mod_three` (Example 1.4 explicit affine
    equivalence over `ℚ(√5)` and affine point counts over `𝔽_3`).
- **Isolated conditional companion (`EllipticGCD/Companion/Vojta.lean`; NEVER imported by
  `EllipticGCD.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`):**
  - Restates the **UNREFEREED** statements-only explicit Vojta inequality of Alpöge and an
    anonymous collaborator (December 7, 2026) as an explicit named `Prop` hypothesis
    `VojtaExplicitAt d` (zero Lean axioms) and proves `zero_boundary_bound` (zero boundary and
    empty `S` specialization).

## 3. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv`:
- **Theorem 1.1** (full effective generalized elliptic gcd bound over number fields);
- **Theorem 1.2** geometric isogeny identification, Néron–Tate canonical height, and Siegel steps;
- **Theorem 1.3** (explicit exceptional-curve degree threshold for isogenous curves);
- **Corollary 1.5** (effective elliptic divisibility sequence gcd bound and failure on isogenous curves);
- **Lemma 2.4**, the full five-chart blowup presentation of **Proposition 3.3 / Appendix B**, and
  **Lemmas 4.1–4.2**;
- The rational non-isogeny, infinite order, and limiting ratio assertions of **Example 1.4**.

## 4. Verification

Independently verified from a cold checkout on Freeze #1 commit `c04fc3a4805a751ee19e41fe5425fa5ad6d20493`
(`tree 89e15217ecc4f7d4c34b4e95bd8ea23609327ef2`; all `14` tracked `.lean` files, `comparator.json`,
`CLAIM_MAP.tsv`, `AUDIT.md`, scripts, and manifests carry over byte-identically into this doc-only
Row-1 commit):

- **Cold `bash scripts/check.sh`:** `Build completed successfully (3495 jobs)` + `(3491 jobs)`, `0`
  errors and `0` warnings across all `12` zero-sorry proof modules (`10` `EllipticGCD/*` +
  `EllipticGCD.lean` + `RegistrySolution.lean`), `10` mapped declarations across `5` mapped rows,
  `AUDIT.md` exact match.
- **Axiom Reports:** `PrintAxioms.lean` (`2/2`) and full public-theorem probe (`14/14`) strictly
  `[propext, Classical.choice, Quot.sound]`, `0` custom axioms.
- **Whole-Library Kernel Replay (`7/7` independent kernels):** `leanchecker` olean replay (`10` leaf
  modules + `1` declaration-free root parent = `11` inventoried, `121 s`); `leanexport` (`141/141`
  safe names, `60,736` records, `446,361,559` bytes, SHA-256
  `4aaa967cfd49cd0f562ff0ddfbc08c7fecde6aa7a2e54d7c6a38db96805975e7`) accepted by
  `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` (`60,733`
  decls), bundled `nanoda` (`62,922` decls), `con-leche --verified` (`60,736` decls),
  `con-ron --verified` (`60,736` decls), and standalone `nanoda 0.4.32` (`62,922` decls, `0` errors).
- **Sandboxed `bwrap` `lake comparator` (`4/4` PASS, both targets):** standard, external
  `nanoda 0.4.32`, `--paranoid` (all `6/6` kernels on `59,359` decls), and negative control
  (mutated `localCoeff` `1 +` -> `2 +`) cleanly rejected (`exit 1`).
