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

Pending independent statement audit and cold verification receipts (`scripts/check.sh`,
`PrintAxioms.lean`, `scripts/kernel_replay.sh` + standalone `nanoda 0.4.32`, and sandboxed
`bwrap` `lake comparator`).
