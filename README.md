# Exceptional-Divisor & Rational-Function GCD Height Comparisons (Lemma 3.1 & Section 5) — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v2.04 (December 10, 2026)  
**Paper:** *The elliptic Bugeaud–Corvaja–Zannier bound holds effectively* (19 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.25027274 (v2.04: https://doi.org/10.5281/zenodo.25027275)  
**Hexagon:** https://hexagonmath.org/2612.01095

## Scope of the Lean 4 Formalization

This branch carries the pure Apache-2.0 Lean 4.35.0 formalization of **Lemma 3.1** (complete
exceptional-divisor height comparison for integral short Weierstrass models over number fields) and
**Section 5, eq. (5.1)** (uniform finite-gcd height comparison for rational maps across all number
field extensions), together with unconditional algebraic/chart supporting modules and an isolated
conditional companion for the explicit Vojta input, built across `10` modules under
`lean/EllipticGCD/` (`11` library modules including root `lean/EllipticGCD.lean`, `12` zero-sorry
proof modules with `lean/RegistrySolution.lean`):

- **Two standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`, 87
  lines, pure Mathlib, zero external hypotheses, 2 deliberate statement-side `sorry` placeholders):**
  1. **`EllipticGCD.exceptional_height_comparison`** (**Lemma 3.1 complete**): proves the exact
     finite-place identity `2 * exceptionalLocal = min (log⁺ |x_1|) (log⁺ |x_2|)`, archimedean
     local bounds with strictly sharper coefficient error `log (1 + v P.a + v P.b)`, and global
     height bounds `gcdHeight P Q ≤ 2 * exceptionalHeight P Q ≤ min (h(P.x) + coeffHeight P,
     h(Q.x) + coeffHeight Q)` over any number field.
  2. **`EllipticGCD.rational_height_comparison`** (**Section 5, eq. (5.1) behind Theorem 1.2**):
     produces a single constant `C : ℝ` uniform over all number field extensions `F / k` and all
     parameters `x : F` away from poles bounding `|h_gcd(z_1, z_2) - h_fin(x)| ≤ C` for
     coprime-denominator degree-difference-one rational functions `p_i / q_i`.

- **Unconditional supporting library (`lean/EllipticGCD/Proofs/*`):**
  - `Archimedean.lean`: exact base-field descent (`coefficient_correction_descends`) and proof that
    Lean's sharper bound strictly implies the printed `2 * log (16 * (C_1 * C_2)^(3/2))` bound
    (`arch_local_printed`).
  - `Rational.lean`: explicit `(4d + 2) log D` non-archimedean local error (`rational_local_error`).
  - `Charts.lean`: **Proposition 3.3 / Appendix B** two-open homogeneous cubic chart cover
    (`weierstrass_chart_cover`) and explicit Bézout modulus identity (`chart_modulus_bezout`).
  - `Twist.lean`: **Example 1.4** explicit affine equivalence over `ℚ(√5)` (`twist_over_sqrt_five`)
    and `𝔽_3` affine point counts (`twist_mod_three`).

- **Isolated conditional companion (`lean/EllipticGCD/Companion/Vojta.lean`; NEVER imported by
  `EllipticGCD.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`):**
  - Restates the **UNREFEREED** statements-only explicit Vojta inequality of Alpöge and an
    anonymous collaborator (December 7, 2026) as an explicit named `Prop` hypothesis
    `VojtaExplicitAt d` (zero Lean axioms) and proves `zero_boundary_bound`.

All `10` modules under `lean/EllipticGCD/`, root `lean/EllipticGCD.lean`, and
`lean/RegistrySolution.lean` (`12` zero-sorry proof modules total) build with **zero `sorry`, zero
custom Lean axioms, and zero `native_decide`**, depending strictly on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). `lean/RegistryChallenge.lean` is statement-side
Comparator scaffolding containing two deliberate `sorry` placeholders.

**Not formalized in Lean:** **Theorems 1.1, 1.2 (full elliptic isogeny / Néron–Tate / Siegel
steps), 1.3**, **Corollary 1.5**, **Lemma 2.4**, the full five-chart blowup presentation of
**Proposition 3.3 / Appendix B**, and **Lemmas 4.1–4.2** are NOT formalized in Lean.

## What is in this repository

- `lean/` — Lean 4.35.0 library (`EllipticGCD/`), standalone Palomar challenge and solution
  (`RegistryChallenge.lean`, `RegistrySolution.lean`), `comparator.json`, `formalization.yaml`,
  `PrintAxioms.lean`, claim maps (`CLAIM_MAP.tsv`, `PROOF_STEPS.tsv`), audit files (`AUDIT.md`,
  `AUDIT_NOTES.md`), proof guide (`WHAT_TO_READ.md`), and verification scripts (`scripts/`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
