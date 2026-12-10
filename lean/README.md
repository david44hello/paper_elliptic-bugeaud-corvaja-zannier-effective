# Lean 4 Formalization (`EllipticGCD`)

Lean 4.35.0 (`Mathlib v4.35.0`) formalization for *"The elliptic Bugeaud–Corvaja–Zannier bound
holds effectively"* (Dave Goel, v2.04, 19 pp.; Zenodo Concept DOI `10.5281/zenodo.25027274`, v2.04
DOI `10.5281/zenodo.25027275`, Hexagon `2612.01095`).

## Scope

- **Two standalone unconditional Palomar Comparator targets** (`RegistryChallenge.lean` /
  `RegistrySolution.lean` / `comparator.json`, 87-line pure Mathlib challenge, zero external
  hypotheses, zero custom postulates):
  1. `EllipticGCD.exceptional_height_comparison` — **Lemma 3.1 complete** (exact finite-place
     identity, archimedean local bounds with strictly sharper coefficient error
     `log (1 + v P.a + v P.b)`, and global height comparison for integral short Weierstrass
     models).
  2. `EllipticGCD.rational_height_comparison` — **Section 5, eq. (5.1) behind Theorem 1.2**
     (uniform finite-gcd height comparison `|h_gcd(z_1, z_2) - h_fin(x)| ≤ C` over all number field
     extensions `F / k` for coprime-denominator degree-difference-one rational functions).
- **Companion proof library (`10` modules under `EllipticGCD/` = `9` unconditional + `1` isolated
  conditional companion, plus root `EllipticGCD.lean` and `RegistrySolution.lean` = `12` zero-sorry
  proof modules total on `[propext, Classical.choice, Quot.sound]`):**
  - Unconditional supporting results: `coefficient_correction_descends` & `arch_local_printed`
    (Lemma 3.1 base-field descent and printed bound), `rational_local_error` (`(4d+2) log D`),
    `weierstrass_chart_cover` & `chart_modulus_bezout` (Proposition 3.3 / Appendix B chart cover
    and Bézout identity), and `twist_over_sqrt_five` & `twist_mod_three` (Example 1.4).
  - Isolated `UNREFEREED` companion (`EllipticGCD/Companion/Vojta.lean`, NEVER imported by
    `EllipticGCD.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`): explicit named `Prop`
    hypothesis `VojtaExplicitAt d` and conditional specialization `zero_boundary_bound`.
- **Not formalized in Lean:** Theorems 1.1, 1.2 (full elliptic isogeny / Néron–Tate / Siegel
  steps), 1.3, Corollary 1.5, Lemma 2.4, full five-chart blowup presentation of Proposition 3.3,
  and Lemmas 4.1–4.2.

## How to Verify

From `lean/`:

```bash
bash scripts/check.sh          # builds library + solution, runs hygiene & CLAIM_MAP axiom audit
lake env lean PrintAxioms.lean # prints types & standard-only axiom reports for both targets
bash scripts/kernel_replay.sh  # replays all olean modules & export checkers
```

See [WHAT_TO_READ.md](WHAT_TO_READ.md), [CLAIM_MAP.tsv](CLAIM_MAP.tsv), [PROOF_STEPS.tsv](PROOF_STEPS.tsv), [AUDIT.md](AUDIT.md), and [AUDIT_NOTES.md](AUDIT_NOTES.md) for full details.
