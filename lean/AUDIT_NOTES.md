# Audit Notes (Paper v2.04)

## Frozen Manuscript Reference

All theorem numbers, labels, and line ranges in `CLAIM_MAP.tsv` refer to the frozen `v2.04`
LaTeX source of *The elliptic Bugeaud–Corvaja–Zannier bound holds effectively* (Dave Goel,
December 10, 2026, 19 pp.; Zenodo `10.5281/zenodo.25027275`, Concept DOI
`10.5281/zenodo.25027274`, Hexagon `2612.01095`):

| File | MD5 |
| --- | --- |
| `Goel_Elliptic_Bugeaud_Corvaja_Zannier_Bound_Effective_v2.04.tex` | `69e8c636a817c988e2ea4df21c838d77` |
| `Goel_Elliptic_Bugeaud_Corvaja_Zannier_Bound_Effective_v2.04.pdf` | `0adc8b5f6dea56125af302685753e3ae` |

## External Inputs & Scope Caveats

1. **100% Unconditional Palomar Comparator Pair (ZERO custom Lean axioms, ZERO external hypotheses in Comparator):**
   Both standalone Palomar Comparator targets in `lean/RegistryChallenge.lean` (`87` lines, pure
   Mathlib: `EllipticGCD.exceptional_height_comparison` [Lemma 3.1] and
   `EllipticGCD.rational_height_comparison` [Section 5 eq. (5.1)]) and all `9` unconditional
   modules under `lean/EllipticGCD/` plus root `lean/EllipticGCD.lean` and
   `lean/RegistrySolution.lean` are **100% unconditional**, depending strictly on Mathlib and
   Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
2. **Stronger-in-Lean Archimedean Bound in Lemma 3.1:**
   `EllipticGCD.exceptional_height_comparison` proves a strictly sharper archimedean error term
   `log (1 + v P.a + v P.b)` per factor than the printed `2 * log (16 * (C_1 * C_2)^(3/2))` in
   Lemma 3.1(2)–(3). `EllipticGCD/Proofs/Archimedean.lean` explicitly proves both base-field
   descent (`coefficient_correction_descends`) and the implication to the printed bound
   (`coefficient_le_printed`, `arch_local_printed`), confirming printed Lemma 3.1 verbatim.
3. **Isolated `UNREFEREED` Companion (`EllipticGCD/Companion/Vojta.lean`):**
   - **NEVER imported** by `EllipticGCD.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`.
   - Declares ZERO Lean axioms; instead defines an explicit named `Prop` hypothesis
     `VojtaExplicitAt d` restating the unrestricted-degree explicit Vojta inequality from the
     **UNREFEREED** statements-only posting by Alpöge and an anonymous collaborator (December 7,
     2026) for a fixed presentation and extension, and deduces `zero_boundary_bound` (zero boundary
     and empty `S` specialization) given `(input : VojtaExplicitAt d)`.
4. **Honest Partial Scope Boundary:**
   **Theorems 1.1, 1.2 (full elliptic isogeny / Néron–Tate / Siegel steps), 1.3**, **Corollary
   1.5**, **Lemma 2.4**, **Proposition 3.3 (full five-chart blowup presentation)**, and
   **Lemmas 4.1–4.2** are NOT formalized in Lean and are recorded honestly in `CLAIM_MAP.tsv`.
5. **Kernel & Comparator hygiene:**
   - All `14` `.lean` files use Lean 4.35 `module` mode (`module` + `public import` + `@[expose] public section`).
   - Zero `sorry`, `admit`, `native_decide`, custom Lean postulates, or bare `import Mathlib` in
     `EllipticGCD/` or `RegistrySolution.lean`.
   - `RegistryChallenge.lean` contains strictly the `2` deliberate statement-side `sorry`
     placeholders (`87` lines, lines `70` and `86`).
   - `AUDIT.md` is generated directly by `python3 scripts/audit.py --markdown > AUDIT.md`.
