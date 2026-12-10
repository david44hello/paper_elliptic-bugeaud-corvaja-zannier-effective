# Kernel axiom audit

Lean reported dependencies for 10 distinct declarations in 5 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 5.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `EllipticGCD.Companion.zero_boundary_bound` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipticGCD.arch_local_printed` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipticGCD.chart_modulus_bezout` | 10 | `Quot.sound`, `propext` |
| `EllipticGCD.coefficient_correction_descends` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipticGCD.exceptional_height_comparison` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipticGCD.rational_height_comparison` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipticGCD.rational_local_error` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipticGCD.twist_mod_three` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipticGCD.twist_over_sqrt_five` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `EllipticGCD.weierstrass_chart_cover` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
