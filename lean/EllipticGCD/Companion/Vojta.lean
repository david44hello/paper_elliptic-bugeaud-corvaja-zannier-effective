/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# The explicit Vojta input for a fixed presentation and extension

The source is Alpöge and an anonymous collaborator, statements-only posting,
UNREFEREED. This independent formulation records the inequality instance used
in the elliptic gcd paper, Theorem 2.3 and Appendix A. The presentation size,
point type, chart functions, divisor supports and exceptional locus are supplied
by the geometric interpretation. The bounded-degree variant is outside this interface.
-/

@[expose] public section
noncomputable section
open NumberField Real
namespace EllipticGCD.Companion

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => 2 ^ tower n x

def fiveExp (g : ℕ) : ℕ := tower 5 (10 ^ 16 * (g + 1) ^ 5)

def threeFold (g j : ℕ) : ℕ := tower 3 ((j + 2) ^ (2 ^ (2 * 10 ^ 15 * (g + 1) ^ 5)))

abbrev Place (F : Type*) [Field F] [NumberField F] := InfinitePlace F ⊕ FinitePlace F

def logNorm {F : Type*} [Field F] [NumberField F] : Place F → ℝ
  | .inl _ => 0
  | .inr w => log (w.maximalIdeal.asIdeal.absNorm : ℝ)

def placeNorm {F : Type*} [Field F] [NumberField F] (w : Place F) (x : F) : ℝ :=
  match w with
  | .inl v => (v x) ^ v.mult
  | .inr v => v x

def placeBound {F : Type*} [Field F] [NumberField F] (w : Place F) (n : ℕ) : ℝ :=
  max (placeNorm w (n : F)) (placeNorm w (n : F))⁻¹

def logRoot (F : Type*) [Field F] [NumberField F] : ℝ :=
  log (NumberField.discr F).natAbs / Module.finrank ℚ F

/-- Values include the complex multiplicity at infinity. -/
structure LocalHeight (F X : Type*) [Field F] [NumberField F] where
  value : X → Place F → ℝ
  finiteSupport : ∀ p, (value p).HasFiniteSupport

variable {k F X : Type*} [Field k] [NumberField k] [Field F] [NumberField F]

def LocalHeight.height (h : LocalHeight F X) (p : X) : ℝ :=
  (∑ᶠ w, h.value p w) / Module.finrank ℚ F

def LocalHeight.zero : LocalHeight F X where
  value := fun _ _ => 0
  finiteSupport := by simp [Function.HasFiniteSupport]

def LocalHeight.truncated (h : LocalHeight F X) (p : X)
    (over : Place F → Place k) (S : Finset (Place k)) : ℝ := by
  classical
  exact (∑ᶠ w, if over w ∈ S then 0 else min (h.value p w) (logNorm w)) / Module.finrank ℚ F

/-- The geometric arguments for one presentation and one number field of points.
The restriction of places, canonical divisor, normal crossings, bigness, and
the interpretation of the exceptional sets belong to the chosen presentation. -/
structure PresentationAt (k F X : Type*) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] where
  size : ℕ
  over : Place F → Place k
  exceptional : ℕ → Set X
  chartCount : ℕ
  coordinateCount : ℕ
  chart : Fin chartCount → Set X
  coordinate : Fin chartCount → Fin coordinateCount → X → F
  /-- Divisors are indexed in the order K, D, A. -/
  support : Fin 3 → Set X
  localEquation : Fin 3 → Fin chartCount → X → F

variable [Algebra k F]

/-- The chartwise two-sided estimate in Definition 2.2 with normalized place norms. -/
def PresentationAt.hasModulus (d : PresentationAt k F X) (i : Fin 3) (M N : ℕ)
    (h : LocalHeight F X) : Prop :=
  ∀ (j : Fin d.chartCount) (p : X) (w : Place F), p ∈ d.chart j → p ∉ d.support i →
    (∀ t, placeNorm w (d.coordinate j t p) ≤ placeBound w M) →
    |h.value p w + log (placeNorm w (d.localEquation i j p))| ≤ log (placeBound w N)

def PresentationAt.commonModulus (d : PresentationAt k F X) (M N : ℕ)
    (K D A : LocalHeight F X) : Prop :=
  d.hasModulus 0 M N K ∧ d.hasModulus 1 M N D ∧ d.hasModulus 2 M N A

def weilTerm (ε : ℝ) (N : ℕ) (S : Finset (Place k)) : ℝ :=
  (8 + ε) * log N + 2 * (log 2 + ∑ v ∈ S, logNorm v)

def errorTerm (F : Type*) [Field F] [NumberField F] (B : ℕ) (W : ℝ) : ℝ :=
  (2 : ℝ) ^ B * (B + W) * (log (2 * Module.finrank ℚ F)) ^ B * (1 + logRoot F)

/-- UNREFEREED explicit inequality for this presentation and extension, for 0 < ε ≤ 1. -/
def VojtaExplicitAt (d : PresentationAt k F X) : Prop :=
  ∀ (ε : ℚ) (_ : 0 < ε) (_ : ε ≤ 1) (N : ℕ) (_ : 0 < N)
    (K D A : LocalHeight F X)
    (_ : d.commonModulus (fiveExp d.size).factorial N K D A)
    (S : Finset (Place k)) (p : X),
    let B := threeFold d.size ⌊ε⁻¹⌋₊
    p ∉ d.exceptional (max (fiveExp d.size) B) →
    K.height p + D.height p ≤ D.truncated p d.over S + ε * A.height p +
      errorTerm F B (weilTerm ε N S)

private lemma logNorm_nonneg (w : Place F) : 0 ≤ logNorm w := by
  cases w with
  | inl w => exact le_rfl
  | inr w =>
    apply log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot)

/-- Surface specialization with empty S and the zero boundary height. -/
theorem zero_boundary_bound (d : PresentationAt k F X) (input : VojtaExplicitAt d)
    (ε : ℚ) (hε : 0 < ε) (hε' : ε ≤ 1) (N : ℕ) (hN : 0 < N)
    (K A : LocalHeight F X)
    (hm : d.commonModulus (fiveExp d.size).factorial N K LocalHeight.zero A)
    (p : X) (hp : p ∉ d.exceptional (max (fiveExp d.size) (threeFold d.size ⌊ε⁻¹⌋₊))) :
    K.height p ≤ ε * A.height p + errorTerm F (threeFold d.size ⌊ε⁻¹⌋₊)
      ((8 + ε) * log N + 2 * log 2) := by
  have h := input ε hε hε' N hN K LocalHeight.zero A hm ∅ p hp
  simpa only [LocalHeight.height, LocalHeight.truncated, LocalHeight.zero, Finset.notMem_empty,
    ite_false, min_eq_left (logNorm_nonneg _), finsum_zero, zero_div, add_zero, zero_add,
    weilTerm, Finset.sum_empty] using h

end EllipticGCD.Companion
