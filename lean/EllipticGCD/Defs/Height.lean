/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section
noncomputable section
open NumberField Real
namespace EllipticGCD

/-- A point in the affine chart of a short Weierstrass equation. -/
structure AffinePairPoint (K : Type*) [Field K] where
  a : K
  b : K
  x : K
  y : K
  equation : y ^ 2 = x ^ 3 + a * x + b

variable {K : Type*} [Field K]
/-- The largest norm of the three sections of one factor in the affine frame. -/
def fullMax (v : AbsoluteValue K ℝ) (P : AffinePairPoint K) : ℝ :=
  max (max 1 (v P.x)) (v P.y)

/-- In the affine frame, the eight products omitting y₁y₂ are covered by two
rectangles. The first uses 1 or x on the first factor, the second on the other. -/
def exceptionalLocal (v : AbsoluteValue K ℝ) (P Q : AffinePairPoint K) : ℝ :=
  log (fullMax v P * fullMax v Q) -
  log (max (max 1 (v P.x) * fullMax v Q) (fullMax v P * max 1 (v Q.x)))

def localCoeff (v : AbsoluteValue K ℝ) (P : AffinePairPoint K) : ℝ :=
  1 + v P.a + v P.b

variable [NumberField K]
def gcdHeight (P Q : AffinePairPoint K) : ℝ :=
  (∑ᶠ w : FinitePlace K, min (log⁺ (w P.x)) (log⁺ (w Q.x))) / Module.finrank ℚ K

def exceptionalHeight (P Q : AffinePairPoint K) : ℝ :=
  ((∑ w : InfinitePlace K, w.mult * exceptionalLocal w.val P Q) +
    ∑ᶠ w : FinitePlace K, exceptionalLocal w.val P Q) / Module.finrank ℚ K

/-- A sharper archimedean error for the upper bound using this factor's x-coordinate. -/
def coeffHeight (P : AffinePairPoint K) : ℝ :=
  (∑ w : InfinitePlace K, w.mult * log (localCoeff w.val P)) / Module.finrank ℚ K

/-- Integral coefficients at all finite places of the point field. -/
def integralModel (P : AffinePairPoint K) : Prop :=
  ∀ w : FinitePlace K, w P.a ≤ 1 ∧ w P.b ≤ 1

end EllipticGCD
