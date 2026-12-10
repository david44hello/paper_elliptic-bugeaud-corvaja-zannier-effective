/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! The two comparison theorems concern local and global heights of affine Weierstrass points,
and finite heights of rational functions over all number field extensions. The sharp limit along
elliptic multiples and the external explicit Vojta inequality are outside this challenge. -/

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

/-- Local and global exceptional-divisor height comparison for integral short
Weierstrass equations. Each upper bound uses the coefficients of its own factor. -/
theorem exceptional_height_comparison.{u} {K : Type u} [Field K] [NumberField K]
    (P Q : AffinePairPoint K) (hP : integralModel P) (hQ : integralModel Q) :
    (∀ w : FinitePlace K, 2 * exceptionalLocal w.val P Q =
      min (log⁺ (w P.x)) (log⁺ (w Q.x))) ∧
    (∀ w : InfinitePlace K, 0 ≤ exceptionalLocal w.val P Q ∧
      2 * exceptionalLocal w.val P Q ≤ min
        (log⁺ (w P.x) + log (localCoeff w.val P))
        (log⁺ (w Q.x) + log (localCoeff w.val Q))) ∧
    gcdHeight P Q ≤ 2 * exceptionalHeight P Q ∧
    2 * exceptionalHeight P Q ≤ min
      (Height.logHeight₁ P.x / Module.finrank ℚ K + coeffHeight P)
      (Height.logHeight₁ Q.x / Module.finrank ℚ K + coeffHeight Q) := by
  sorry

open Polynomial
universe u v
variable {k : Type u} [Field k] [NumberField k]

/-- Finite gcd height of a pair of degree-difference-one rational functions with
coprime denominators differs from the finite height of its parameter by a constant
uniform in every number field extension and every parameter away from the poles. -/
theorem rational_height_comparison (p q : Bool → k[X]) (hq : ∀ i, q i ≠ 0)
    (deg : ∀ i, (p i).natDegree = (q i).natDegree + 1) (cop : IsCoprime (q false) (q true)) :
    ∃ C : ℝ, ∀ (F : Type v) [Field F] [NumberField F] [Algebra k F] (x : F),
      (∀ i, (q i).eval₂ (algebraMap k F) x ≠ 0) →
      let z := fun i => (p i).eval₂ (algebraMap k F) x / (q i).eval₂ (algebraMap k F) x
      |(∑ᶠ w : FinitePlace F, min (log⁺ (w (z false))) (log⁺ (w (z true)))) / Module.finrank ℚ F -
       (∑ᶠ w : FinitePlace F, log⁺ (w x)) / Module.finrank ℚ F| ≤ C := by
  sorry
end EllipticGCD
