/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EllipticGCD.Proofs.Global

@[expose] public section
open NumberField Real
namespace EllipticGCD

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
      (Height.logHeight₁ Q.x / Module.finrank ℚ K + coeffHeight Q) :=
  ⟨finite_local P Q hP hQ, fun w => arch_local w.val P Q, global_comparison P Q hP hQ⟩

end EllipticGCD
