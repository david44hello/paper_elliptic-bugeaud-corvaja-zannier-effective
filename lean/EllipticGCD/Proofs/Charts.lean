/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace EllipticGCD

/-- The affine Z chart and the chart Y(Y²-bZ²) cover the homogeneous cubic.
On the latter chart, X vanishes exactly at infinity. -/
theorem weierstrass_chart_cover {K : Type*} [Field K] (a b X Y Z : K)
    (hp : X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0)
    (hE : Z * (Y^2 - b * Z^2) = X * (X^2 + a * Z^2)) :
    (Z ≠ 0 ∨ Y * (Y^2 - b * Z^2) ≠ 0) ∧
      (Y * (Y^2 - b * Z^2) ≠ 0 → (X = 0 ↔ Z = 0)) := by
  have atInfinity (hz : Z = 0) : X = 0 := by
    subst Z
    simpa using hE.symm
  constructor
  · by_cases hz : Z = 0
    · have hx := atInfinity hz
      have hy : Y ≠ 0 := by simpa [hx, hz] using hp
      right
      simp [hz, hy]
    · exact Or.inl hz
  · intro h
    refine ⟨fun hx => ?_, atInfinity⟩
    rw [hx, zero_mul] at hE
    exact (mul_eq_zero.mp hE).resolve_right (right_ne_zero_of_mul h)

/-- Explicit Bézout certificate for the two regular functions in the height modulus.
The equation for η says that 1-b s² is invertible on the chart. -/
theorem chart_modulus_bezout {R : Type*} [CommRing R] (a b t s η : R)
    (hη : η * (1 - b*s^2) = 1) :
    let u := 1-a*t*s-b*s^2
    let μ := η^2*(1+a*t*s-b*s^2)
    let ν := η^2*a^2*s^2
    μ*u + ν*t^2 = 1 ∧ IsCoprime u (t^2) := by
  dsimp only
  have he : η^2*(1+a*t*s-b*s^2)*(1-a*t*s-b*s^2) + η^2*a^2*s^2*t^2 = 1 := calc
    _ = (η*(1-b*s^2))^2 := by ring
    _ = 1 := by rw [hη, one_pow]
  exact ⟨he, ⟨_, _, he⟩⟩
end EllipticGCD
