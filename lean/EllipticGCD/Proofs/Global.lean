/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EllipticGCD.Proofs.Local

@[expose] public section
open NumberField Real
namespace EllipticGCD
variable {K : Type*} [Field K] [NumberField K]

private lemma log_support (x : K) :
    (fun w : FinitePlace K => log⁺ (w x)).HasFiniteSupport := by
  by_cases hx : x = 0
  · simp [hx, Function.HasFiniteSupport]
  · apply (FinitePlace.hasFiniteMulSupport hx).subset
    intro w hw
    contrapose! hw
    simp only [Function.mem_mulSupport, not_not] at hw
    simp [Function.mem_support, hw]

theorem global_comparison (P Q : AffinePairPoint K)
    (hP : integralModel P) (hQ : integralModel Q) :
    gcdHeight P Q ≤ 2 * exceptionalHeight P Q ∧
    2 * exceptionalHeight P Q ≤ min
      (Height.logHeight₁ P.x / Module.finrank ℚ K + coeffHeight P)
      (Height.logHeight₁ Q.x / Module.finrank ℚ K + coeffHeight Q) := by
  classical
  let m := fun w : FinitePlace K => min (log⁺ (w P.x)) (log⁺ (w Q.x))
  let A := ∑ w : InfinitePlace K, (w.mult : ℝ) * exceptionalLocal w.val P Q
  have hfin : 2 * (∑ᶠ w : FinitePlace K, exceptionalLocal w.val P Q) = ∑ᶠ w, m w := by
    rw [mul_finsum]
    exact finsum_congr (finite_local P Q hP hQ)
  have hA : 0 ≤ A := Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (arch_local w.val P Q).1
  have hm : m.HasFiniteSupport := by
    apply (log_support P.x).subset
    intro w hw
    contrapose! hw
    simp only [Function.mem_support, not_not] at hw
    simp [m, hw, posLog_nonneg]
  have hdeg : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have heq : 2 * exceptionalHeight P Q = (2 * A + ∑ᶠ w, m w) / Module.finrank ℚ K := by
    unfold exceptionalHeight
    rw [← mul_div_assoc, mul_add, hfin]
  rw [heq]
  have upper (T : AffinePairPoint K) (hmw : ∀ w : FinitePlace K, m w ≤ log⁺ (w T.x))
      (harch : ∀ w : InfinitePlace K, 2 * exceptionalLocal w.val P Q ≤
        log⁺ (w T.x) + log (localCoeff w.val T)) :
      (2 * A + ∑ᶠ w, m w) / Module.finrank ℚ K ≤
        Height.logHeight₁ T.x / Module.finrank ℚ K + coeffHeight T := by
    have hsum := finsum_le_finsum hm (log_support T.x) hmw
    have habs := Finset.sum_le_sum (s := (Finset.univ : Finset (InfinitePlace K)))
      (fun w _ => mul_le_mul_of_nonneg_left (harch w) (Nat.cast_nonneg w.mult))
    simp only [mul_add, Finset.sum_add_distrib] at habs
    rw [NumberField.logHeight₁_eq, coeffHeight, ← add_div]
    apply div_le_div_of_nonneg_right _ hdeg.le
    have hid : 2 * A = ∑ w : InfinitePlace K, (w.mult : ℝ) * (2 * exceptionalLocal w.val P Q) := by
      unfold A
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
    linarith only [hid, habs, hsum]
  exact ⟨div_le_div_of_nonneg_right (by linarith : (∑ᶠ w, m w) ≤ 2 * A + ∑ᶠ w, m w)
    hdeg.le, le_min
      (upper P (fun _ => min_le_left ..) (fun w => (arch_local w.val P Q).2.trans (min_le_left ..)))
      (upper Q (fun _ => min_le_right ..) (fun w => (arch_local w.val P Q).2.trans (min_le_right ..)))⟩

end EllipticGCD
