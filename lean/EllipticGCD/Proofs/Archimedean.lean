/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EllipticGCD.Proofs.Local
public import Mathlib.NumberTheory.NumberField.Completion.Ramification
import Mathlib.Tactic.FieldSimp

@[expose] public section
open NumberField Real
namespace EllipticGCD
variable {k F : Type*} [Field k] [NumberField k] [Field F] [NumberField F]
  [Algebra k F] [FiniteDimensional k F]

omit [FiniteDimensional k F] in
/-- Sum an archimedean function pulled back along a number field extension. -/
theorem arch_weighted_comap (f : InfinitePlace k → ℝ) :
    (∑ w : InfinitePlace F, (w.mult : ℝ) * f (w.comap (algebraMap k F))) =
    (Module.finrank k F : ℝ) * ∑ v : InfinitePlace k, (v.mult : ℝ) * f v := by
  classical
  let r (w : InfinitePlace F) := w.comap (algebraMap k F)
  rw [← Finset.sum_fiberwise_of_maps_to (g := r) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  have fiber : Finset.univ.filter (fun w => r w = v) = (v.placesOver F).toFinset := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
    change r w = v ↔ w.LiesOver v
    exact ⟨fun h => ⟨congrArg Subtype.val h⟩, fun h => @InfinitePlace.LiesOver.comap_eq _ _ _ _ _ w v h⟩
  rw [fiber]
  have hs := v.sum_inertiaDeg_eq_finrank k F
  calc
    _ = ∑ w ∈ (v.placesOver F).toFinset, (v.inertiaDeg w : ℝ) * ((v.mult : ℝ) * f v) := by
      apply Finset.sum_congr rfl
      intro w hw
      have : w ∈ v.placesOver F := Set.mem_toFinset.mp hw
      have : w.LiesOver v := this
      rw [InfinitePlace.LiesOver.comap_eq w v, v.inertiaDeg_eq_finrank w, ← v.mult_mul_finrank w]
      push_cast
      ring
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, hs]

/-- The coefficient correction descends exactly to the field of definition of a and b. -/
theorem coefficient_correction_descends (P : AffinePairPoint F) (a b : k)
    (ha : P.a = algebraMap k F a) (hb : P.b = algebraMap k F b) :
    coeffHeight P = (∑ v : InfinitePlace k, (v.mult : ℝ) * log (1 + v a + v b)) /
      Module.finrank ℚ k := by
  unfold coeffHeight localCoeff
  rw [ha, hb]
  have h := arch_weighted_comap (F := F) (fun v : InfinitePlace k => log (1 + v a + v b))
  simp only [InfinitePlace.comap_apply] at h
  simp only [← InfinitePlace.coe_apply]
  rw [h, ← Module.finrank_mul_finrank ℚ k F, Nat.cast_mul]
  have hF : (Module.finrank k F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  field_simp
/-- The coefficient correction for either factor is bounded by the printed
twice-logarithmic error, before summation with the local multiplicities. -/
theorem coefficient_le_printed {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (P Q : AffinePairPoint K) :
    max (log (localCoeff v P)) (log (localCoeff v Q)) ≤
      2 * log (16 * (localCoeff v P * localCoeff v Q) ^ (3 / 2 : ℝ)) := by
  have hC (T : AffinePairPoint K) : 1 ≤ localCoeff v T := by
    unfold localCoeff
    linarith [v.nonneg T.a, v.nonneg T.b]
  have hprod := mul_pos (zero_lt_one.trans_le (hC P)) (zero_lt_one.trans_le (hC Q))
  rw [log_mul (by norm_num) (Real.rpow_pos_of_pos hprod _).ne', Real.log_rpow hprod,
    log_mul (zero_lt_one.trans_le (hC P)).ne' (zero_lt_one.trans_le (hC Q)).ne']
  apply max_le <;> linarith [log_nonneg (hC P), log_nonneg (hC Q), log_nonneg (by norm_num : (1 : ℝ) ≤ 16)]

/-- Archimedean clause of Lemma 3.1 in the printed normalization.
The absolute value v here is the ordinary modulus of an embedding. -/
theorem arch_local_printed {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (P Q : AffinePairPoint K) :
    0 ≤ exceptionalLocal v P Q ∧ exceptionalLocal v P Q ≤
      min (log⁺ (v P.x)) (log⁺ (v Q.x)) / 2 +
        log (16 * (localCoeff v P * localCoeff v Q) ^ (3 / 2 : ℝ)) := by
  obtain ⟨h0,h⟩ := arch_local v P Q
  have hc := coefficient_le_printed v P Q
  refine ⟨h0, ?_⟩
  rcases le_total (log⁺ (v P.x)) (log⁺ (v Q.x)) with h' | h'
  · rw [min_eq_left h']
    linarith [h.trans (min_le_left ..), (le_max_left ..).trans hc]
  · rw [min_eq_right h']
    linarith [h.trans (min_le_right ..), (le_max_right ..).trans hc]
end EllipticGCD
