/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EllipticGCD.Defs.Height
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
open NumberField Real
namespace EllipticGCD
variable {K : Type*} [Field K]

private noncomputable def factor (v : AbsoluteValue K ℝ) (P : AffinePairPoint K) :=
  log (fullMax v P) - log (max 1 (v P.x))

private lemma xpos (v : AbsoluteValue K ℝ) (P : AffinePairPoint K) :
    0 < max 1 (v P.x) := lt_of_lt_of_le zero_lt_one (le_max_left ..)

private lemma fpos (v : AbsoluteValue K ℝ) (P : AffinePairPoint K) :
    0 < fullMax v P := lt_of_lt_of_le (xpos v P) (le_max_left ..)

private lemma factor_nonneg (v : AbsoluteValue K ℝ) (P : AffinePairPoint K) :
    0 ≤ factor v P := sub_nonneg.mpr (log_le_log (xpos v P) (le_max_left ..))

private lemma exceptional_eq (v : AbsoluteValue K ℝ) (P Q : AffinePairPoint K) :
    exceptionalLocal v P Q = min (factor v P) (factor v Q) := by
  unfold exceptionalLocal factor
  have hL := mul_pos (xpos v P) (fpos v Q)
  have hR := mul_pos (fpos v P) (xpos v Q)
  have hmax {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
      log (max u v) = max (log u) (log v) := by
    rcases le_total u v with h | h
    · rw [max_eq_right h, max_eq_right (log_le_log hu h)]
    · rw [max_eq_left h, max_eq_left (log_le_log hv h)]
  rw [hmax hL hR, log_mul (fpos v P).ne' (fpos v Q).ne',
    log_mul (xpos v P).ne' (fpos v Q).ne', log_mul (fpos v P).ne' (xpos v Q).ne']
  grind

private lemma finite_factor (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (P : AffinePairPoint K) (ha : v P.a ≤ 1) (hb : v P.b ≤ 1) :
    2 * factor v P = log⁺ (v P.x) := by
  have hrest := hv (P.a * P.x) P.b
  rw [map_mul] at hrest
  have hx := v.nonneg P.x
  have hy := v.nonneg P.y
  have hsq : v P.y ^ 2 = v (P.x ^ 3 + (P.a * P.x + P.b)) := by
    rw [← map_pow, P.equation, add_assoc]
  have h : fullMax v P ^ 2 = (max 1 (v P.x)) ^ 3 := by
    by_cases hx1 : v P.x ≤ 1
    · have hax : v P.a * v P.x ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right ha hx]
      have hbnd := hv (P.x ^ 3) (P.a * P.x + P.b)
      rw [map_pow] at hbnd
      have hx3 : v P.x ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ hx hx1 3
      have hy2 := hsq.le.trans (hbnd.trans (max_le hx3 (hrest.trans (max_le hax hb))))
      have hy1 : v P.y ≤ 1 := by nlinarith
      simp [fullMax, max_eq_left hx1, max_eq_left hy1]
    · have hxg : 1 < v P.x := lt_of_not_ge hx1
      have hx3 : v P.x < v P.x ^ 3 := by
        nlinarith [mul_pos (sub_pos.mpr hxg) (sq_pos_of_pos (zero_lt_one.trans hxg)),
          sq_nonneg (v P.x - 1)]
      have hrest' : v (P.a * P.x + P.b) < v (P.x ^ 3) := by
        rw [map_pow]
        apply lt_of_le_of_lt hrest
        apply max_lt
        · exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right ha hx) hx3
        · exact hb.trans_lt (hxg.trans hx3)
      rw [hv.add_eq_left_of_lt (fun z => map_neg_eq_map v z) hrest', map_pow] at hsq
      have hxy : v P.x ≤ v P.y := by
        have hx23 : v P.x ^ 2 ≤ v P.x ^ 3 := by
          simpa [pow_succ] using mul_le_mul_of_nonneg_left hxg.le (sq_nonneg (v P.x))
        nlinarith
      simpa [fullMax, max_eq_right hxg.le, max_eq_right hxy] using hsq
  have hl := congrArg log h
  rw [log_pow, log_pow] at hl
  rw [factor, posLog_eq_log_max_one hx]
  norm_num at hl
  linarith only [hl]

private lemma arch_factor (v : AbsoluteValue K ℝ) (P : AffinePairPoint K) :
    2 * factor v P ≤ log⁺ (v P.x) + log (localCoeff v P) := by
  let m := max 1 (v P.x)
  have hm : 1 ≤ m := le_max_left ..
  have hxm : v P.x ≤ m := le_max_right ..
  have hm3 : 1 ≤ m ^ 3 := one_le_pow₀ hm
  have h13 : m ≤ m ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg m), sq_nonneg (m-1)]
  have h23 : m ^ 2 ≤ m ^ 3 := by
    simpa [pow_succ] using mul_le_mul_of_nonneg_left hm (sq_nonneg m)
  have hC : 1 ≤ localCoeff v P := by
    unfold localCoeff
    linarith [v.nonneg P.a, v.nonneg P.b]
  have hy : v P.y ^ 2 ≤ v P.x ^ 3 + v P.a * v P.x + v P.b := by
    rw [← map_pow, P.equation]
    calc
      _ ≤ v (P.x ^ 3 + P.a * P.x) + v P.b := v.add_le ..
      _ ≤ _ := by
        have ht := v.add_le (P.x ^ 3) (P.a * P.x)
        rw [v.map_pow, v.map_mul] at ht
        linarith only [ht]
  have hY : v P.y ^ 2 ≤ localCoeff v P * m ^ 3 := by
    unfold localCoeff
    nlinarith [pow_le_pow_left₀ (v.nonneg P.x) hxm 3,
      mul_le_mul_of_nonneg_left (hxm.trans h13) (v.nonneg P.a),
      mul_le_mul_of_nonneg_left hm3 (v.nonneg P.b)]
  have hbound : fullMax v P ^ 2 ≤ localCoeff v P * m ^ 3 := by
    change (max m (v P.y)) ^ 2 ≤ _
    rcases le_total m (v P.y) with h | h
    · simpa [max_eq_right h] using hY
    · rw [max_eq_left h]
      nlinarith [mul_le_mul_of_nonneg_right hC (hm3.trans' zero_le_one)]
  have hl := log_le_log (pow_pos (fpos v P) 2) hbound
  rw [log_mul (by linarith) (pow_pos (xpos v P) 3).ne', log_pow, log_pow] at hl
  rw [factor, posLog_eq_log_max_one (v.nonneg _)]
  change 2 * (log _ - log m) ≤ log m + _
  dsimp [m] at *
  linarith only [hl]

theorem finite_local {K : Type*} [Field K] [NumberField K] (P Q : AffinePairPoint K)
    (hP : integralModel P) (hQ : integralModel Q) (w : FinitePlace K) :
    2 * exceptionalLocal w.val P Q = min (log⁺ (w P.x)) (log⁺ (w Q.x)) := by
  rw [exceptional_eq, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact congrArg₂ min (finite_factor w.val w.add_le P (hP w).1 (hP w).2)
    (finite_factor w.val w.add_le Q (hQ w).1 (hQ w).2)

theorem arch_local (v : AbsoluteValue K ℝ) (P Q : AffinePairPoint K) :
    0 ≤ exceptionalLocal v P Q ∧ 2 * exceptionalLocal v P Q ≤ min
      (log⁺ (v P.x) + log (localCoeff v P)) (log⁺ (v Q.x) + log (localCoeff v Q)) := by
  rw [exceptional_eq, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact ⟨le_min (factor_nonneg ..) (factor_nonneg ..), min_le_min (arch_factor ..) (arch_factor ..)⟩

end EllipticGCD
