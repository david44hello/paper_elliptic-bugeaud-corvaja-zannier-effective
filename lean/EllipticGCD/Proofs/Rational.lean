/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
open Polynomial Real
namespace EllipticGCD
variable {K : Type*} [Field K]

private lemma eval_bound (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    {D R : ℝ} {d : ℕ} (p : K[X]) (x : K) (hD : 0 ≤ D) (hR : 1 ≤ R)
    (hc : ∀ i, v (p.coeff i) ≤ D) (hd : p.natDegree ≤ d) (hx : v x ≤ R) :
    v (p.eval x) ≤ D * R ^ d := by
  rw [eval_eq_sum_range]
  obtain ⟨i, hi, he⟩ := hv.finset_image_add_of_nonempty
    (fun i => p.coeff i * x ^ i) (show (Finset.range (p.natDegree + 1)).Nonempty from ⟨0, by simp⟩)
  rw [v.map_mul, v.map_pow] at he
  exact he.trans (mul_le_mul (hc i)
    ((pow_le_pow_left₀ (v.nonneg _) hx _).trans (pow_le_pow_right₀ hR (by
      have := Finset.mem_range.mp hi
      omega))) (pow_nonneg (v.nonneg _) _) hD)

private lemma leading_eval (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    {D : ℝ} (p : K[X]) (x : K) (hD : 1 ≤ D) (hc : ∀ i, v (p.coeff i) ≤ D)
    (hl : 1 ≤ v p.leadingCoeff * D) (hx : D ^ 2 < v x) :
    v (p.eval x) = v p.leadingCoeff * v x ^ p.natDegree := by
  have hD0 := zero_lt_one.trans_le hD
  have hL : 0 < v p.leadingCoeff := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h hD0.le]
  have hlarge : D < v p.leadingCoeff * v x := calc
    D ≤ v p.leadingCoeff * D ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hl hD0.le]
    _ < _ := mul_lt_mul_of_pos_left hx hL
  have hx1 : 1 < v x := (one_le_pow₀ hD).trans_lt hx
  rw [eval_eq_sum_range, hv.apply_sum_eq_of_lt (fun i => p.coeff i * x ^ i) (map_neg_eq_map v)
    (show p.natDegree ∈ Finset.range (p.natDegree + 1) by simp)]
  · rw [v.map_mul, v.map_pow, coeff_natDegree]
  · intro j hj hj'
    have hlt : j + 1 ≤ p.natDegree := by have := Finset.mem_range.mp hj; omega
    simp only [v.map_mul, v.map_pow, coeff_natDegree]
    calc
      _ ≤ D * v x ^ j := mul_le_mul_of_nonneg_right (hc j) (pow_nonneg (v.nonneg _) _)
      _ < v p.leadingCoeff * v x ^ (j + 1) := by
        rw [pow_succ]
        nlinarith only [mul_lt_mul_of_pos_right hlarge (pow_pos (zero_lt_one.trans hx1) j)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1.le hlt) hL.le

/-- At a finite place, a pair of rational functions with coprime denominators and simple
poles at infinity reproduces the finite height of the parameter up to an explicit error.
The polynomials u are Bézout witnesses. D bounds coefficients and reciprocal leading
coefficients, and d bounds the six degrees. At good places D = 1 gives equality. -/
theorem rational_local_error (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (p q u : Bool → K[X]) (bez : u false * q false + u true * q true = 1)
    (deg : ∀ i, (p i).natDegree = (q i).natDegree + 1)
    (d : ℕ) (D : ℝ) (hD : 1 ≤ D)
    (hc : ∀ i j, v ((p i).coeff j) ≤ D ∧ v ((q i).coeff j) ≤ D ∧ v ((u i).coeff j) ≤ D)
    (hl : ∀ i, 1 ≤ v (p i).leadingCoeff * D ∧ 1 ≤ v (q i).leadingCoeff * D)
    (hd : ∀ i, (p i).natDegree ≤ d ∧ (q i).natDegree ≤ d ∧ (u i).natDegree ≤ d)
    (x : K) (hq : ∀ i, (q i).eval x ≠ 0) :
    |min (log⁺ (v ((p false).eval x / (q false).eval x)))
       (log⁺ (v ((p true).eval x / (q true).eval x))) - log⁺ (v x)| ≤
      (4 * (d : ℝ) + 2) * log D := by
  let z := fun i => (p i).eval x / (q i).eval x
  let U := D * (D ^ 2) ^ d
  have hU : 1 ≤ U := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (one_le_pow₀ hD))
  have hDpos := zero_lt_one.trans_le hD
  have hDU : D ≤ U := le_mul_of_one_le_right hDpos.le (one_le_pow₀ (one_le_pow₀ hD))
  have hDU2 : D ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hDpos.le hDU 2
  let m := min (max 1 (v (z false))) (max 1 (v (z true)))
  have hm : 1 ≤ m := le_min (le_max_left ..) (le_max_left ..)
  have hx1 : 1 ≤ max 1 (v x) := le_max_left ..
  have hU2 : 1 ≤ U ^ 2 := one_le_pow₀ hU
  have hpair : m ≤ U ^ 2 * max 1 (v x) ∧ max 1 (v x) ≤ U ^ 2 * m := by
    by_cases hlarge : D ^ 2 < v x
    · have hxg : 1 ≤ v x := (one_le_pow₀ hD).trans hlarge.le
      rw [max_eq_right hxg]
      have ratio (i : Bool) :
          v (z i) = v (p i).leadingCoeff / v (q i).leadingCoeff * v x := by
        dsimp only [z]
        rw [map_div₀, leading_eval v hv _ x hD (fun j => (hc i j).1) (hl i).1 hlarge,
          leading_eval v hv _ x hD (fun j => (hc i j).2.1) (hl i).2 hlarge, deg, pow_succ]
        have hx0 := pow_ne_zero (q i).natDegree (zero_lt_one.trans_le hxg).ne'
        field_simp
      have bounds (i : Bool) : v (z i) ≤ U ^ 2 * v x ∧ v x ≤ U ^ 2 * v (z i) := by
        have hp := (hc i (p i).natDegree).1
        have hq' := (hc i (q i).natDegree).2.1
        rw [coeff_natDegree] at hp hq'
        have hqpos : 0 < v (q i).leadingCoeff := by
          by_contra! h
          linarith [(hl i).2, mul_nonpos_of_nonpos_of_nonneg h hDpos.le]
        have h₁ : v (p i).leadingCoeff / v (q i).leadingCoeff ≤ D ^ 2 := by
          apply (div_le_iff₀ hqpos).mpr
          nlinarith [mul_le_mul_of_nonneg_right (hl i).2 hDpos.le]
        have h₂ : 1 ≤ D ^ 2 * (v (p i).leadingCoeff / v (q i).leadingCoeff) := by
          rw [← mul_div_assoc, le_div_iff₀ hqpos]
          nlinarith [mul_le_mul_of_nonneg_right (hl i).1 hDpos.le]
        rw [ratio]
        refine ⟨mul_le_mul_of_nonneg_right (h₁.trans hDU2) (v.nonneg _), ?_⟩
        have ht := h₂.trans (mul_le_mul_of_nonneg_right hDU2 (div_nonneg (v.nonneg _) hqpos.le))
        nlinarith only [mul_le_mul_of_nonneg_right ht (v.nonneg x)]
      refine ⟨(min_le_left ..).trans (max_le (one_le_mul_of_one_le_of_one_le hU2 hxg)
        (bounds false).1), ?_⟩
      dsimp only [m]
      rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ U ^ 2)]
      exact le_min ((bounds false).2.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (sq_nonneg _)))
        ((bounds true).2.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (sq_nonneg _)))
    · have hb (i : Bool) : v ((p i).eval x) ≤ U ∧ v ((u i).eval x) ≤ U :=
        ⟨eval_bound v hv _ x hDpos.le (one_le_pow₀ hD) (fun j => (hc i j).1) (hd i).1 (le_of_not_gt hlarge),
         eval_bound v hv _ x hDpos.le (one_le_pow₀ hD) (fun j => (hc i j).2.2) (hd i).2.2 (le_of_not_gt hlarge)⟩
      have he := congrArg (Polynomial.eval x) bez
      simp only [eval_add, eval_mul, eval_one] at he
      have hu := hv ((u false).eval x * (q false).eval x) ((u true).eval x * (q true).eval x)
      rw [he, map_one, v.map_mul, v.map_mul] at hu
      have small (i : Bool) (h : 1 ≤ v ((u i).eval x) * v ((q i).eval x)) : max 1 (v (z i)) ≤ U ^ 2 := by
        have hqpos := v.pos (hq i)
        apply max_le hU2
        change v (_ / _) ≤ _
        rw [map_div₀, div_le_iff₀ hqpos]
        have h' := h.trans (mul_le_mul_of_nonneg_right (hb i).2 hqpos.le)
        nlinarith only [(hb i).1, mul_le_mul_of_nonneg_left h' (zero_lt_one.trans_le hU).le]
      have hsmall : m ≤ U ^ 2 := by
        rcases le_max_iff.mp hu with h | h
        · exact (min_le_left ..).trans (small false h)
        · exact (min_le_right ..).trans (small true h)
      exact ⟨hsmall.trans (le_mul_of_one_le_right (sq_nonneg _) hx1),
        (max_le (one_le_pow₀ hD) (le_of_not_gt hlarge)).trans
          (hDU2.trans (le_mul_of_one_le_right (sq_nonneg _) hm))⟩
  have hlog : log m = min (log⁺ (v (z false))) (log⁺ (v (z true))) := by
    simp only [posLog_eq_log_max_one (v.nonneg _)]
    unfold m
    rcases le_total (max 1 (v (z false))) (max 1 (v (z true))) with h | h
    · rw [min_eq_left h, min_eq_left (log_le_log (by positivity) h)]
    · rw [min_eq_right h, min_eq_right (log_le_log (by positivity) h)]
  have hconst : log (U ^ 2) = (4 * (d : ℝ) + 2) * log D := by
    dsimp only [U]
    rw [log_pow, log_mul hDpos.ne' (by positivity), log_pow, log_pow]
    push_cast
    ring
  have hu := log_le_log (zero_lt_one.trans_le hm) hpair.1
  have hl' := log_le_log (zero_lt_one.trans_le hx1) hpair.2
  rw [log_mul (by positivity) (zero_lt_one.trans_le hx1).ne', hconst] at hu
  rw [log_mul (by positivity) (zero_lt_one.trans_le hm).ne', hconst] at hl'
  change |min (log⁺ (v (z false))) (log⁺ (v (z true))) - log⁺ (v x)| ≤ _
  rw [← hlog, posLog_eq_log_max_one (v.nonneg _), abs_le]
  constructor <;> linarith only [hu, hl']
end EllipticGCD
