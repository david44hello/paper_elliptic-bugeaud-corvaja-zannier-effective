/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EllipticGCD.Proofs.Rational
public import EllipticGCD.Proofs.Global
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Linarith

@[expose] public section
open Polynomial NumberField Real
namespace EllipticGCD
universe u v
variable {k : Type u} [Field k] [NumberField k]

private lemma clear_finite (s : Finset k) :
    ∃ N : ℕ, 0 < N ∧ ∀ c ∈ s, IsIntegral ℤ ((N : k) * c) := by
  classical
  let N := ∏ c ∈ s, Algebra.natDenominator c
  refine ⟨N, Finset.prod_pos (fun c _ => ?_), fun c hc => ?_⟩
  · have alg : IsAlgebraic ℤ c := (IsFractionRing.isAlgebraic_iff ℤ ℚ k).mpr (.of_finite ℚ c)
    exact Nat.pos_of_ne_zero alg.natDenominator_ne_zero
  · simpa only [nsmul_eq_mul] using Algebra.natDenominator_dvd_iff.mp
      (Finset.dvd_prod_of_mem Algebra.natDenominator hc)

private lemma sum_log_inverse_nat (F : Type*) [Field F] [NumberField F] (N : ℕ) (hN : 0 < N) :
    (∑ᶠ w : FinitePlace F, log ((w (N : F))⁻¹)) = (Module.finrank ℚ F : ℝ) * log N := by
  classical
  have hn : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hw (w : FinitePlace F) : 0 < w (N : F) := FinitePlace.pos_iff.mpr hn
  have ha : (∏ w : InfinitePlace F, w (N : F) ^ w.mult) = (N : ℝ) ^ Module.finrank ℚ F := by
    simp only [InfinitePlace.map_natCast, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hp := NumberField.prod_abs_eq_one hn
  rw [ha] at hp
  have hprod : (∏ᶠ w : FinitePlace F, w (N : F))⁻¹ = (N : ℝ) ^ Module.finrank ℚ F :=
    inv_eq_of_mul_eq_one_left hp
  rw [← Real.log_finprod (fun w => inv_pos.mpr (hw w)), finprod_inv_distrib, hprod, log_pow]

private lemma integral_value_bound {F : Type*} [Field F] [NumberField F]
    (w : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  let z : 𝓞 F := ⟨x, hx⟩
  exact (w.norm_embedding_eq x) ▸ FinitePlace.norm_le_one F w.maximalIdeal z

private lemma sum_errors {F : Type*} [Field F] [NumberField F]
    (x z₀ z₁ : F) (N : ℕ) (hN : 0 < N) (c : ℝ)
    (h : ∀ w : FinitePlace F, |min (log⁺ (w z₀)) (log⁺ (w z₁)) - log⁺ (w x)| ≤
      c * log (w (N : F))⁻¹) :
    |(∑ᶠ w : FinitePlace F, min (log⁺ (w z₀)) (log⁺ (w z₁))) / Module.finrank ℚ F -
     (∑ᶠ w : FinitePlace F, log⁺ (w x)) / Module.finrank ℚ F| ≤ c * log N := by
  classical
  let m (w : FinitePlace F) := min (log⁺ (w z₀)) (log⁺ (w z₁))
  let g (w : FinitePlace F) := log⁺ (w x)
  let e (w : FinitePlace F) := c * log ((w (N : F))⁻¹)
  have hn : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hs (a : F) : (fun w : FinitePlace F => log⁺ (w a)).HasFiniteSupport := by
    by_cases hx : a = 0
    · simp [hx, Function.HasFiniteSupport]
    · apply (FinitePlace.hasFiniteMulSupport hx).subset
      intro w hw
      contrapose! hw
      simp only [Function.mem_mulSupport, not_not] at hw
      simp [Function.mem_support, hw]
  have hm : m.HasFiniteSupport := by
    apply (hs z₀).subset
    intro w hw
    contrapose! hw
    simp only [Function.mem_support, not_not] at hw
    simp [m, hw, posLog_nonneg]
  have he : e.HasFiniteSupport := by
    apply (FinitePlace.hasFiniteMulSupport hn).subset
    intro w hw
    contrapose! hw
    simp only [Function.mem_mulSupport, not_not] at hw
    simp [e, hw, Function.mem_support]
  have esum : ∑ᶠ w, e w = c * ((Module.finrank ℚ F : ℝ) * log N) := by
    unfold e
    rw [← mul_finsum, sum_log_inverse_nat F N hN]
  have hge : (g + e).HasFiniteSupport :=
    ((hs x).union he).subset (Function.support_add g e)
  have hme : (m + e).HasFiniteSupport :=
    (hm.union he).subset (Function.support_add m e)
  have up := finsum_le_finsum hm hge (show ∀ w, m w ≤ (g + e) w from
    fun w => by have := (abs_le.mp (h w)).2; dsimp [m,g,e]; linarith)
  have lo := finsum_le_finsum (hs x) hme (show ∀ w, g w ≤ (m + e) w from
    fun w => by have := (abs_le.mp (h w)).1; dsimp [m,g,e]; linarith)
  simp only [Pi.add_apply] at up lo
  rw [finsum_add_distrib (hs x) he, esum] at up
  rw [finsum_add_distrib hm he, esum] at lo
  have hdeg : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  change |(∑ᶠ w, m w) / _ - (∑ᶠ w, g w) / _| ≤ _
  rw [← sub_div, abs_div, abs_of_pos hdeg, div_le_iff₀ hdeg, abs_le]
  constructor <;> linarith only [up, lo]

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
  classical
  obtain ⟨u₀,u₁,hbez⟩ := cop
  let u : Bool → k[X] := fun i => if i then u₁ else u₀
  let d := (p false).natDegree + (p true).natDegree + (q false).natDegree + (q true).natDegree +
    u₀.natDegree + u₁.natDegree
  have hd (i : Bool) : (p i).natDegree ≤ d ∧ (q i).natDegree ≤ d ∧ (u i).natDegree ≤ d := by
    cases i <;> simp only [d,u,Bool.false_eq_true,ite_false,ite_true] <;> omega
  let S : Finset k := Finset.univ.biUnion fun i : Bool =>
    {(p i).leadingCoeff⁻¹, (q i).leadingCoeff⁻¹} ∪
    (Finset.range (d + 1)).biUnion fun j => {(p i).coeff j, (q i).coeff j, (u i).coeff j}
  obtain ⟨N, hN, clear⟩ := clear_finite S
  refine ⟨(4 * (d : ℝ) + 2) * log N, ?_⟩
  intro F _ _ _ x hnq
  apply sum_errors _ _ _ N hN
  intro w
  let φ := algebraMap k F
  let D := (w (N : F))⁻¹
  have hNw : 0 < w (N : F) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hN.ne')
  have hD : 1 ≤ D := (one_le_inv₀ hNw).mpr
    (integral_value_bound w (isIntegral_natCast (R := ℤ) N))
  have bounded {z : k} (hz : z ∈ S) : w (φ z) ≤ D := by
    have hi := (clear z hz).map (IsScalarTower.toAlgHom ℤ k F)
    have hw := integral_value_bound w hi
    change w (φ ((N : k) * z)) ≤ 1 at hw
    rw [map_mul, map_natCast, map_mul] at hw
    change w (φ z) ≤ (w (N : F))⁻¹
    rw [← one_div]
    exact (le_div_iff₀ hNw).mpr (by simpa [mul_comm] using hw)
  have hb (i : Bool) (j : ℕ) :
      w (φ ((p i).coeff j)) ≤ D ∧ w (φ ((q i).coeff j)) ≤ D ∧ w (φ ((u i).coeff j)) ≤ D := by
    by_cases hj : j ≤ d
    · have incl {z : k} (hz : z ∈ ({(p i).coeff j, (q i).coeff j, (u i).coeff j} : Finset k)) :
          z ∈ S := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), hz⟩)⟩
      exact ⟨bounded (incl (by simp)), bounded (incl (by simp)), bounded (incl (by simp))⟩
    · have hs := hd i
      simp [coeff_eq_zero_of_natDegree_lt (show (p i).natDegree < j by omega),
        coeff_eq_zero_of_natDegree_lt (show (q i).natDegree < j by omega),
        coeff_eq_zero_of_natDegree_lt (show (u i).natDegree < j by omega), zero_le_one.trans hD]
  have hp (i : Bool) : p i ≠ 0 := by
    intro h
    have := deg i
    simp [h] at this
  have lead {z : k} (hn : z ≠ 0) (hz : z⁻¹ ∈ S) : 1 ≤ w (φ z) * D := by
    have hh := bounded hz
    rw [map_inv₀, map_inv₀] at hh
    have hz' : 0 < w (φ z) := FinitePlace.pos_iff.mpr ((map_ne_zero φ).mpr hn : φ z ≠ 0)
    simpa only [one_div, mul_comm] using (div_le_iff₀ hz').mp (show 1 / w (φ z) ≤ D by simpa using hh)
  have hlead (i : Bool) : 1 ≤ w (φ (p i).leadingCoeff) * D ∧ 1 ≤ w (φ (q i).leadingCoeff) * D := by
    apply And.intro
    · apply lead (leadingCoeff_ne_zero.mpr (hp i))
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ (by simp)⟩
    · apply lead (leadingCoeff_ne_zero.mpr (hq i))
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ (by simp)⟩
  have hbz := congrArg (Polynomial.map φ) hbez
  have hr := rational_local_error w.val w.add_le (fun i => (p i).map φ) (fun i => (q i).map φ)
    (fun i => (u i).map φ) (by simpa [u] using hbz) (by simpa using deg) d D hD
    (by simpa only [coeff_map, FinitePlace.coe_apply] using hb) (by simpa only [leadingCoeff_map, FinitePlace.coe_apply] using hlead)
    (by simpa only [natDegree_map] using hd) x (by simpa [eval_map] using hnq)
  simpa only [eval_map, φ, D, FinitePlace.coe_apply] using hr
end EllipticGCD
