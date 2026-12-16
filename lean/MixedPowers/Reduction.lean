module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Algebraic.Integral

public section

/-!
# Rational exponents

This file formalizes the reduction on page 1.  Real powers always use real
exponents, and the input rationals are cast explicitly.
-/

namespace MixedPowers

variable {K : Type*} [CommRing K] [IsDomain K] [Algebra K ℝ]

/-- For positive x, clearing the denominator is valid even for negative exponents. -/
theorem clear_denominator {x : ℝ} (hx : 0 < x) (a : ℚ) :
    (x ^ (a : ℝ)) ^ a.den = x ^ a.num := by
  have hd : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have ha : (a : ℝ) * (a.den : ℝ) = (a.num : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ hd]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ha, Real.rpow_intCast]

/-- Algebraicity is preserved by taking a rational power. -/
theorem algebraic_rpow {x : ℝ} (hx : 0 < x) (halg : IsAlgebraic K x) (a : ℚ) :
    IsAlgebraic K (x ^ (a : ℝ)) := by
  apply IsAlgebraic.of_pow a.den_pos
  rw [clear_denominator hx]
  cases a.num with
  | ofNat n => simpa using halg.pow n
  | negSucc n => simpa [zpow_negSucc] using (halg.pow (n+1)).inv

/-- Taking the reciprocal exponent recovers the base. -/
theorem transcendental_rpow {x : ℝ} (hx : 0 < x) (ht : Transcendental K x)
    {a : ℚ} (ha : a ≠ 0) : Transcendental K (x ^ (a : ℝ)) := by
  intro h
  have h' := algebraic_rpow (Real.rpow_pos_of_pos hx (a : ℝ)) h a⁻¹
  have hn : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  rw [← Real.rpow_mul hx.le, Rat.cast_inv, mul_inv_cancel₀ hn, Real.rpow_one] at h'
  exact ht h'

/-- The identity used when the second exponent is nonzero. -/
theorem regroup (a b : ℚ) (hb : b ≠ 0) :
    Real.exp 1 ^ (a : ℝ) * Real.pi ^ (b : ℝ) =
      (Real.pi * Real.exp ((a / b : ℚ) : ℝ)) ^ (b : ℝ) := by
  have hn : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  rw [Real.mul_rpow Real.pi_pos.le (Real.exp_pos _).le, Real.exp_one_rpow,
    ← Real.exp_mul, Rat.cast_div, div_mul_cancel₀ _ hn, mul_comm]

/-- Page 1. Precisely the two results an analytic proof must supply. -/
theorem from_two_cases
    (he : Transcendental ℚ (Real.exp 1))
    (hfamily : ∀ r : ℚ, Transcendental ℚ (Real.pi * Real.exp (r : ℝ)))
    (a b : ℚ) (hne : a ≠ 0 ∨ b ≠ 0) :
    Transcendental ℚ (Real.exp 1 ^ (a : ℝ) * Real.pi ^ (b : ℝ)) := by
  by_cases hb : b = 0
  · subst b
    simpa using transcendental_rpow (Real.exp_pos 1) he (hne.resolve_right (not_not.mpr rfl))
  · rw [regroup a b hb]
    exact transcendental_rpow (mul_pos Real.pi_pos (Real.exp_pos _)) (hfamily (a/b)) hb

end MixedPowers
