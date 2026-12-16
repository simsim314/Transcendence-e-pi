module

public import MixedPowers.Series
public import Mathlib.Analysis.Real.Pi.Bounds

public section

/-!
# Where inversion sends the short arc

The point z below is chosen by solving Q(-1/z) = r exp(iφ).  The arc is
near 1, so the denominator has size about 1/Y.  Its reciprocal has size
at most a constant times Y and an imaginary part large enough to make
Q(z) exponentially small. This is the analytic change of variables in Section 6.
-/

namespace MixedPowers.ShortArc
open Real
open Complex (I)
noncomputable section

@[expose] def Q (z : ℂ) : ℂ := Complex.exp (((2 * π : ℝ) : ℂ) * I * z)

theorem norm_Q (z : ℂ) : ‖Q z‖ = exp (-(2 * π * z.im)) := by
  rw [Q, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

/-- This is the elementary real inequality behind the bound on the imaginary part. -/
theorem denominator_estimate {Y u φ : ℝ} (hY : 0 < Y)
    (hlo : 1/Y ≤ u) (hhi : u ≤ 2/Y) (hφ : |φ| ≤ π / Y) :
    Y * (u*u + φ*φ) ≤ (2*π) * ((2*π) * u) := by
  have hu : 0 < u := lt_of_lt_of_le (by positivity) hlo
  have h1 : Y * (u*u) ≤ 2*u := by
    nlinarith [mul_le_mul_of_nonneg_right ((le_div_iff₀ hY).mp hhi) hu.le]
  have h2 : |φ| ≤ π*u := hφ.trans (by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hlo pi_pos.le)
  have h3 : Y * (φ*φ) ≤ π * (π*u) := by
    calc
      Y * (φ*φ) = (|φ| * Y) * |φ| := by
        rw [mul_comm |φ| Y, mul_assoc, abs_mul_abs_self]
      _ ≤ π * (π*u) :=
        mul_le_mul ((le_div_iff₀ hY).mp hφ) h2 (abs_nonneg _) pi_pos.le
  have hp : 2 ≤ 3 * π^2 := by nlinarith [pi_gt_three]
  nlinarith [mul_le_mul_of_nonneg_right hp hu.le]

/-- Solve for z and verify both bounds on the transformed point. -/
theorem invert_arc {Y φ : ℝ} (hY : 2 ≤ Y) (hφ : |φ| ≤ π / Y) :
    ∃ z : ℂ, 0 < z.im ∧ ‖z‖ ≤ 2*π*Y ∧ ‖Q z‖ ≤ exp (-Y) ∧
      Q (-1 / z) = ((1 - 1 / Y : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * I) := by
  have hpos : 0 < Y := by linarith
  have ht : 1 / Y ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hY
  have ht0 : 0 < 1 / Y := by positivity
  have hr : 0 < 1 - 1 / Y := by linarith
  let u := -log (1 - 1 / Y)
  have hlo : 1/Y ≤ u := by
    dsimp only [u]
    linarith [log_le_sub_one_of_pos hr]
  have hhi : u ≤ 2/Y := by
    dsimp only [u]
    rw [← log_inv]
    refine (log_le_sub_one_of_pos (inv_pos.mpr hr)).trans ?_
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hr, ← mul_one_div]
    nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht)]
  have hu : 0 < u := ht0.trans_le hlo
  let D : ℂ := (u : ℂ) - (φ : ℂ) * I
  let A : ℂ := ((2 * π : ℝ) : ℂ) * I
  let z := A / D
  have hDr : D.re = u := by simp [D]
  have hDi : D.im = -φ := by simp [D]
  have hD : D ≠ 0 := by
    intro h
    apply hu.ne'
    rw [← hDr, h]
    rfl
  have hA : A ≠ 0 := mul_ne_zero (by exact_mod_cast (mul_pos (by norm_num : (0:ℝ)<2) pi_pos).ne')
    Complex.I_ne_zero
  have hzn : ‖z‖ ≤ 2*π*Y := by
    have ha : ‖A‖ = 2 * π := by
      rw [show A = ((2 * π : ℝ) : ℂ) * I from rfl, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hd : u ≤ ‖D‖ := by
      simpa only [hDr, abs_of_pos hu] using Complex.abs_re_le_norm D
    have h1 : 1 ≤ ‖D‖ * Y := (div_le_iff₀ hpos).mp (hlo.trans hd)
    dsimp only [z]
    rw [norm_div, ha, div_le_iff₀ (norm_pos_iff.mpr hD)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * π by positivity)]
  have him : z.im = (2*π)*u / Complex.normSq D := by
    dsimp only [z]
    rw [Complex.div_im, hDr]
    simp [A]
  have hds : Complex.normSq D = u*u + φ*φ := by
    rw [Complex.normSq_apply, hDr, hDi]
    ring
  have hyz : Y ≤ 2*π*z.im := by
    rw [him, ← mul_div_assoc, le_div_iff₀ (Complex.normSq_pos.mpr hD), hds]
    exact denominator_estimate hpos hlo hhi hφ
  refine ⟨z, ?_, hzn, ?_, ?_⟩
  · rw [him]
    exact div_pos (by positivity) (Complex.normSq_pos.mpr hD)
  · rw [norm_Q, exp_le_exp]
    exact neg_le_neg hyz
  · have he : A * (-1 / z) = -(u : ℂ) + (φ : ℂ)*I := by
      dsimp only [z]
      rw [div_div_eq_mul_div, ← mul_div_assoc, mul_comm A, mul_div_cancel_right₀ _ hA]
      dsimp only [D]
      ring
    change Complex.exp (A * (-1 / z)) = _
    rw [he, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    dsimp only [u]
    rw [neg_neg, exp_log hr]

end
end MixedPowers.ShortArc
