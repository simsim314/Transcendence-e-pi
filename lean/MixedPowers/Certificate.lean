module

public import MixedPowers.Orbit
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

public section

/-!
# A finite analytic certificate

In Section 6 the first putative nonzero term is a q^m. Write g(q) = q^m f(q).
This file starts with that factorization and estimates (9) and (11). It
makes the size condition on T explicit. If the order m is at most the
threshold Y² k, the integer a must be zero.
-/

namespace MixedPowers.ShortArc
open Real

/-- Dividing by q^m on the circle of radius 1-u costs at most exp(2 m u). -/
theorem remove_power {m : ℕ} {u A B : ℝ} {z w : ℂ}
    (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) (hz : ‖z‖ = 1 - u)
    (hm : (m : ℝ) * u ≤ B) (hw : ‖z ^ m * w‖ ≤ exp A) :
    ‖w‖ ≤ exp (A + 2 * B) := by
  have hp : 0 < 1 - u := by linarith
  have hlog : -log (1-u) ≤ 2*u := by
    rw [← log_inv]
    refine (log_le_sub_one_of_pos (inv_pos.mpr hp)).trans ?_
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')]
  have hc : (m : ℝ) * -log (1-u) ≤ 2*B := by
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  calc
    ‖w‖ = ‖z ^ m * w‖ * exp ((m : ℝ) * -log (1-u)) := by
      rw [norm_mul, norm_pow, hz, exp_nat_mul, exp_neg, exp_log hp, inv_pow]
      have hne : (1-u)^m ≠ 0 := pow_ne_zero _ hp.ne'
      field_simp
    _ ≤ exp A * exp (2*B) :=
      mul_le_mul hw (exp_le_exp.mpr hc) (exp_pos _).le (exp_pos _).le
    _ = _ := (exp_add _ _).symm

/-- One strong estimate more than pays for the other Y - 1 factors. -/
theorem budget {Y : ℕ} {k L T : ℝ} (hY : 0 < Y) (hk : 0 < k)
    (hL : 0 ≤ L) (hT : 3 * (L + 4) < T) :
    exp (-T * Y * k / 3 + 2 * (Y * k)) *
      exp (L * k + 2 * k) ^ (Y-1) < 1 := by
  rw [← exp_nat_mul, ← exp_add, exp_lt_one_iff, Nat.cast_sub hY, Nat.cast_one]
  have hpos : 0 < (Y : ℝ) * k := mul_pos (by exact_mod_cast hY) hk
  have hsave := mul_lt_mul_of_pos_right hT hpos
  nlinarith [mul_nonneg hL hk.le]

/-- The explicit two-radius test for the leading coefficient in Section 6. -/
theorem first_coefficient {Y m : ℕ} {k C T : ℝ} {g f : ℂ → ℂ} {a : ℤ}
    (hY : 2 ≤ Y) (hk : 0 < k) (hC : 0 ≤ C) (hT : 3 * (C * log Y + 4) < T)
    (hm : (m : ℝ) ≤ (Y : ℝ)^2 * k)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 (1 - 1 / (Y : ℝ)^2)))
    (hfact : ∀ z : ℂ, g z = z^m * f z) (ha : f 0 = (a : ℂ))
    (houter : ∀ z : ℂ, ‖z‖ = 1 - 1 / (Y : ℝ)^2 → ‖g z‖ ≤ exp (C * log Y * k))
    (harc : ∀ φ : ℝ, |φ| ≤ π / Y →
      ‖g (((1 - 1 / (Y : ℝ) : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ≤
        exp (-T * Y * k / 3)) :
    a = 0 := by
  have h2 : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hy : (0 : ℝ) < Y := by linarith
  have hy2 : (Y : ℝ) ≤ (Y : ℝ)^2 := by nlinarith
  have hu : 1 / (Y : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  have hv : 1 / (Y : ℝ)^2 ≤ 1 / Y := one_div_le_one_div_of_le hy hy2
  have hr : 0 < 1 - 1 / (Y : ℝ) := by linarith
  have hB := budget (Y := Y) (by omega) hk
    (mul_nonneg hC (log_nonneg (show (1 : ℝ) ≤ Y by linarith))) hT
  apply vanishing_on_arc (Y := Y) (by omega) hr (sub_le_sub_left hv 1) hf ha _ _ hB
  · intro z hz
    apply remove_power (m := m) (by positivity) (hv.trans hu) hz
    · rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity : 0 < (Y : ℝ)^2)]
      simpa only [mul_comm k] using hm
    · rw [← hfact]
      exact houter z hz
  · intro φ hφ
    let z := ((1 - 1 / (Y : ℝ) : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
    have hz : ‖z‖ = 1 - 1 / (Y : ℝ) := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
    apply remove_power (m := m) (by positivity) hu hz
    · rw [← mul_div_assoc, mul_one, div_le_iff₀ hy]
      nlinarith
    · rw [← hfact]
      exact harc φ hφ

end MixedPowers.ShortArc
