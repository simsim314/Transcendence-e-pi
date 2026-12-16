module

public import MixedPowers.Certificate
public import Mathlib.Analysis.Analytic.OfScalars

public section

/-!
# From the two estimates to many vanishing coefficients

The hypothesis about coefficients is stated as convergence of an ordinary
integer power series on the open unit disk. No smoothness or factorization
hypothesis is required. The tail beginning at m supplies the quotient
after the first m coefficients have vanished.
-/

namespace MixedPowers.ShortArc
open Real FormalMultilinearSeries
open scoped NNReal ENNReal
noncomputable section

/-- Delete the first m coefficients and shift the remaining exponents down by m. -/
def shifted (c : ℕ → ℤ) (m : ℕ) : ℂ → ℂ :=
  ofScalarsSum (fun j => (c (j+m) : ℂ))

theorem shifted_zero (c : ℕ → ℤ) (m : ℕ) : shifted c m 0 = (c m : ℂ) := by
  rw [shifted, ofScalarsSum_zero]
  simp

theorem factor {g : ℂ → ℂ} {c : ℕ → ℤ} {m : ℕ} {z : ℂ}
    (hs : HasSum (fun n => (c n : ℂ) * z^n) (g z))
    (hzero : ∀ j < m, c j = 0) : g z = z^m * shifted c m z := by
  have hsum : ∑ i ∈ Finset.range m, (c i : ℂ) * z^i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hzero i (Finset.mem_range.mp hi), Int.cast_zero, zero_mul]
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add m, hsum, zero_add,
    shifted, ofScalars_sum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [pow_add, smul_eq_mul]
  ring

/-- Convergence at a slightly larger positive radius gives differentiability
on the closed disk, even after shifting. -/
theorem shifted_differentiable {g : ℂ → ℂ} {c : ℕ → ℤ} (m : ℕ)
    (hs : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => (c n : ℂ) * z^n) (g z))
    {R : ℝ} (hR : 0 < R) (hR' : R < 1) :
    DifferentiableOn ℂ (shifted c m) (Metric.closedBall 0 R) := by
  obtain ⟨t, hRt, ht⟩ := exists_between hR'
  have ht0 := hR.trans hRt
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hst := (hs t (by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact ht)).summable
  have hs' : Summable (fun j : ℕ => (c (j+m) : ℂ) * (t : ℂ)^j) := by
    have hh := ((summable_nat_add_iff m).mpr hst).mul_right (((t : ℂ)^m)⁻¹)
    refine hh.congr ?_
    intro j
    rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ htC), mul_one]
  let p := ofScalars ℂ (fun j => (c (j+m) : ℂ))
  let ρ : ℝ≥0 := ⟨t, ht0.le⟩
  have hrad : (ρ : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_tendsto (l := 0)
    have hρ : (ρ : ℝ) = t := rfl
    simpa only [p, hρ, ofScalars_norm, norm_zero, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ht0.le] using hs'.tendsto_atTop_zero.norm
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ Metric.eball 0 p.radius := by
    intro z hz
    apply Metric.mem_eball.mpr
    refine lt_of_lt_of_le ?_ hrad
    rw [edist_dist, ENNReal.coe_nnreal_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff ht0).mpr ((Metric.mem_closedBall.mp hz).trans_lt hRt)
  exact (FormalMultilinearSeries.analyticOnNhd (p := p)).differentiableOn.mono hsub

/-- Section 6, including the power-series step. By (9) and (11) every
coefficient through degree Y² k vanishes. A strict cutoff follows at once. -/
theorem coefficients_vanish {Y : ℕ} {k C T : ℝ} {g : ℂ → ℂ} {c : ℕ → ℤ}
    (hY : 2 ≤ Y) (hk : 0 < k) (hC : 0 ≤ C) (hT : 3 * (C * log Y + 4) < T)
    (hs : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => (c n : ℂ) * z^n) (g z))
    (houter : ∀ z : ℂ, ‖z‖ = 1 - 1 / (Y : ℝ)^2 → ‖g z‖ ≤ exp (C * log Y * k))
    (harc : ∀ φ : ℝ, |φ| ≤ π / Y →
      ‖g (((1 - 1 / (Y : ℝ) : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ≤
        exp (-T * Y * k / 3)) :
    ∀ m : ℕ, (m : ℝ) ≤ (Y : ℝ)^2 * k → c m = 0 := by
  have h2 : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hy : (0 : ℝ) < Y := by linarith
  have hR : 0 < 1 - 1 / (Y : ℝ)^2 :=
    sub_pos.mpr ((div_lt_one (by positivity : (0 : ℝ) < (Y : ℝ)^2)).mpr (by nlinarith))
  have hR' : 1 - 1 / (Y : ℝ)^2 < 1 := sub_lt_self _ (by positivity)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have hzero (i : ℕ) (hi : i < m) : c i = 0 :=
      ih i hi (le_trans (by exact_mod_cast hi.le) hm)
    have hfac (z : ℂ) (hz : ‖z‖ < 1) : g z = z^m * shifted c m z :=
      factor (hs z hz) hzero
    apply first_coefficient hY hk hC hT hm (shifted_differentiable m hs hR hR')
      (g := fun z => z^m * shifted c m z) (fun _ => rfl) (shifted_zero c m)
    · intro z hz
      rw [← hfac z (hz.trans_lt hR')]
      exact houter z hz
    · intro φ hφ
      have hr : 0 < 1 - 1 / (Y : ℝ) := sub_pos.mpr ((div_lt_one hy).mpr (by linarith))
      rw [← hfac _ (by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hr.le]
        exact sub_lt_self _ (by positivity))]
      exact harc φ hφ

end
end MixedPowers.ShortArc
