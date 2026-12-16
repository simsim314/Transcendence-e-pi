module

public import MixedPowers.Inversion

public section

/-!
# The analytic test in Section 6

This is the part of the argument that consumes the estimates on an auxiliary
series.  The transformation law and the small-disk estimate are explicit
hypotheses, and Lower.lean verifies them for the constructed family.
-/

open Real
namespace MixedPowers.ShortArc

/-- The factor z^(12 k) in the transformation law consumes at most a sixth
of T Y k in the exponent. This converts estimate (10) into (11). -/
theorem arc_bound {Y k : ℕ} {T : ℝ} {g : ℂ → ℂ} {F : ℂ → ℂ → ℂ}
    (hY : 2 ≤ Y) (hcost : 12 * log (2 * π * Y) ≤ T * Y / 6)
    (htransform : ∀ z : ℂ, 0 < z.im → g (Q (-1/z)) = z^(12*k) * F (Q z) z)
    (hsmall : ∀ ξ z : ℂ, ‖ξ‖ ≤ exp (-(Y : ℝ)) → ‖z‖ ≤ 2*π*Y →
      ‖F ξ z‖ ≤ exp (-T * Y * k / 2))
    (φ : ℝ) (hφ : |φ| ≤ π / Y) :
    ‖g (((1 - 1 / (Y : ℝ) : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ≤
      exp (-T * Y * k / 3) := by
  have h2 : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hpos : 0 < 2 * π * (Y : ℝ) := by
    have hy : 0 < (Y : ℝ) := by linarith
    positivity
  obtain ⟨z, him, hz, hq, he⟩ := invert_arc h2 hφ
  rw [← he, htransform z him, norm_mul, norm_pow]
  calc
    _ ≤ (2*π*(Y : ℝ))^(12*k) * exp (-T * Y * k / 2) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) (hsmall _ _ hq hz)
        (norm_nonneg _) (by positivity)
    _ = exp (((12*k : ℕ) : ℝ) * log (2*π*Y) + (-T * Y * k / 2)) := by
      rw [exp_add, exp_nat_mul, exp_log hpos]
    _ ≤ _ := by
      rw [exp_le_exp]
      push_cast
      linarith [mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- A series with the required estimates cannot have a nonzero coefficient
in the range required by the upper bound in Section 10. -/
theorem no_early_coefficient {Y k G : ℕ} {C T : ℝ}
    {g : ℂ → ℂ} {F : ℂ → ℂ → ℂ} {c : ℕ → ℤ}
    (hY : 2 ≤ Y) (hk : 0 < k) (hC : 0 ≤ C) (hT : 3 * (C * log Y + 4) < T)
    (hcost : 12 * log (2 * π * Y) ≤ T * Y / 6)
    (hgap : 104 * G^2 < Y)
    (hs : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => (c n : ℂ) * z^n) (g z))
    (houter : ∀ z : ℂ, ‖z‖ = 1 - 1 / (Y : ℝ)^2 → ‖g z‖ ≤ exp (C * log Y * k))
    (htransform : ∀ z : ℂ, 0 < z.im → g (Q (-1/z)) = z^(12*k) * F (Q z) z)
    (hsmall : ∀ ξ z : ℂ, ‖ξ‖ ≤ exp (-(Y : ℝ)) → ‖z‖ ≤ 2*π*Y →
      ‖F ξ z‖ ≤ exp (-T * Y * k / 2)) :
    ¬ ∃ m ≤ 104 * G^2 * Y * k, c m ≠ 0 := by
  rintro ⟨m, hm, hne⟩
  have hm' : m ≤ Y^2 * k := by
    have hmul := Nat.mul_le_mul_right k (Nat.mul_le_mul_right Y hgap.le)
    simpa only [sq] using hm.trans hmul
  apply hne
  apply coefficients_vanish hY (k := (k : ℝ)) (by exact_mod_cast hk) hC hT hs houter
    (arc_bound hY hcost htransform hsmall) m
  exact_mod_cast hm'

end MixedPowers.ShortArc
