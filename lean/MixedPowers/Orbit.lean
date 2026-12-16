module

public import MixedPowers.ShortArc
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Algebra.Order.Round

public section

/-!
# Why equally spaced rotations meet the short arc

Measure an argument in units of one step, then round to the nearest integer.
The error is at most half a step. Reducing the rounded integer modulo Y
only adds whole turns, so one of our Y rotations realizes the same point.
-/

namespace MixedPowers.ShortArc

open Complex
open scoped Real
noncomputable section

/-- Clockwise rotations, indexed by the Y possible residues. -/
def turn {Y : ℕ} (i : Fin Y) : ℂ :=
  Complex.exp (((-(i.val : ℝ) * (2 * π / Y) : ℝ) : ℂ) * I)

theorem norm_turn {Y : ℕ} (i : Fin Y) : ‖turn i‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem covers {Y : ℕ} (hY : 0 < Y) (z : ℂ) :
    ∃ (i : Fin Y) (φ : ℝ), |φ| ≤ π / Y ∧
      turn i * z = (‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * I) := by
  let d : ℝ := 2 * π / Y
  have hYr : 0 < (Y : ℝ) := by exact_mod_cast hY
  have hYi : 0 < (Y : ℤ) := by exact_mod_cast hY
  have hd : 0 < d := div_pos (by positivity) hYr
  let n : ℤ := round (z.arg / d)
  let k : ℤ := n / (Y : ℤ)
  have hrem : 0 ≤ n % (Y : ℤ) := Int.emod_nonneg _ hYi.ne'
  let i : Fin Y := ⟨(n % (Y : ℤ)).toNat, by
    exact_mod_cast (show ((n % (Y : ℤ)).toNat : ℤ) < Y by
      rw [Int.toNat_of_nonneg hrem]
      exact Int.emod_lt_of_pos _ hYi)⟩
  have hn : (i.val : ℝ) + Y * (k : ℝ) = n := by
    have hint : (i.val : ℤ) + (Y : ℤ) * k = n := by
      dsimp only [i, k]
      rw [Int.toNat_of_nonneg hrem, Int.emod_add_mul_ediv]
    exact_mod_cast hint
  let φ := z.arg - d * (n : ℝ)
  refine ⟨i, φ, ?_, ?_⟩
  · have he : φ = d * (z.arg / d - (n : ℝ)) := by
      dsimp only [φ]
      rw [mul_sub, mul_div_cancel₀ _ hd.ne']
    rw [he, abs_mul, abs_of_pos hd]
    calc
      _ ≤ d * (1 / 2) := mul_le_mul_of_nonneg_left (abs_sub_round _) hd.le
      _ = _ := by dsimp only [d]; ring
  · have hangle : -(i.val : ℝ) * d + z.arg = φ + (k : ℝ) * (2 * π) := by
      have hdY : d * Y = 2 * π := div_mul_cancel₀ _ hYr.ne'
      dsimp only [φ]
      rw [← hn]
      linear_combination k * hdY
    have he : turn i * Complex.exp ((z.arg : ℂ) * I) = Complex.exp ((φ : ℂ) * I) := by
      change Complex.exp (((-(i.val : ℝ) * d : ℝ) : ℂ) * I) * _ = _
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, hangle]
      push_cast
      rw [add_mul, mul_assoc, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    calc
      turn i * z = turn i * ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by rw [mul_left_comm, he]

/-- The smallness assumption is needed only on an arc of angle 2π/Y. -/
theorem vanishing_on_arc {Y : ℕ} {r R M s : ℝ} {f : ℂ → ℂ} {a : ℤ}
    (hY : 0 < Y) (hr : 0 < r) (hrR : r ≤ R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 R))
    (ha : f 0 = (a : ℂ))
    (hM : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ M)
    (hs : ∀ φ : ℝ, |φ| ≤ π / Y → ‖f ((r : ℂ) * Complex.exp ((φ : ℂ) * I))‖ ≤ s)
    (hbudget : s * M ^ (Y - 1) < 1) : a = 0 := by
  apply vanishing hr (hf.mono (Metric.closedBall_subset_closedBall hrR)) ha
    (turn (Y := Y)) norm_turn _ _ hbudget
  · intro z hz
    exact disk_bound (hr.trans_le hrR) hf hM (hz.le.trans hrR)
  · intro z hz
    obtain ⟨i, φ, hφ, he⟩ := covers hY z
    exact ⟨i, by rw [he, hz]; exact hs φ hφ⟩

end
end MixedPowers.ShortArc
